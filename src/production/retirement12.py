"""Check the synchronous operations ending at Hull's dynamic retirement boundary."""
from consumer11 import event_values
from multipart import record
from terms12 import Terms, function
from verify import body, kids, one, require, typ, walk


def cancel_tag(ast):
    alias, = [d for d in kids(ast) if d.get("kind") == "TypedefDecl" and d.get("name") == "HlMultipartResumeReason"]
    enum, = [d for d in kids(ast) if d.get("id") == one(alias)["decl"]["id"]]
    require(enum["kind"] == "EnumDecl","unknown suspension reason type")
    tag, = [d for d in kids(enum) if d.get("name") == "HL_MP_RESUME_CANCEL"]
    return event_values(enum), {tag["id"]:tag["name"]}


def check_cancel(wrapper, driver):
    why, tags=cancel_tag(wrapper)
    other, resume_tags=cancel_tag(driver)
    require(why == other and "HL_MP_RESUME_CANCEL" in why, "cancellation discriminators disagree")
    fire,fire_id=function(wrapper,"mp_fire_park","void (HlMultipartWrapper *, HlMultipartResumeReason)")
    destroy,_=function(wrapper,"mp_wrap_destroy","void (KlHttpBodyReader *)")
    resume,_=function(driver,"mp_park_resume","void (void *, HlMultipartResumeReason)")
    fields=kids(record(kids(wrapper),"HlMultipartWrapper"))
    require(all(f["kind"]=="FieldDecl" and not kids(f) and not f.get("isBitfield") for f in fields)
            and fields[0]["name"]=="base" and typ(fields[0])=="KlHttpBodyReader", "invalid wrapper base")
    ftypes={f["name"]:typ(f) for f in fields}
    for name,t in (("inner","KlHttpBodyReader *"),("alloc","KlAllocator *"),("on_resume","HlMultipartResumeFn"),
                   ("resume_ctx","void *")):
        require(ftypes.get(name)==t,"invalid wrapper field")
    continuation=record(kids(driver),"HlAsyncCont")
    ct={f["name"]:typ(f) for f in kids(continuation) if f.get("kind")=="FieldDecl" and not kids(f)}
    require(ct.get("cancel")==ct.get("destroy")=="void (*)(struct HlAsyncCont *)" and
            ct.get("resume")=="void (*)(struct HlAsyncCont *, void *)","unmodeled continuation dispatch ABI")
    decl,=[n for n in kids(wrapper) if n.get("kind")=="FunctionDecl" and n.get("name")=="kl_free"]
    require(typ(decl)=="void (KlAllocator *, void *, size_t)" and not body(decl) and
            decl.get("mangledName") in ("kl_free","_kl_free"),"unmodeled release")
    bindings={**tags,**fire_id,decl["id"]:"kl_free"}
    def steps(ast,f,roles):
        t=Terms(ast,f,roles)
        return [t.expr(s) for s in kids(body(f))]
    require(steps(wrapper,fire,bindings)==[
        "var[HlMultipartResumeFn](fn,arrow(w,on_resume))","var[void *](ctx,arrow(w,resume_ctx))",
        "if(!(fn),ret())","=(arrow(w,on_resume),null)","=(arrow(w,resume_ctx),null)","call(fn,ctx,reason)"],
        "park registration must be detached before callback invocation")
    require(steps(wrapper,destroy,bindings)==[
        "var[HlMultipartWrapper *](w,[BitCast:KlHttpBodyReader *->HlMultipartWrapper *](self))",
        "call(mp_fire_park,w,[IntegralCast:int->HlMultipartResumeReason](HL_MP_RESUME_CANCEL))",
        "if(arrow(w,inner),call(arrow(arrow(w,inner),destroy),arrow(w,inner)))",
        "call(kl_free,arrow(w,alloc),[BitCast:HlMultipartWrapper *->void *](w),sizeof(*(w)))"],
        "wrong cancellation, child consumption, or parent release order")
    require(steps(driver,resume,resume_tags)==[
        "var[HlAsyncCont *](cont,[BitCast:void *->HlAsyncCont *](ctx))","if(!(cont),ret())",
        "if(==([IntegralCast:HlMultipartResumeReason->unsigned int](reason),[IntegralCast:int->unsigned int]"
        "(HL_MP_RESUME_CANCEL)),seq(if(arrow(cont,cancel),call(arrow(cont,cancel),cont))),"
        "if(arrow(cont,resume),seq(call(arrow(cont,resume),cont,null))))",
        "if(arrow(cont,destroy),call(arrow(cont,destroy),cont))"],
        "cancellation must select cancel and normal return must dispatch the optional continuation destructor")
    return {"scope":"actual wrapper and continuation dispatch through normal call boundaries",
            "functions":["mp_fire_park","mp_park_resume","mp_wrap_destroy"],"reasons":why,
            "establishes":["a present registration is cleared before the callback receives its saved context",
                          "CANCEL selects the cancel arm; no direct resume on that branch",
                          "after return the wrapper invokes the present inner destructor before releasing its own allocation"],
            "requires":["valid exclusive wrapper base; owned inner reader, compatible stable vtable and allocator; no outstanding data or metadata loans",
                        "a park designated as the Lua handler has mp_park_resume and a live compatible continuation context"],
            "blocked_retirement":["the dynamic cancel callback must leave cont readable through the subsequent cont->destroy lookup",
                                  "before mp_wrap_destroy resumes, cancellation must prevent re-parking or later iterator access and preserve the wrapper and its child",
                                  "detaching the slot, logical cancellation and VM abandonment do not prove physical relinquishment"],
            "physical_retirement":"unverified"}


def verify(tx, wrapper, driver, audit):
    a,ad=tx.parse(wrapper,audit,["mp_fire_park","mp_wrap_destroy"])
    b,bd=tx.parse(driver,audit,["mp_park_resume"])
    result=check_cancel(a,b)
    result["dependencies"]={**ad,**bd}
    result["configuration"]=tx.profile
    return result
