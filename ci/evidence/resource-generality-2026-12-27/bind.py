from setup import *
root=Path('tests/ownership_adoption/keel')
base=root/'buffer_factory.published.ee63966d.json'
resize=root/'kl_realloc.contract.ee63966.json'
def bindings():
 a,f=read(base)[:2]
 spec=read(resize)
 assert git(K,'rev-parse','HEAD:include/keel/allocator.h')==spec['published_text']['git_blob']
 assert sha(K/'build/alloc_config/8/keel/alloc_config.h')==a['parameter']['alignment']['derived']['configuration_sha256']
 assert spec['revision']==read(P/'population.json')['pin']
 return [a,f,spec['interface']]
if __name__=='__main__':
 save(A/'bindings.json',dict(allocator=bindings(),inputs={str(x):sha(x) for x in [base,resize,K/'include/keel/allocator.h',K/'src/allocator.c',K/'build/alloc_config/8/keel/alloc_config.h']},role='conditional external contracts only; no verified provider or discharge'))
