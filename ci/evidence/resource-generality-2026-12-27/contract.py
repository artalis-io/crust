from setup import *
from bind import bindings
def prepare(r,d):
 # The entire registered property is mandatory. The ordinary submission is
 # only the machine-expressible projection. Acceptance alone never scores it.
 start=time.monotonic()
 i=r['id']
 text=(K/r['file']).read_bytes().splitlines()
 body=b'\n'.join(text[r['start']-1:r['end']])
 assert hashlib.sha256(body).hexdigest()==r['sha256']
 sig=' '.join(body.decode().split('{')[0].split())
 src=dict(function=r['function'],linkage='internal' if sig.startswith('static ') else 'external',evidence='definition')
 args=sig.split('(',1)[1].split(',')
 desc=next((j for j,t in enumerate(args) if 'KlAllocator' in t),None)
 if desc is not None:
  kind='descriptor'
  # Only the actual allocator role. Do not invent a factory child or bind
  # scalar parameters as allocator instances. This route expects int results.
  src.update(effect='scalar_function',parameter=[dict(allocator=desc)])
 elif r['category']=='destroy':
  kind='consume'
  src.update(permissions=[dict(parameter=0,permission='owned')],effects=[dict(consume=0)],result=dict(void=True))
  if i in (26,35):
   kind='consumed-record'
   src['entry']=dict(container='KlMbedtlsTls' if i==26 else 'KlOpensslTls',first_member='base',
       descriptor='alloc',owned='in_buf',extent='in_cap',alignment=8,nullable=True)
 elif i==36:
  kind='borrowed-record'
  src.update(permissions=[dict(parameter=0,permission='exclusive')],effects=[],result=dict(scalar=True),
    entry=dict(container='KlOpensslTls',first_member='base',descriptor='alloc',owned='der_buf',extent='der_cap',alignment=8,nullable=True))
 elif i==20:
  kind='callback'
  src.update(permissions=[],effects=[],result=dict(scalar=True))
 else:
  assert i in (11,12,13,17,19,21,22)
  kind='write'
  src.update(permissions=[dict(parameter=0,permission='exclusive')],effects=[dict(write=0)],
             result={'void' if i==11 else 'scalar':True})
 mid=time.monotonic()
 providers=bindings()
 assert providers==read(A/'bindings.json')['allocator']
 spec=d/'A.json'
 save(spec,providers+[src])
 end=time.monotonic()
 save(d/'intent.json',dict(registration=tip,registered=r,signature=sig,track='A',extra=[],role=kind,
      requires='Entire signed protocol and domain, no lost or duplicated ownership or unchecked paths.',
      complete_encoding=False,contract_digest=sha(spec),contract_machine_s=mid-start,binding_machine_s=end-mid,
      config_digest=sha(A/'configuration/config.json')))
