"""Reviewed Track A bindings. The entry and outcome tables are data."""
import json
from pathlib import Path
here=Path(__file__).parent
def packet(i):
    return json.loads((here.parent/'r2'/'evidence'/f'{i:02}.vc.json').read_text())

# constructor fields are listed in reverse initialization order
contracts={
  2:dict(record=691,first_member=True,extent=319440,
         cases=[([0,0],['root'],[(56,8,'instanceRef')],[([2],'void',0,[])])]),
  3:dict(record=381,extent=16, cases=[
      ([-2147483648,2147483647],['input','nil'],[],[([],'nil',0,[])])]+[
      ([lo,hi],['input','instanceRef'],[],
       [([1],'root',16,[(8,8,'instanceRef'),(0,4,value)]),([0],'nil',0,[])])
      for lo,hi,value in [(-2147483648,0,1),(1,9,'input'),(10,2147483647,9)]]),
  4:dict(record=381,extent=16,cases=[
     ([0,0],['nil'],[],[([],'void',0,[])]),
     ([0,0],['root'],[(8,8,'instanceRef')],[([2],'void',0,[])])])}
