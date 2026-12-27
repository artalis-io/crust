from pathlib import Path
import time,sys,datetime
p=Path(__file__).parent/'clock.tsv'
with p.open('a') as f:
 print(datetime.datetime.now(datetime.timezone.utc).isoformat(),time.monotonic(),sys.argv[1],sep='\t',file=f)
