"""Index the immutable Lean solution export without changing any proof term."""
import hashlib,sys,struct,time
from pathlib import Path
from array import array
p=Path(__file__).resolve().parent
sys.path.insert(0,str(p/'python'))
import orjson
src=p/'Schanuel.solution.ndjson'
assert src.stat().st_size==2065143431
offset=array('I')
assert offset.itemsize==4
h=hashlib.sha256()
counts={}
pos=0
t=time.monotonic()
with src.open('rb',buffering=2**20) as stream, (p/'names.ndjson').open('wb') as names, (p/'levels.ndjson').open('wb') as levels, (p/'decls.ndjson').open('wb') as decls:
    for line in stream:
        h.update(line)
        o=orjson.loads(line)
        if 'ie' in o:
            assert o['ie']==len(offset)
            offset.append(pos)
        elif 'in' in o:names.write(line)
        elif 'il' in o:levels.write(line)
        elif 'meta' in o:(p/'meta.ndjson').write_bytes(line)
        else:
            assert len(o)==1 and next(iter(o)) in {'thm','def','inductive','opaque','axiom','quot'},line[:140]
            decls.write(line)
            k=next(iter(o))
            counts[k]=counts.get(k,0)+1
        pos+=len(line)
        if len(offset)%5000000==0 and 'ie' in o:print(len(offset),pos,int(time.monotonic()-t),flush=True)
assert h.hexdigest()=='b79c97f7d5e9717965b87f8d491e9661642ddad8f9949be8b7815ecffeb54556'
print('sha256',h.hexdigest(),len(offset),counts,flush=True)
with (p/'expr.off').open('wb') as f:offset.tofile(f)
