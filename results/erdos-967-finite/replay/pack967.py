"""Group the original proof records for checked replay over the exact pinned Mathlib.
Each expression/declaration record is copied verbatim. No proof substitution.
"""
from pathlib import Path
from array import array
import hashlib,sys,mmap,time
p=Path(__file__).resolve().parent
sys.path.insert(0,str(p/'python'))
import orjson
read=orjson.loads
out=p/'parts'
out.mkdir(exist_ok=True)
target=1164085
# Resolve the target from its components in this hash-locked export.
names=[b'']+(p/'names.ndjson').read_bytes().splitlines(keepends=True)
parents=array('I',[0])
for i,line in enumerate(names[1:],1):
    r=read(line);assert r['in']==i
    parents.append((r.get('str') or r['num'])['pre'])
def fullname(i):
    a=[]
    while i:
        ob=read(names[i])
        a.append(str((ob.get('str') or ob['num']).get('str','@')))
        i=parents[i]
    return '.'.join(reversed(a))
assert fullname(target)=='OAI.NumberTheory.Transcendence.schanuel'
known={int(z) for z in (p/'known.txt').read_text(encoding='ascii').splitlines()}
assert target not in known and len(known)>1000
levels=(p/'levels.ndjson').read_bytes()
params={read(l)['param'] for l in levels.splitlines() if b'"param"' in l}
meta=(p/'meta.ndjson').read_bytes()
offset=array('I')
with (p/'expr.off').open('rb') as f:offset.fromfile(f,(p/'expr.off').stat().st_size//4)
visited=bytearray(len(offset))
source=(p/'Schanuel.solution.ndjson').open('rb')
content=mmap.mmap(source.fileno(),0,access=mmap.ACCESS_READ)
seq=0
last='Base967'
manifest=(out/'groups.tsv').open('w',encoding='utf-8',newline='\n')
start=time.monotonic()
def begin():
    global seq,need,decls,nexpr,dependencies,new
    seq+=1
    assert seq<=255
    need=set(params)
    decls=[]
    new=set()
    dependencies=set()
    nexpr=0
def lineof(idx):
    a=offset[idx]
    return content[a:content.find(b'\n',a)+1]
def walk(roots):
    global nexpr
    while roots:
        i=roots.pop()
        if visited[i]==seq:continue
        visited[i]=seq
        nexpr+=1
        e=read(lineof(i))
        if 'app' in e:
            a=e['app']
            roots.append(a['fn']);roots.append(a['arg'])
        elif 'const' in e:
            k=e['const']['name'];need.add(k);dependencies.add(k)
        elif 'lam' in e or 'forallE' in e or 'letE' in e:
            t=e.get('lam') or e.get('forallE') or e['letE']
            roots.append(t['type']);roots.append(t['body']);need.add(t['name'])
            if 'value' in t:roots.append(t['value'])
        elif 'proj' in e:
            t=e['proj'];roots.append(t['struct']);need.add(t['typeName']);dependencies.add(t['typeName'])
        elif 'mdata' in e:roots.append(e['mdata']['expr'])
        else:assert set(e)&{'natVal','strVal','sort','bvar'},e
def finish():
    global last
    missing=dependencies-known-new
    assert not missing, [(k,fullname(k)) for k in list(missing)[:10]]
    mod='Erdos967Replay.Block%03d'%seq
    dst=out/(mod.split('.')[-1]+'.ndjson')
    for i in list(need):
        j=parents[i]
        while j and j not in need:
            need.add(j); j=parents[j]
    with dst.open('wb',buffering=2**20) as f:
        f.write(meta)
        for i in sorted(need): f.write(names[i])
        f.write(levels)
        token=bytes([seq])
        i=visited.find(token)
        while i>=0:
            f.write(lineof(i))
            i=visited.find(token,i+1)
        f.writelines(decls)
    h=hashlib.sha256()
    with dst.open('rb') as f:
        while b:=f.read(1048576):h.update(b)
    print(last,mod,dst.name,len(new),nexpr,dst.stat().st_size,h.hexdigest(),sep='\t',file=manifest,flush=True)
    print(seq,len(new),nexpr,dst.stat().st_size,round(time.monotonic()-start,1),flush=True)
    last=mod
    known.update(new)
begin()
for line in (p/'decls.ndjson').open('rb'):
    tag,val=next(iter(read(line).items()))
    ds=[val] if tag!='inductive' else val['types']+val['ctors']+val['recs']
    ids={d['name'] for d in ds}
    if ids<=known:continue
    assert not (ids&known or ids&new),ids
    assert tag not in ('axiom','quot'),(tag,fullname(val['name']))
    new.update(ids)
    decls.append(line)
    roots=[]
    for d in ds:
        need.add(d['name']);need.update(d['levelParams']);need.update(d.get('all',[]));need.update(d.get('ctors',[]))
        if 'induct' in d:need.add(d['induct'])
        roots.append(d['type'])
        if 'value' in d:roots.append(d['value'])
        for r in d.get('rules',[]):need.add(r['ctor']);roots.append(r['rhs'])
    walk(roots)
    if target in ids:
        finish();break
    if (nexpr>=1450000 or (seq==1 and nexpr>=120000)) and dependencies<=known|new:
        finish();begin()
else:
    raise ValueError('missing final theorem')
manifest.close()
print('final',last)
