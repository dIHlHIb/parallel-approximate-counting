"""Independent checks using intervals of actual counts and literal streams."""
import itertools as it
import json
import time
from pathlib import Path

letters=list(it.product(range(2),repeat=2))
def inside(a,b):
    return b[0]<=a[0]<=a[1]<=b[1] and b[2]<=a[2]<=a[3]<=b[3]

def inverse(family,t):
    # Maximal nonempty intersections of shifted successor rectangles.
    out={(0,t,0,t)}
    for x,y in letters:
        shifted=[(a-x,b-x,c-y,d-y) for a,b,c,d in family]
        pool=set()
        for a,b,c,d in out:
            for i,j,k,l in shifted:
                u,v,r,s=max(i,a),min(j,b),max(k,c),min(l,d)
                if u<=v and r<=s:
                    pool.add((u,v,r,s))
        out={a for a in pool if not any(a!=b and inside(a,b) for b in pool)}
    return tuple(sorted(out))

def reject(n,d,w):
    start=time.process_time()
    layer={tuple((i,i+d,j,j+d) for i in range(n-d+1) for j in range(n-d+1))}
    counts=[]
    for t in range(n,0,-1):
        if not layer: break
        counts.append(len(layer))
        new=set()
        cells=[(x,x,y,y) for x in range(t+1) for y in range(t+1)]
        for pool in layer:
            if len(new)>100000 or time.process_time()-start>300:
                raise RuntimeError('search budget')
            covers=[sum(1<<j for j,p in enumerate(cells) if inside(p,a)) for a in pool]
            full=(1<<len(cells))-1
            for choice in it.combinations(range(len(pool)),min(len(pool),w)):
                covered=0
                for i in choice: covered |= covers[i]
                if covered!=full: continue
                pred=inverse([pool[i] for i in choice],t-1)
                if pred: new.add(pred)
        layer=new
    assert not layer
    print('infeasible',n,d,w,'families',counts)

def literals(row):
    n,w,layers=row['n'],row['width'],row['certificate']
    assert len(layers)==n+1 and layers[0]==[[0,0,0,0]] and max(map(len,layers))==w
    # Materialize transitions, then discard labels. Reconstruct diameters from words.
    edges=[]
    for t in range(n):
        table={}
        for j,(a,b,c,d) in enumerate(layers[t]):
            for x,y in letters:
                target=next(i for i,(r,s,u,v) in enumerate(layers[t+1])
                         if r<=a+x and s<=b+1-x and u<=c+y and v<=d+1-y)
                table[j,x,y]=target
        edges.append(table)
    out={}
    for word in it.product(letters,repeat=n):
        i=xsum=ysum=0
        for table,(x,y) in zip(edges,word):
            i=table[i,x,y]
            xsum+=x
            ysum+=y
        out.setdefault(i,set()).add((xsum,ysum))
    diam=max(max(col)-min(col) for s in out.values() for col in zip(*s))
    assert 3*diam<=2*n
    print('literal',n,w,4**n,diam)

if __name__=='__main__':
    for n in [6,9]:
        reject(n,2*n//3,2+n//3)
    records=Path(__file__).resolve().parents[1]/'expected'/'exact.jsonl'
    rows=[json.loads(s) for s in records.read_text().splitlines()]
    good=[r for r in rows if r['certificate']]
    assert [(r['n'],r['width']) for r in good]==[(n,3+(n+2)//3) for n in range(1,10)]
    for row in good: literals(row)
    print('Complete. Lower bounds transfer to shorter lengths at equal gain by ignoring a prefix.')
