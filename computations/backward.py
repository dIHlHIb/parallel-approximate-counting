"""Exact two-coordinate width by inverse images of allowed prefix labels."""
import itertools as it
import json
import time
from functools import lru_cache

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def solve(n,w):
    start = time.process_time()
    g = (n+2)//3
    labels = list(it.product(range(g+1),repeat=4))
    index = {a:i for i,a in enumerate(labels)}
    def mask(items):
        return sum(1 << index[x] for x in set(items))
    def lower(a,b):
        return all(x<=y for x,y in zip(a,b))
    up = [mask(b for b in labels if lower(a,b)) for a in labels]
    down = [mask(b for b in labels if lower(b,a) and b!=a) for a in labels]
    inc = [(a,1-a,b,1-b) for a in range(2) for b in range(2)]
    pred = [[up[index[tuple(max(0,x-y) for x,y in zip(a,letter))]]
             for a in labels] for letter in inc]
    valid = [mask(a for a in labels if max(sum(a[:2]),sum(a[2:]))<=t)
             for t in range(n+1)]
    diag = [mask(tuple(min(g,x) for x in (a,t-a,b,t-b))
                 for a in range(t+1) for b in range(t+1)) for t in range(n+1)]
    def union(table,ids):
        out=0
        for i in ids:
            out |= table[i]
        return out
    counts = [0]*(n+1)
    @lru_cache(None)
    def visit(t,allowed):
        counts[t]+=1
        if counts[t]>100000 or time.process_time()-start>300:
            raise RuntimeError(('limit',n,w,counts))
        if diag[t] & ~allowed:
            return None
        minima = [i for i in bits(allowed & valid[t]) if not down[i] & allowed]
        forced = set()
        for j in bits(diag[t]):
            choices = [i for i in minima if (up[i]>>j)&1]
            if len(choices)==1:
                forced.add(choices[0])
        if len(forced)>w:
            return None
        # Additional minima can only enlarge the predecessor region.
        rest = [i for i in minima if i not in forced]
        for extra in it.combinations(rest,min(len(rest),w-len(forced))):
            ids = sorted(forced.union(extra))
            if diag[t] & ~union(up, ids):
                continue
            if t==0:
                return [ids]
            prev=valid[t-1]
            for a in pred:
                prev &= union(a,ids)
            before=visit(t-1,prev)
            if before:
                return before+[ids]
    final=mask(a for a in labels if min(sum(a[:2]),sum(a[2:]))>=g)
    layers=visit(n,final)
    return {'n':n,'width':w,'visited':counts,
            'certificate':None if not layers else [[labels[i] for i in row] for row in layers]}

if __name__=='__main__':
    for n in range(1,10):
        for w in range(4,10):
            result=solve(n,w)
            print(json.dumps(result,separators=(',',':')),flush=True)
            if result['certificate']:
                break
