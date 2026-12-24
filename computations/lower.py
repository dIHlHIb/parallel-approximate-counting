"""Independent rational-grid audit of the lower-bound adversary.
Use direct sets of attained count vectors, rather than interval propagation.
"""
from itertools import product
from random import Random
from math import prod, factorial
from collections import Counter
import json

rng=Random(20261224)
stats=Counter()

def machine(k,n,w,mode):
    alphabet=list(product((0,1),repeat=k))
    layers=[{0:{(0,)*k}}]
    gates=[]
    for t in range(n):
        transitions={}
        nxt={}
        for state,cs in layers[-1].items():
            for x in alphabet:
                if mode=='exact':
                    target=tuple(a+b for a,b in zip(state or (0,)*k,x))
                elif mode=='switch':
                    # Split into equal consecutive jobs. Preserve all completed counts.
                    i=t*k//n
                    target=tuple(a+int(i==j)*b for j,(a,b) in enumerate(zip(state or (0,)*k,x)))
                elif mode=='near':
                    if t<n-2:
                        target=tuple(a+b for a,b in zip(state or (0,)*k,x))
                    else:
                        target=rng.randrange(w)
                else:
                    target=rng.randrange(w)
                transitions[state,x]=target
                nxt.setdefault(target,set()).update(tuple(a+b for a,b in zip(c,x)) for c in cs)
        layers.append(nxt)
        gates.append(transitions)
    labs=[{v:tuple((min(col),t-max(col)) for col in zip(*cs)) for v,cs in layer.items()}
          for t,layer in enumerate(layers)]
    grid=range(n,3*n)
    paths={j:[(j*t//(4*n),t-j*t//(4*n)) for t in range(4*n+1)] for j in grid}
    # Directly invert each path by scanning for a dominating point.
    def evaluate(j,a,z):
        F=next(r for r,(u,v) in enumerate(paths[j]) if u>=a and v>=z)
        h=a+z
        if F==h:
            b=paths[j][h+1][0]-a
        else:
            b=int(paths[j][F][0]>a)
        return F,b
    rank={(j,a,z):evaluate(j,a,z) for j in grid for a in range(n+1) for z in range(n+1-a)}
    for a in range(n+1):
        for z in range(n+1-a):
            h=a+z
            values=[rank[j,a,z][0] for j in grid]
            assert values.count(h)*h<=3*len(grid)
            for B in range(n+1):
                assert sum(r-h<=B for r in values)*h<=5*(B+1)*len(grid)
                stats['one_label_bounds']+=1
    gain=[min(sum(s[i]) for s in labs[-1].values()) for i in range(k)]
    paths_count=len(grid)**k
    weights=[Counter() for _ in range(n)]
    for slopes in product(grid,repeat=k):
        state=0
        energy=1
        for t in range(n):
            here=labs[t][state]
            pairs=[rank[j,a,z] for j,(a,z) in zip(slopes,here)]
            x=tuple(b for _,b in pairs)
            factor=prod(a+z+1 for (a,z),(f,_) in zip(here,pairs) if f==a+z)
            energy*=factor
            weights[t][state]+=factor
            state=gates[t][state,x]
            for j,(a,z),(f,_) in zip(slopes,labs[t+1][state],pairs):
                assert rank[j,a,z][0]<=f+1
            assert prod(factorial(rank[j,a,z][0]) for j,(a,z) in zip(slopes,labs[t+1][state]))<=energy
        assert energy>=prod(map(factorial,gain))
        stats['full_grid_walks']+=1
    # AM-GM over slopes. All comparisons are of integers.
    for t,bins in enumerate(weights):
        assert all(x<=4**k*paths_count for x in bins.values())
        assert sum(bins.values())<=len(layers[t])*4**k*paths_count
    assert prod(map(factorial,gain))*paths_count**n <= prod(sum(ws.values()) for ws in weights)
    assert prod(map(factorial,gain))<=prod(map(len,layers[:-1]))*4**(k*n)
    stats['machines']+=1

def huge():
    # Exact interval membership counts using integer division at the endpoints.
    for _ in range(3000):
        n=rng.randrange(10**12,10**70)
        d=4*n
        h=rng.randrange(1,n+1)
        a=rng.choice([0,h,rng.randrange(h+1),h//4,h//2,3*h//4])
        z=h-a
        def hit_by(t):
            # floor(pt/d) >= a and t-floor(pt/d) >= z.
            lo=max(n,(a*d+t-1)//t)
            hi=min(3*n-1,((t-z+1)*d-1)//t)
            return max(0,hi-lo+1)
        assert hit_by(h)*h<=3*(2*n)
        B=rng.choice([0,1,h-1,rng.randrange(h+1)])
        assert hit_by(h+B)*h<=5*(B+1)*(2*n)
        stats['large_grid_labels']+=1

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions required')
    for k,n in [(2,4),(2,9),(2,13),(3,4),(3,6)]:
        for mode in ['exact','switch','near','random','random']:
            machine(k,n,rng.randrange(2,16),mode)
    huge()
    print(json.dumps(stats,indent=2))
