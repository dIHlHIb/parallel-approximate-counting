"""End-to-end schedule tests at, above, and below the critical sum of gains."""
from check import blocks, schedule, check_jobs, compose
from random import Random
from collections import Counter
import json

def ceilroot(v,k):
    a,b=0,1
    while b**k < v: b*=2
    while b-a>1:
        mid=(a+b)//2
        if mid**k<v: a=mid
        else: b=mid
    assert (b-1)**k < v <= b**k
    return b

def plan(n,m,g):
    k=len(g)
    assert sorted(g,reverse=True)==g
    eta_n=g[-1] # choose the actual minimum
    D=sum(g)-m*n
    S=ceilroot(n**k*(n.bit_length() if m==1 else 1),k+1)
    T=0 if D<=-S else 2*(S+max(D,0))
    r=(T if T else -D)//(8*k)
    a=[0]*k
    thresholds=[]
    if not T:
        P=0
    elif m==1:
        J=eta_n//(8*T)
        assert J>=1
        P=2*T*J
        thresholds=blocks(T,J)
        a[0],a[1]=P,T
    else:
        P=T
        a[:m+1]=[P]*(m+1)
    N=n-P
    exact=[i for i in range(k) if g[i]+3*r>n]
    assert r>0 and len(exact)<=m and all(a[i]==P for i in exact)
    b=[N if i in exact else g[i]+3*r-a[i] for i in range(k)]
    assert sum(b)<=m*N and min(b)>=0 and max(b)<=N
    jobs=schedule(N,b)
    # The designated coordinates occur first, hence each receives a whole row.
    check_jobs(N,b,jobs,m)
    return dict(n=n,g=g,m=m,S=S,D=D,T=T,r=r,P=P,a=a,b=b,thresholds=thresholds,
                jobs=jobs,exact=exact)

def audit(p,rng):
    """Derive a box of possible true counts directly from a stored endpoint.
    Simulate one real word per endpoint choice using consecutive runs of ones.
    Also compute the full extremal residual over every endpoint choice, by
    maximizing on disjoint pieces instead of following the recurrence."""
    n,m,P,T,r=(p[key] for key in ('n','m','P','T','r'))
    g,js,ts=p['g'],p['jobs'],p['thresholds']
    k=len(g)
    stats['full_plans']+=1
    stats['exact_streams']+=len(p['exact'])
    stats['split_streams']+=sum(len(row)==2 for row in js)
    idx='no_prefix' if not P else ('harmonic' if ts else 'exact_prefix')
    stats[idx]+=1
    stats['delta_'+('zero' if not p['D'] else ('positive' if p['D']>0 else 'negative'))]+=1
    # Recompute active jobs on entire elementary intervals without a difference array.
    times=sorted({0,n-P}|{t for row in js for uv in row for t in uv})
    for t in times[:-1]:
        active={i for i,row in enumerate(js) if any(u<=t<v for u,v in row)}
        assert set(p['exact'])<=active and len(active)<=m
        assert (n+1)**len(active)*(n//r+1)**(k-len(active)) <= (n+1)**m*(n//r+1)**(k-m)
    if ts:
        assert 2*T*len(ts)==P and sum(ts)>=T and max(ts)<=T
    for i,row in enumerate(js):
        exact=i in p['exact']
        lens=[v-u for u,v in row]
        assert sum(lens)==p['b'][i]
        uncounted=n-P-sum(lens)
        assert uncounted>=0
        if ts and i==1:
            # A failed test has its largest total when just the easiest block to fail fails.
            # A successful test can be all ones. Its stored result is rounded T.
            residual=max(P-2*T+max(ts)-1,P-(T//r)*r)
        elif p['a'][i]==P:
            residual=0 if exact else min(P,r-1)
        else:
            assert p['a'][i]==0
            residual=P
        worst=residual+uncounted+(0 if exact else sum(min(l,r-1) for l in lens))
        assert worst<=n-g[i], (p,i,worst)
        stats['sharp_residual_checks']+=1
        for mode in range(6):
            def load(l):
                return [0,l,min(l,r-1),min(l,r),min(l,r+1),rng.randrange(l+1)][mode]
            if ts and i==1:
                counts=([0]*len(ts) if mode==0 else [2*T]*len(ts) if mode==1 else
                       ts[:] if mode==2 else [ts[0]-1]+[2*T]*(len(ts)-1) if mode==3 else
                       [2*T]*(len(ts)-1)+[ts[-1]-1] if mode==4 else
                       [rng.randrange(2*T+1) for j in ts])
                actual=sum(counts)
                v=T if all(c>=a for c,a in zip(counts,ts)) else 0
            else:
                actual=load(P)
                v=actual if p['a'][i]==P else 0
            if not exact: v-=v%r
            for l in lens:
                x=load(l)
                v+=x
                actual+=x
                if not exact: v-=v%r
            # Check both opposing completions to all skipped positions.
            for y in [actual,actual+uncounted]:
                assert abs(2*y-(2*v+n-g[i]))<=n-g[i]
                stats['joint_plan_endpoint_checks']+=1

def challenge():
    # The 90-round example. Propagate extrema through every reachable joint state.
    compose(6,2,2,8,26,32,round_prefix=True)
    stats['ninety_step_program']=1
    rng=Random(240612149)
    for k in range(2,10):
        for m in range(1,k):
            for it in range(12):
                n=10**(3*(k+1)+2)+rng.randrange(10**8)
                # Use multiples of 16k to keep the designed fractions exact.
                n=n//(16*k)*(16*k)
                # For m=1 the numeric prefix is deliberately long enough for J>=1.
                if m==1: n=10**(4*(k+1)+1)//(16*k)*(16*k)
                S=ceilroot(n**k*(n.bit_length() if m==1 else 1),k+1)
                D=[0,1,-1,S,-S,S-1,1-S,2*S,-2*S,5*S,-5*S,0][it]
                e=rng.randrange(m)
                q,l=divmod(m*n+D-e*n,k-e)
                g=[n]*e+[q+1]*l+[q]*(k-e-l)
                # Shuffle mass while preserving the total and substantial minimum.
                for _ in range(k):
                    i,j=rng.sample(range(e,k),2)
                    d=rng.randrange(1+min(n-g[i],g[j])//(4*k))
                    g[i]+=d; g[j]-=d
                g.sort(reverse=True)
                assert sum(g)==m*n+D and g[-1]>0
                p=plan(n,m,g)
                audit(p,rng)
    # A complete record, including the exact thresholds used by the test.
    example=plan(10**14,1,[10**14//3+1]*3)
    return {'checks':dict(stats),'example':example}

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions required')
    stats=Counter()
    print(json.dumps(challenge(),indent=2))
