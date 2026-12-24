"""Exact attacks on the parallel counting bounds. Python >= 3.10, standard library."""
from fractions import Fraction
from itertools import product, combinations
from random import Random
from math import prod
from collections import Counter
import json

stats = Counter()
def bits(k):
    return list(product(range(2), repeat=k))

def extrema(n, k, root, step, width, out, gains, brute=False):
    """No interval formulas from the construction. Merge actual images of each letter."""
    bank = {root: [(0,0)]*k}
    letters = bits(k)
    for t in range(n):
        new = {}
        for q, iv in bank.items():
            for x in letters:
                r = step(t,q,x)
                sub = new.setdefault(r, [(n+1,-1)]*k)
                for i,(a,b) in enumerate(iv):
                    l,h = sub[i]
                    sub[i] = min(l,a+x[i]), max(h,b+x[i])
        assert len(new) <= width(t+1), (n,t,len(new),width(t+1))
        bank = new
    for q, iv in bank.items():
        for i, (l,h) in enumerate(iv):
            y = out(q)[i]   # twice the estimate
            assert 2*h-y <= n-gains[i] and y-2*l <= n-gains[i], (n,q,iv,y,gains)
    stats['exact_extrema_programs'] += 1
    if brute:
        ref = {}
        for word in product(letters,repeat=n):
            q = root
            for t,x in enumerate(word):
                q = step(t,q,x)
            c = tuple(map(sum,zip(*word)))
            for a,y,g in zip(c,out(q),gains):
                assert abs(2*a-y) <= n-g
            ref.setdefault(q,[]).append(c)
            stats['raw_words'] += 1
        assert {q:[(min(c),max(c)) for c in zip(*cs)] for q,cs in ref.items()} == bank
        stats['brute_programs'] += 1

def two(b):
    a = 3*b
    def step(t,q,x):
        u,v = q
        if t < a: return 0,v+x[0]
        if t == a: return v//b,x[1]
        return u,v+x[1]
    extrema(2*a,2,(0,0),step,lambda t: 4*(a+1),
            lambda q:(2*q[0]*b+4*b,2*q[1]+3*b), (2*b,2*b),b==1)
    # Equality at zero. Dropping one bucket step from the decoder must fail.
    assert abs(2*(6*b)-(2*2*b+4*b)) == 4*b
    assert abs(2*(6*b)-(2*2*b+4*b-1)) > 4*b
    stats['mutant_outputs_rejected'] += 1

def schedule(N, lengths):
    """Lay jobs consecutively on rows of length N. Return intervals in time order."""
    pos = 0
    jobs = []
    for a in lengths:
        assert 0 <= a <= N
        u = pos % N
        v = u+a
        jobs.append(([(u,v)] if v <= N else [(0,v-N),(u,N)]) if a else [])
        pos += a
    return jobs

def check_jobs(N, lengths, jobs, m):
    # Sweep half-open endpoints, independent of linear strip numbering.
    events = Counter()
    for a,js in zip(lengths,jobs):
        assert len(js) <= 2 and sum(v-u for u,v in js)==a
        assert all(0<=u<v<=N for u,v in js)
        assert all(r<=s for ((_,r),(s,_)) in zip(js,js[1:]))
        for u,v in js: events[u]+=1; events[v]-=1
    now = 0
    for t in sorted(events):
        now += events[t]
        assert 0<=now<=m
    assert now==0
    stats['schedules'] += 1

def suffix(N,lengths,m,r,brute):
    jobs = schedule(N,lengths)
    check_jobs(N,lengths,jobs,m)
    k=len(jobs)
    def step(t,q,x):
        vals=list(q)
        for i,js in enumerate(jobs):
            for u,v in js:
                if u<=t<v:
                    vals[i]+=x[i]
                    if v==t+1: vals[i]-=vals[i]%r
        return tuple(vals)
    g=[max(0,a-len(js)*(r-1)) for a,js in zip(lengths,jobs)]
    def decode(q):
        return [2*y+N-h for y,h in zip(q,g)]
    extrema(N,k,(0,)*k,step,lambda t:(N+1)**m*(N//r+1)**(k-m),decode,g,brute)

def blocks(L,J):
    H=sum(Fraction(1,i) for i in range(1,J+1))
    return [-(int((-L*H.denominator)//(j*H.numerator))) for j in range(1,J+1)]

def warm(L,J):
    rs=blocks(L,J)
    def step(t,q,x):
        a,c=q
        j,u=divmod(t,2*L)
        if c >= 0:
            c=min(rs[j],c+x[1])
            if u==2*L-1: c=0 if c==rs[j] else -1
        return (a+x[0],c)
    n=2*L*J
    def w(t):
        return (t+1)*(rs[(t-1)//(2*L)]+2)
    extrema(n,2,(0,0),step,w,lambda q:(2*q[0],n+(L if q[1]>=0 else -L)),[n,L],
            n<=6)
    # Derive both actual extremal counts by Boolean convolution on lengths.
    success,fail={0},set()
    for a in rs:
        fail={i+j for i in fail for j in range(2*L+1)} | {i+j for i in success for j in range(a)}
        success={i+j for i in success for j in range(a,2*L+1)}
    assert min(success)==sum(rs)>=L and n-max(fail)==2*L+1-max(rs)>=L
    stats['weak_convolutions']+=1

def compose(L,J,r,a,b,c,brute=False,round_prefix=False):
    # k=3, m=1. First count A while testing B, then finish A, B, C.
    H=2*L*J
    n=H+a+b+c
    rs=blocks(L,J)
    ends=(H+a,H+a+b,n)
    gains=(H+a-(r-1),L+b-(r-1),c-(r-1))
    if round_prefix: gains=tuple(t-r+1 for t in gains)
    assert min(gains)>=0
    def step(t,q,x):
        v=list(q)
        if t<H:
            v[0]+=x[0]
            j,u=divmod(t,2*L)
            if v[1]>=0:
                v[1]=min(rs[j],v[1]+x[1])
                if u==2*L-1:
                    v[1]=0 if v[1]==rs[j] else -1
            if t+1==H:
                v[1]=L if v[1]==0 else 0
                if round_prefix:
                    v[0]-=v[0]%r
                    v[1]-=v[1]%r
        else:
            i=int(t>=ends[0])+int(t>=ends[1])
            v[i]+=x[i]
            if t+1==ends[i]: v[i]-=v[i]%r
        return tuple(v)
    def width(t):
        if t<=H: return (t+1)*(rs[(t-1)//(2*L)]+2)
        return (n+1)*(n//r+1)**2
    extrema(n,3,(0,0,0),step,width,
            lambda q:[2*y+n-g for y,g in zip(q,gains)],gains,brute)
    stats['composed_programs']+=1

def adversary():
    # All transitions for k=2,w=2,n=2, ignoring only the absent first-layer source.
    xs=bits(2)
    slopes=[(1,4),(1,3),(1,2),(2,3),(3,4)]
    def rank(a,z,p,d):
        for j in range(9):
            v=p*j//d
            if a<=v and z<=j-v: return j
        raise AssertionError
    def play(u,slope):
        a,z=u; p,d=slope; j=rank(a,z,p,d); v=p*j//d
        return (int((j+1)*p//d>v) if a+z==j else int(a<v)),j
    def labels(bank,t):
        return {q: [(min(col),t-max(col)) for col in zip(*cs)] for q,cs in bank.items()}
    def floor_of(tab):
        return min(sum(a+z for a,z in pairs) for pairs in tab.values())
    programs=[]
    B=0
    for u in product(range(2),repeat=4):
        first={}
        for x,q in zip(xs,u): first.setdefault(q,[]).append(x)
        A=labels(first,1)
        B=max(B,floor_of(A)-1)
        for v in product(range(2),repeat=8):
            last={}
            for i,x in enumerate(xs):
                for j,y in enumerate(xs):
                    last.setdefault(v[4*u[i]+j],[]).append((x[0]+y[0],x[1]+y[1]))
            C=labels(last,2)
            B=max(B,floor_of(C)-2)
            programs.append((u,v,A,C))
    assert len(programs)==4096
    stats['envelope_w2_k2_m1_n2']=B
    for u,v,A,C in programs:
        assert floor_of(C)<=floor_of(A)+1+B
        if floor_of(C)==2+B: assert floor_of(A)>=1
        for p in product(slopes,repeat=2):
            q=0
            state=[(0,0)]*2
            for t,tab in enumerate([A,C]):
                moves=[play(pair,pi) for pair,pi in zip(state,p)]
                j=2*moves[0][0]+moves[1][0]
                q=v[4*q+j] if t else u[j]
                for (a,z),(_,old),end,pi in zip(state,moves,tab[q],p):
                    new=rank(*end,*pi)
                    for s in range(3):
                        assert max(0,new-s)<=max(0,old-s)+int(old==a+z and a+z>=s)
                state=tab[q]
            stats['adaptive_paths']+=1
    stats['all_small_machines']=len(programs)

def adversarial_steps():
    # Independent algebraic rank via inversion of floor and ceil inequalities.
    for d in range(2,20):
        for p in range(1,d):
            def R(a,z): return max((a*d+p-1)//p, (z-1)*d//(d-p)+1,0)
            for a,z in product(range(13),repeat=2):
                h=a+z
                j=R(a,z)
                assert j>=h and p*j//d>=a and j-p*j//d>=z
                tight = a==p*h//d
                assert tight==(j==h)
                assert abs(a*d-h*p)<=(j-h+1)*d
                nxt=min(R(a+1,z),R(a,z+1))
                assert nxt<=j+tight
                stats['rank_pairs']+=1

def large():
    rng=Random(20261224)
    # Test schedule, bin counts and both endpoints without enumerating n positions.
    for _ in range(800):
        n=rng.randrange(10**8,10**30)
        k=rng.randrange(2,31)
        m=rng.randrange(1,k)
        r=rng.randrange(2,n//(100*k))
        lengths=[rng.randrange(n+1) for _ in range(k)]
        lengths=[a*m*n//max(m*n,sum(lengths)) for a in lengths]
        rng.shuffle(lengths)
        js=schedule(n,lengths)
        check_jobs(n,lengths,js,m)
        for a,row in zip(lengths,js):
            # At every end the stored lower bound is a multiple of r.
            pieces=[v-u for u,v in row]
            for mode in range(4):
                ones=[(0,l,min(l,r-1),rng.randrange(l+1))[mode] for l in pieces]
                lo=0
                for x in ones: lo=(lo+x)//r*r
                # Lost count is attainable by completing ignored positions with ones.
                assert lo==sum((x//r)*r for x in ones)
                assert 0<=sum(ones)-lo<=len(row)*(r-1)
                assert sum(ones)+n-a-lo<=n-max(0,a-len(row)*(r-1))
                stats['large_piece_endpoints']+=1
        assert (n+1)**m*(n//r+1)**(k-m)>0
    rng=Random(240612149)
    for _ in range(96):
        L=rng.randrange(10**6,10**24)
        J=rng.randrange(1,301)
        v=blocks(L,J)
        # Common denominator via factorial, without fractions.
        den=prod(range(1,J+1))
        h=sum(den//j for j in range(1,J+1))
        assert sum(v)>=L and max(v)<=L
        for j,c in enumerate(v,1):
            assert (c-1)*j*h<L*den<=c*j*h
            assert (2*L*j+1)*(c+2)*h <= 3*L*L*den+9*L*J*h
        # Near-worst constructions for the two weak-counter outcomes.
        assert sum(v)>=L and 2*L-max(v)+1>=L
        stats['large_weak_cases']+=1
        stats['large_thresholds']+=J

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions required')
    for b in range(1,9): two(b)
    for N in range(1,5):
        for ls in product(range(N+1),repeat=3):
            for r in (1,2,3):
                suffix(N,ls,max(1,(sum(ls)+N-1)//N),r,N<=2)
    for L,J in product(range(1,7),range(1,5)): warm(L,J)
    compose(1,1,1,1,1,1,True)
    for L in (2,3,4,6,9):
        compose(L,3,1+L//3,3,5,7)
    adversary()
    adversarial_steps()
    large()
    print(json.dumps(stats,sort_keys=True,indent=2))
