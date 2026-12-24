"""Exact combinatorial cross-checks for arbitrary accuracy and the two different second terms."""
from fractions import Fraction as Q
from itertools import combinations
from collections import Counter
from random import Random
from math import ceil, floor
import json

rng=Random(124904)
tally=Counter()
def up(x,y): return -(-x//y)

def marked():
    # Scalar waiting inequality suffices by addition. Check every schedule,
    # every threshold and every endpoint using direct set cardinalities.
    for n in range(2,12):
        for g in range(1,n+1):
            for positions in combinations(range(n),g):
                for u in range(1,g+1):
                    P=[0]
                    marks=set(positions)
                    wait=0
                    for t in range(n):
                        R=sum(s<=t for s in positions)
                        high=sum(s<t for s in positions)>=u
                        P.append(P[-1]+high)
                        wait+=int(high and t not in marks)
                        assert R<=u+P[t+1]-P[max(0,t+1-g+u)]
                        tally['waiting prefixes']+=1
                    assert P[n]-wait==g-u

def check_rows(length,jobs):
    # Independent placement by a linear cursor followed by reduction modulo
    # the horizon. Check collisions and peak by interval endpoint sweep.
    at=0
    sweep=Counter()
    pieces={}
    for i,b in jobs:
        assert 0<b<=length and i not in pieces
        t=at%length
        y=min(t+b,length)
        parts=[(t,y)]
        if y-t<b:
            parts.append((0,b-y+t))
            assert parts[-1][1]<=t
        pieces[i]=sorted(parts)
        for a,c in parts:
            sweep[a]+=1
            sweep[c]-=1
        at+=b
    now=peak=0
    for j in sorted(sweep):
        now+=sweep[j]
        peak=max(peak,now)
    assert now==0 and peak==up(at,length)
    return peak,pieces

def plan(alpha,k,n,M,z):
    # Use exact integer substitutes M for log n and z for log log n / log n.
    # These check the algebra and schedules, not the logarithm estimates.
    J=ceil(1/alpha)-1
    delta=1-J*alpha
    assert J*z<=delta/2 and M>=16/delta and n>=2*J/delta
    B=sum(alpha*(1-i*alpha) for i in range(1,J+1))
    g=ceil(n*alpha)
    f=n-J*g
    r=up(n,M)
    c=[alpha+(B-i*alpha)*z for i in range(J)]
    assert 1-sum(c[:-1])-delta*c[-1]/alpha==alpha+(B-1+alpha)*z
    N=[floor(k*v) for v in c]
    sizes=N+[k-sum(N)]
    assert min(sizes)>=0 and 4*r<=f<=g
    groups=[]
    for i,num in enumerate(sizes):
        groups.extend([i]*num)
    short=[(i,4*r) for i,j in enumerate(groups) if j==J]
    last=[(i,4*r+(g-f if j==J-1 else 0)) for i,j in enumerate(groups) if j<J]
    h1,firstpieces=check_rows(f,short)
    h2,lastpieces=check_rows(g,last)
    assert h1<=16*k/(delta*M)+1
    assert h2+sizes[-1]<=k*(alpha+(B-1+alpha)*z)+J+1+k/(alpha**2*n)+Q(8*k,1)/(alpha*M)
    for i,j in enumerate(groups):
        pieces=[]
        if j==J:
            pieces+=firstpieces[i]
            pieces.append((n-g,n))
        else:
            pieces.append((j*g,j*g+(f if j==J-1 else g)))
            pieces.extend((n-g+a,n-g+b) for a,b in lastpieces[i])
        assert 2<=len(pieces)<=3
        assert all(a<=d for (_,a),(d,_) in zip(pieces,pieces[1:]))
        lengths=[b-a for a,b in pieces]
        assert sum(lengths)==g+4*r
        loss=sum(min(r-1,t) for t in lengths)
        assert n-sum(lengths)+loss<=n-g
        # Attain the residual maximum by independent counts in each piece.
        endpoint=actual=0
        for t in lengths:
            v=min(t,r-1)
            endpoint=(endpoint+v)//r*r
            actual+=v
        assert actual-endpoint==loss
        tally['exact rounding maxima']+=1
    tally['balanced group plans']+=1

def test_tracking(alpha):
    M=max(rng.randint(12,78),ceil(6/(1-alpha)))
    t=M*M
    reserve=Q(t)-alpha*t
    # Combine consecutive complete blocks without refreshing the initial reserve.
    for j in range(37):
        P=t//M
        r=P//M
        B=ceil(alpha*P)+5*r
        assert B<=P and reserve>=Q(t,M)
        # Worst case charges all three losses against the very first prefix.
        assert reserve-3*(r-1)>=alpha*P
        reserve+=B-3*(r-1)-alpha*P
        t+=P
        assert reserve>=Q(t,M)
        tally['successive tracking blocks']+=1

if __name__=='__main__':
    marked()
    params=[Q(j,d) for d in range(2,18) for j in range(1,d)]
    params+=[Q(1,j)+d for j in (2,3,7,16,32) for d in (Q(-1,10**6),Q(1,10**6))]
    for alpha in params:
        test_tracking(alpha)
        J=ceil(1/alpha)-1
        delta=1-J*alpha
        for k in [1,2,3,9,77,rng.randint(100,510)]:
            M=ceil(max(10**5,40*J/delta))
            z=Q(10,M)
            n=rng.randrange(M*M,10**rng.randrange(25,85))
            plan(alpha,k,n,M,z)
    print(json.dumps(tally,sort_keys=True,indent=2))
