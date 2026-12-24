"""Exact checks for new proof steps and adversarial schedules. Python 3.10+."""
from itertools import product
from collections import Counter
from fractions import Fraction as Q
from random import Random
import json

rng=Random(240612149)
events=Counter()
def ceildiv(a,b): return -(-a//b)
def combos(x):
    return product(*x)
def path(u,j):
    a=j*u.numerator//u.denominator
    return a,j-a

def rank(u,a,z):
    # Solve floor(uj)>=a, ceil((1-u)j)>=z separately.
    p,q=u.numerator,u.denominator
    return max(ceildiv(a*q,p),1+(z-1)*q//(q-p),0)

def path_step(u,a,z):
    j=rank(u,a,z)
    t,v=path(u,j)
    assert a<=t and z<=v
    if j:
        i,r=path(u,j-1)
        assert a>i or z>r
    if t+v==a+z:
        return path(u,j+1)[0]-a
    return int(t>a)

def reset_exhaustive():
    # Compare with literal path construction for signed differences after a cut.
    for u in (Q(1,4),Q(5,16),Q(1,2),Q(9,16),Q(3,4)):
        points=[path(u,j) for j in range(65)]
        for a,z in product(range(-10,11),repeat=2):
            j=next(i for i,(x,y) in enumerate(points) if x>=a and y>=z)
            h=max(a,0)+max(z,0)
            D=j-a-z
            assert j==rank(u,max(0,a),max(0,z)) and D>=j-h>=0
            assert abs(a-u*(a+z))<=D+1
            for d in (1,5,29):
                weight=1+h*int(j==h)+Q(h*d,(d+D)**2)
                assert weight*(d+D)**2 >= d*(d+j)
            events['signed reset pairs']+=1

def random_paths():
    # Use independent signed differences and sporadic maxima drops.
    for _ in range(160):
        n=rng.randrange(48,801)
        p=Q(rng.randrange(96,161),256)
        a=z=lasta=lastz=0
        lengths=[]
        finished=0
        v=0
        for t in range(n):
            if not t or rng.randrange(15)==0:
                if t: finished+=D
                lasta,lastz=a,z
                u=p+(-1 if a>=p*(a+z) else 1)*Q(rng.randint(16,32),256)
                lengths.append(0)
                v=0
            x,y=max(0,a-lasta),max(0,z-lastz)
            assert v==rank(u,x,y)
            move=path_step(u,x,y)
            a+=move
            z+=1-move
            if rng.randrange(11)==0: a=rng.randrange(a+1)
            if rng.randrange(11)==0: z=rng.randrange(z+1)
            lengths[-1]+=1
            j=rank(u,max(0,a-lasta),max(0,z-lastz))
            assert j<=v+int(v==x+y)
            D=j-(a+z-lasta-lastz)
            assert D>=0
            assert abs(a-p*(a+z))<=max(lengths)+2*(finished+D)+len(lengths)
            v=j
            events['adaptive path steps']+=1

def strict_word_checks():
    # At n=6 use m=1 and r=1, then at n=12 use r=2. Each coordinate
    # is independent, so testing both roles suffices on their product.
    for n,r in [(6,1),(7,1),(8,1),(12,2)]:
        a=2*n//3
        def visit(t,s,early,late):
            if t==n:
                assert abs(3*(early-n)+n-3*s)<=n
                assert abs(6*(late+a-n)+3*a-6*s)<=2*n
                events['strict legal words in both roles']+=1
                return
            for y in range(-1,2):
                if s+y<0: continue
                next_e=early+int(t<a+2*r)*(y+1)
                if t+1 in {a,a+2*r}: next_e=next_e//r*r
                visit(t+1,s+y,next_e,late+int(t>=a)*(y+1))
        visit(0,0,0,0)

def strict_machine():
    # All legal sign prefix pairs, grouped by a program that forgets at
    # varying times. Deficits are computed with true witnesses, not boxes.
    for n in range(3,13):
        words=list(product((0,1),repeat=2))
        for sample in range(5):
            layers=[{0:{(0,0)}}]
            edges=[]
            for t in range(n):
                following={}
                table={}
                for state,pairs in layers[-1].items():
                    for letter in words:
                        for v in pairs:
                            x,y=v[0]+letter[0],v[1]+letter[1]
                            if min(2*x,2*y)<t+1: continue
                            if sample==0:
                                target=(x,y)
                            else:
                                if (state,letter) not in table:
                                    table[state,letter]=rng.randrange(2*sample+1)
                                target=table[state,letter]
                            table[state,letter]=target
                            following.setdefault(target,set()).add((x,y))
                layers.append(following)
                edges.append(table)
            for slopes in product((Q(15,16),Q(63,64),Q(127,128)),repeat=2):
                state=0
                for t in range(n):
                    counts=list(zip(*layers[t][state]))
                    label=[(min(c),t-max(c)) for c in counts]
                    b=tuple(1 if 2*a==t else path_step(u,a,z)
                            for u,(a,z) in zip(slopes,label))
                    moved={(x+b[0],y+b[1]) for x,y in layers[t][state]}
                    state=edges[t][state,b]
                    assert moved<=layers[t+1][state]
                    for u,(a,z),vals in zip(slopes,label,zip(*layers[t+1][state])):
                        F=rank(u,a,z)
                        G=rank(u,min(vals),t+1-max(vals))
                        if 2*a==t:
                            assert G<=max(F,ceildiv((a+1)*u.denominator,u.numerator))
                        else: assert G<=F+int(F==a+z)
                    events['strict state transitions']+=1

def charge_bound():
    # Integral of 1/(4/3-x) by products of rational endpoint ratios.
    # Test the stronger ratio >= 2*(1-14 eps) before using logarithms.
    for _ in range(3000):
        inv=rng.randrange(64,10**6)
        n=rng.randrange(4*inv,10**rng.randrange(8,85))
        cap=(4*n*inv-12*n)//(3*inv)
        s=rng.randrange(min(cap,n)+1)
        na=max(0,ceildiv(4*n*inv-3*s*inv-12*n-6*inv,6*inv))
        # If realizable, an earliest subinterval gives a telescoping product.
        if na<=n-s:
            assert (4*n-3*s)*inv >= 2*(inv-14)*(4*n-3*(s+na))
            events['strict endpoint product tests']+=1

def stress_schedules():
    for _ in range(720):
        n=rng.randrange(10**6,10**rng.randrange(8,105))
        M=rng.randrange(12,420)
        k=rng.randrange(1,231)
        t=rng.randrange(M*M,n)
        P=t//M
        r=P//M
        B=ceildiv(P,3)+5*r
        assert 1+(t+P)//r<=6*M*M
        rows=ceildiv(k*B,P)
        assert 3*M*rows<=k*M+18*k+3*M
        sweep=Counter()
        for i in range(k):
            begin=B*i%P
            end=begin+B
            pieces=[(begin,min(P,end))]
            if end>P: pieces.append((0,end-P))
            assert sum(y-x for x,y in pieces)==B
            if len(pieces)==2: assert pieces[-1][1]<=begin
            for x,y in pieces: sweep[x]+=1; sweep[y]-=1
            # All skipped positions may be filled with ones. After each
            # completed piece the remainder can cost at most r-1.
            best=ceildiv(t,3)+ceildiv(t,M)
            for u in {0,P,rng.randrange(P+1),*(x for x,_ in pieces),*(y for _,y in pieces)}:
                gross=sum(max(0,min(u,y)-x) for x,y in pieces)
                loss=(r-1)*(1+sum(y<=u for x,y in pieces))
                assert 3*(best+gross-loss)>=t+u
                if u==P: assert 3*M*(best+gross-loss)>=(t+P)*(M+3)
                events['tracking prefix budgets']+=1
        active=0
        for j in sorted(sweep):
            active+=sweep[j]
            assert 0<=active<=rows
        assert active==0
        events['tracking row allocations']+=1
        # The three-phase construction only needs P and r to be feasible.
        p=n//3
        r=ceildiv(n,100*M)
        a=4*r+1
        assert a<=p
        assert ceildiv(k,p//a)*100*M<=72*k+100*M
        for x,y in [(p,a),(a,p)]:
            v0=rng.randrange(x+1)
            choices=[0,y,rng.randrange(y+1)]
            for v1 in choices:
                z=(v0//r*r+v1)//r*r
                assert z<=v0+v1 and v0+v1+n-x-y<=z+n-ceildiv(n,3)
                events['two-piece endpoint tests']+=1
        a=2*n//3
        for r in [ceildiv(n,100*M),(n-a)//(2*ceildiv(k,2))]:
            assert a+2*r<=n
            assert 3*(2*(n-a-2*r)+2*(r-1))<=2*n
            events['strict large diameter tests']+=1

if __name__=='__main__':
    reset_exhaustive()
    random_paths()
    strict_word_checks()
    strict_machine()
    charge_bound()
    stress_schedules()
    print(json.dumps(events,sort_keys=True,indent=2))
