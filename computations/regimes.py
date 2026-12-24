"""Finite tests for Part III. Use only exact integer and rational comparisons."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import ceil, floor
import json


def peak_and_pairs(n, T):
    """Literal two-stream state and actual balances. Lower index wins a tie."""
    a = 2*n//3
    r = T//2
    assert r and 3*T <= a
    words = {(0, 0, (-1, 0, 0, 0))}
    peak = 1
    ties = 0
    for t in range(1, n+1):
        after = set()
        for x, y, (winner, flag, u, v) in words:
            for i, j in product((-1, 0, 1), repeat=2):
                if min(x+i, y+j) < 0:
                    continue
                letter = (i, j)
                w, crossed, early, late = winner, flag, u, v
                if t <= a:
                    if w < 0:
                        d = (u+1-i, v+1-j)
                        if min(d) >= T:
                            ties += 1
                        crossed = int(max(d) >= T)
                        if crossed or t == a:
                            w = int(d[0] < T and crossed)
                            early, late = 2*t-d[1-w], 0
                        else:
                            early, late = d
                    else:
                        early += 1+letter[1-w]
                elif t <= a+2*r:
                    early += 1+letter[1-w]
                elif t > a+T:
                    late += letter[w]
                if t in (a, a+2*r):
                    early -= early % r
                after.add((x+i, y+j, (w, crossed, early, late)))
        words = after
        peak = max(peak, len({s for _, _, s in words}))
    assert ties
    return peak, words


def factored(n, T):
    """Compute each one-column history by its first trigger time.
    Decide the winner only after both first-passage classes are known.
    """
    a = 2*n//3
    r = T//2
    # Balance, first hit, balance at a, signed increment in extra piece, late suffix.
    states = {(0, n+1, 0, 0, 0)}
    for t in range(1, n+1):
        out = set()
        for bal, hit, start, piece, tail in states:
            for x in (-1, 0, 1):
                b = bal+x
                if b < 0:
                    continue
                first = min(hit, t) if t <= a and t-b >= T else hit
                out.add((b, first, b if t == a else start,
                         piece+x*int(a < t <= a+2*r), tail+x*int(t > a+T)))
        states = out
    survivor, retired = defaultdict(set), defaultdict(set)
    for b, hit, start, piece, tail in states:
        value = ((a+start)//r + (piece+2*r)//r)*r
        survivor[hit].add((b, value))
        retired[hit].add((b, tail))
    result = set()
    for left, right in product(retired, repeat=2):
        w = int(right < left)
        h, s = sorted((left, right))
        for (b, end), (v, value) in product(retired[h], survivor[s]):
            x, y = (v, b) if w else (b, v)
            result.add((x, y, (w, int(h <= a), value, end)))
    return result


def signed():
    out = []
    for n, T, target, count in [(9,2,72,1364),(13,2,196,9858),(14,3,155,9537),
                                (19,4,189,18216),(23,5,203,30878)]:
        peak, pairs = peak_and_pairs(n, T)
        assert pairs == factored(n, T)
        assert (peak, len(pairs)) == (target, count)
        a, r = 2*n//3, T//2
        for x, y, (w, hit, z, tail) in pairs:
            lo, hi = (0, a) if hit else (a-2*T, a+T)
            b, v = ((x, y) if w == 0 else (y, x))
            assert lo <= b-tail <= hi and 3*(hi-lo) <= 2*n
            diameter = 2*(n-a-2*r)+2*(r-1)
            assert z <= v+n <= z+diameter and 3*diameter <= 2*n
        out.append([n, T, peak, len(pairs)])
    return out


def tracking(weights, d, P, length, unit, tail):
    """All binary counts at every retained endpoint, represented by bit sets.
    Start with P exact bits. Exercise the switch, split service and truncation.
    """
    k = len(weights)
    rows, remainder = divmod(sum(weights), d)
    assert not remainder and 0 < tail < length
    used = [set() for _ in range(length)]
    pieces = [set() for _ in range(length)]
    cursor = 0
    for i, a in enumerate(weights):
        for j in range(a*length//d):
            t = cursor % length
            assert i not in used[t]
            used[t].add(i)
            if t == length-1 or j+1 == a*length//d:
                pieces[t].add(i)
            cursor += 1
    assert max(map(len, used)) <= rows
    visits = 0
    for i, a in enumerate(weights):
        r = unit if a < d else 1
        states = defaultdict(int)
        for y in range(P+1):
            states[y//r*r] |= 1 << y
        gain = P-(r-1)
        for step in range(3*length+tail+1):
            t = P+step
            assert d*gain >= a*t
            for v, mask in states.items():
                assert not mask & ((1 << v)-1)
                assert mask.bit_length()-1-v <= t-gain
                visits += 1
            if step == 3*length+tail:
                break
            j = step % length
            after = defaultdict(int)
            for v, mask in states.items():
                for bit in (0, 1):
                    w = v + bit*int(i in used[j])
                    if i in pieces[j]:
                        w = w//r*r
                    after[w] |= mask << bit
            gain += int(i in used[j])-(r-1)*int(i in pieces[j])
            states = after
    return visits


def scales():
    # Theorem 13 at powers for which n^p is an exact integer.
    cases = 0
    for w, d in [([1,1,1],3),([1,1],2),([3,1,2],3),([1,99],100),([1]*5,5)]:
        k, m = len(w), sum(w)//d
        q = k-m
        M = max([12*k]+[ceil(Q(6*d,d-a)) for a in w if a < d])
        for base in (2**22,10**10,10**20):
            n, P = base**(m+1+2*q), base**(m+2*q)
            assert P**(m+1+2*q) == n**(m+2*q)
            length = P//(4*M)
            r = length**2//(100*n)
            assert r >= 1 and M**2 < P
            assert length+1+Q(n,length)+(3+Q(2*n,length))*r <= Q(P,M)
            assert sum(a*length//d for a in w) <= m*length
            cases += 1
    return cases


def calendars():
    """Compare suffix cuts (33) to every time-subset cut.
    The extra unsorted example also has a direct two-job obstruction.
    """
    tested = positive = 0
    def demand(rows, release, full):
        n = len(rows)
        masks = range(1 << n) if full else [(1 << n)-(1 << j) for j in range(n+1)]
        best = n
        for mask in masks:
            capacity = sum(v for t, v in enumerate(rows) if mask >> t & 1)
            outside = [n-u-(mask >> u).bit_count() for u in release]
            while sum(max(0,best-v) for v in outside) > capacity:
                best -= 1
        return best
    for n in range(1, 5):
        for k in range(1, 5):
            for low in combinations_with_replacement(range(k+1), n):
                rows = low[::-1]
                for rel in combinations_with_replacement(range(n), k):
                    j = demand(rows, rel, False)
                    assert j == demand(rows, rel, True)
                    positive += int(j>0)
                    tested += 1
    assert [demand([0,2,1,1], [0,2], f) for f in [False,True]] == [2,1]
    return [tested, positive]

def thirds():
    """Direct strict decisions and independent checks via (27) and (28).
    Check all window breakpoints of explicit upper witnesses for nonflat cases.
    """
    count = flat = delayed = 0
    for a in (Q(i,12) for i in range(1,25)):
        for x in (Q(i,24) for i in range(1,24)):
            if (a-x).denominator == 1 or (2*a-x).denominator == 1:
                continue
            d, e = ceil(a-x), ceil(2*a-x)
            def level(j):
                return min(Q(1), Q(1,3)+(j+x)/(3*a))
            assert (level(0)>=Q(2,3)) == (d==0)
            if d:
                assert d <= e and e+d-1 < e+a-x < e+d
                # Delay the first d jumps from 1/3. The remaining jumps are at 2/3.
                gap = min(level(0)-Q(1,3), level(d)-Q(2,3))
                s = Q(1,3)+gap/10
                v = Q(2,3)
                def primitive(t):
                    return level(0)*min(t,s)+level(d)*max(0,min(t,v)-s)+max(0,t-v)
                for t in [0,Q(1,3),s,v,s+Q(1,3),1]:
                    assert primitive(t)-primitive(max(0,t-Q(1,3))) >= t/3
                assert 3*(d*(1-s)+(e-d)*(1-v)) < e+d
                delayed += 1
            else:
                vstar = (1-x)/a
                if x == a*(1+vstar) or x+e == 2*a*(1+vstar):
                    continue
                ok = x > a*(1+vstar) and x+e > 2*a*(1+vstar)
                assert e in (0,1)
                assert ok == (3*x>2+2*a if e == 0 else 2*x>1+a)
                flat += 1
            count += 1
    a = Q(1,4)
    terminal = (2+2*a)/3
    every = 4*a+Q(4,5)
    assert every-terminal == Q(29,30)
    return [count, delayed, flat, str(terminal), str(every), str(every-terminal)]


def boundary():
    # With u=c'/c0, v*=1/u. All irrational margin checks use positive squares.
    p, k = 1, 1
    for _ in range(128):
        assert p*p+1 == 2*k*k and p*p < 2*k*k < (p+1)**2
        assert p >= k
        p, k = 3*p+4*k, 2*p+3*k
    x = Q(4,5)
    for j in range(10, 110):
        for sign in [-1, 1]:
            u = 1+Q(sign,j)
            alpha_c = u/5
            vstar = (1-x)/alpha_c
            power = (1+vstar)/2
            assert 2*(u/5)**2 < x**2  # e=0
            if sign < 0:
                assert 1 < power < vstar
            else:
                assert vstar < power < 1 and 1-alpha_c*power < x
                assert 2*((1+power)*u/5)**2 < x**2
    return [128, 100]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    data = {
        "signed": signed(),
        "prefix_fields": [tracking(*args) for args in
                          [([1,1,1],3,100,17,3,6),([1,1],2,120,19,4,15),
                           ([3,1,2],3,150,22,4,9),([3,3,2,2],5,172,23,4,1)]],
        "large_scales": scales(),
        "calendars": calendars(),
        "thirds": thirds(),
        "boundary": boundary()
    }
    print(json.dumps(data, sort_keys=True, indent=2))
