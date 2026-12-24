"""Construction tests. Every date and every error comparison is exact."""
from fractions import Fraction as Q
from itertools import product


def power_floor(n, k):
    a, b = 0, n+1
    target = n**k
    while a+1 < b:
        mid = (a+b)//2
        if mid**(k+1) <= target:
            a = mid
        else:
            b = mid
    assert a**(k+1) <= target < (a+1)**(k+1)
    return a


def early(n, T, a):
    # All attainable pairs of deficits before selection. No crossing
    # restriction on the survivor of a tie. The first hit is irreversible.
    start = {(0, 0)}
    flags = set()
    for t in range(1, a+1):
        nxt = set()
        for x, y in start:
            for dx, dy in product(range(3), repeat=2):
                u, v = x+dx, y+dy
                if max(u, v) > t:
                    continue
                if max(u, v) < T:
                    nxt.add((u, v))
                    continue
                who = 0 if u >= T else 1
                flags.add((who, min(u, v) >= T, max(u, v) > T))
                assert (u, v)[who] >= T
        start = nxt
        assert len(start) <= T*T
    assert start and a >= 2*T and a <= n
    assert (0, True, True) in flags and (1, False, True) in flags
    return len(start), len(flags)


def propagate(n, start, lo, hi, pieces, r, radius, deficit=False):
    """For each retained field value store a bit set of true balances.
    A right shift automatically discards the illegal move at zero.
    The initial interval is a superset, independent of other roles.
    """
    fields = {0: (1 << (hi+1)) - (1 << lo)}
    visits = 0
    for j in range(start, n):
        take = any(s <= j < t for s, t, _ in pieces)
        save = any(t == j+1 and rounded for _, t, rounded in pieces)
        new = {}
        for value, mask in fields.items():
            for x, possible in [(-1, mask >> 1), (0, mask), (1, mask << 1)]:
                if not possible:
                    continue
                v = value + (1 + (-x if deficit else x) if take else 0)
                if save:
                    v -= v % r
                new[v] = new.get(v, 0) | possible
        fields = new
        visits += len(fields)
    missed = n-start-sum(t-s for s, t, _ in pieces)
    uncertainty = 2*missed+(r-1)*sum(flag for _, _, flag in pieces)
    span = hi-lo+uncertainty
    assert span <= 2*radius
    worst = 0
    for v, mask in fields.items():
        lower = lo+v-(n-start)
        if deficit:
            lower = lo+n-start-v-uncertainty
        least, most = (mask & -mask).bit_length()-1, mask.bit_length()-1
        assert lower <= least <= most <= lower+span
        worst = max(worst, most-least)
    return [span, worst, visits]


def pilot(n):
    T = power_floor(n, 3)
    a, b, c = 4*n//7, 6*n//7-T//4, n-T//16
    r = (n-c)//2
    assert a >= 2*T and a < b < c and r >= 1
    radius = Q(3*n, 7)
    second = [(a, b, True), (c+r, c+2*r, True)]
    rows = []
    for s, lo, hi, parts in [
        (0, 0, 0, [(0, a, True), (c, c+r, True)]),
        (a, 0, a-T, second), (a, a-T+1, a, second),
        (b, 0, b, [(b, c, True)])]:
        rows.append(propagate(n, s, lo, hi, parts, r, radius))
    return dict(n=n, dates=[T, a, b, c, r], roles=rows)


def calendar(n, d, k, shift):
    """Sweep all run endpoints and evaluate the interval formula per job.
    A negative shift tightens the radius. Test loose shifts beyond N only.
    """
    m = (k+d-1)//d
    den = 2**d-1
    P = Q(n*(2**(d-1)-1), den)
    A = n-P
    a = [0]
    x = Q(0)
    for _ in range(d):
        x = A+x/2
        a.append(int(x))
    assert x == n
    full = k == d*m
    N = power_floor(n, k)
    tight = shift < 0
    loose = shift > 0
    guided = full and not loose
    assert not shift or full
    h = -2*shift if tight else 0
    T = N
    if tight:
        factor = 16*4**d*k
        # ceil(factor * n^(k/(k+1))) by exact integer comparison
        target = factor**(k+1)*n**k
        left, right = factor*N, factor*(N+1)
        while left < right:
            mid = (left+right)//2
            if mid**(k+1) >= target:
                right = mid
            else:
                left = mid+1
        T = left+factor*(1-shift)
    if guided:
        assert a[1]-h >= 2*T
        reserve = T//4**(d-1)
        r = reserve//((k-m)*(2 if tight else 1))
        assert r >= 2*h
    elif loose:
        assert shift > N
        reserve, r = 0, shift
    else:
        r = n//(2*k*den)
        reserve = n-a[-2]
    assert r >= 1
    events = {}
    def run(s, t):
        assert 0 <= s < t <= n
        events[s] = events.get(s, 0)+1
        events[t] = events.get(t, 0)-1
    repair = n-reserve
    for col in range(k):
        stage, row = divmod(col, m)
        def date(j):
            base = a[j] - (h if 0 < j < d else 0)
            return base - (T//4**(j-1) if guided and row == 0 and j >= 2 else 0)
        s, t = date(stage), date(stage+1)
        run(s, t)
        prior = s
        if guided and col == m:
            prior = max(s-T, T-1)
        served = t-s
        if stage < d-1 and not loose:
            size = r+2*h
            run(repair, repair+size)
            repair += size
            served += size
            rounds = 2
        else:
            rounds = int(stage < d-1 or (guided and row == 0))
        span = prior+2*(n-s-served)+rounds*(r-1)
        assert span <= 2*(P+shift)
    load = 0
    for t in sorted(events):
        load += events[t]
        assert 0 <= load <= m
    assert load == 0 and repair <= n
    return k


def two_stage():
    # Separate two-stage schedule. Deficits throughout the survivor run.
    n = 120
    T = power_floor(n, 2)
    a, r = 2*n//3, T//2
    assert 3*T <= a
    intervals = [(0, 0, 0, [(0, a, True), (a, a+2*r, True)], True),
                 (a+T, 0, a, [(a+T, n, False)], False),
                 (a+T, a-2*T, a+T, [(a+T, n, False)], False)]
    return [propagate(n, s, l, u, pieces, r, Q(n, 3), rev)
            for s, l, u, pieces, rev in intervals]


def run():
    trials = jobs = 0
    for d in range(2, 7):
        for k in sorted({1, d-1, d, d+1, 2*d}):
            n = (10**(d+5)+1)**(k+1)+3
            for shift in ([0, -1, -power_floor(n, k)*2, power_floor(n, k)*2+1]
                          if k % d == 0 else [0]):
                jobs += calendar(n, d, k, shift)
                trials += 1
    examples = [pilot(n) for n in (256, 280, 333, 512)]
    assert [x[0] for x in examples[1]["roles"]] == [238, 204, 179, 232]
    return dict(selection=early(21, 7, 14), pilot=examples,
                two_stage=two_stage(), calendars=trials, jobs=jobs)


if __name__ == "__main__":
    print(run())
