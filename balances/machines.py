"""Tiny exact searches. A state is a SET of possible balances, never just a box."""
from functools import lru_cache
from itertools import product
from fractions import Fraction as Q


def feasible(n, diameter, width):
    """All deterministic one-coordinate programs, modulo safe refinements.

    A successor bucket is indivisible. A smaller bucket contained in a larger
    one may follow the larger bucket's state. If no merge is needed, keeping
    buckets separate is at least as powerful as merging now. Otherwise any
    feasible grouping merges some pair, so branch over all such pairs.
    """
    def prune(buckets):
        return tuple(sorted(x for x in set(buckets) if x and
                            not any(x != y and x | y == y for y in buckets)))

    def span(x):
        return x.bit_length() - (x & -x).bit_length()

    @lru_cache(None)
    def solve(j, states):
        if len(states) > width:
            for i, x in enumerate(states):
                for y in states[:i]:
                    z = x | y
                    if span(z) <= diameter and solve(j, prune(states + (z,))):
                        return True
            return False
        if j == n:
            return True
        nxt = tuple(z for x in states for z in (x >> 1, x, x << 1) if z)
        return solve(j + 1, prune(nxt))

    result = solve(0, (1,))
    solve.cache_clear()
    return result


def scalar():
    table = {}
    for n in range(1, 9):
        row = []
        for dmax in range(n + 1):
            lb = n // (dmax + 1) + 1
            w = next(w for w in range(lb, n + 2) if feasible(n, dmax, w))
            row.append(w)
        assert row[0] == n + 1 and row[n] == 1
        assert all(x >= y for x, y in zip(row, row[1:]))
        table[str(n)] = row
    return table


def small_vectors():
    # For n <= 2^d-1 at k=d, the radius permits diameter n-1.
    # Distinct corners force 2^k answers. Ignore all but the last letter.
    # This checks all reachable state/balance pairs with exact multiplicity.
    rows = []
    for k in (2, 3):
        letters = list(product((-1, 0, 1), repeat=k))
        pairs = {(0,) * k: 1}
        for n in range(1, 2**k):
            nxt, out = {}, {}
            for a, mult in pairs.items():
                for letter in letters:
                    b = tuple(x+y for x, y in zip(a, letter))
                    if min(b) < 0:
                        continue
                    code = tuple(int(x == 1) for x in letter)
                    assert all(lo <= v <= lo+n-1 for lo, v in zip(code, b))
                    nxt[b] = nxt.get(b, 0) + mult
                    out.setdefault(code, set()).add(b)
            assert (n-1)*(2**k-1) <= (2**k-2)*n < n*(2**k-1)
            assert len(out) == 2**k and len(nxt) == (n+1)**k
            pairs = nxt
            rows.append([k, n, len(out), sum(map(len, out.values())), sum(nxt.values())])
    return rows


def label_histories():
    """Enumerate every binary map on first-layer sign successors, and every
    two-state transition at the next layer, for two coordinates. The very
    first sign letter is forced. Incoming mergers use joint states."""
    signs = tuple(product((-1, 1), repeat=2))
    rows = [tuple(1+x for x in a) for a in signs]
    mixed = legal = extended = drops = 0
    for mask in range(16):
        layer = [[], []]
        for i, row in enumerate(rows):
            layer[(mask >> i) & 1].append(row)
        for table in range(256):
            child = [[], []]
            tests = []
            for s, histories in enumerate(layer):
                if not histories:
                    continue
                for a, letter in enumerate(signs):
                    t = (table >> (4*s+a)) & 1
                    succ = [tuple(x+y for x, y in zip(h, letter)) for h in histories]
                    good = [h for h in succ if min(h) >= 0]
                    child[t].extend(good)
                    mixed += int(0 < len(good) < len(succ))
                    allowed = all(x == 1 or min(h[i] for h in histories) > 0
                                  for i, x in enumerate(letter))
                    assert allowed == (len(good) == len(succ))
                    if allowed:
                        tests.append((t, good))
            assert sum(map(len, child)) == 9
            legal += 9
            for t, good in tests:
                for i in range(2):
                    a, b = min(h[i] for h in good), max(h[i] for h in good)
                    c, d = min(h[i] for h in child[t]), max(h[i] for h in child[t])
                    assert c <= a <= b <= d
                    drops += int(c < a or d > b)
                extended += 1
    assert mixed and drops
    return dict(tables=16*256, legal_histories=legal, mixed=mixed,
                universal=extended, wider_projections=drops)


def rank_checks():
    # Generate every attainable scalar label (any pair of legal endpoints).
    # Compute ranks by scanning the digital path without an inverse formula.
    cases = violations = jumped = intervals = 0
    for n, d in [(9, 2), (11, 3), (16, 4)]:
        p = Q((2**(d-1)-1)*n, 2**d-1)
        for c in (1, 2, 3):
            cuts = {Q(1, 16), Q(1, 8)}
            for r in range(n+2):
                if r > p:
                    cuts.update(Q(x)/(r-p) for x in range(1, n+1)
                                if Q(1, 16) < Q(x)/(r-p) < Q(1, 8))
            grid = sorted(cuts)
            for b in sorted(cuts | {(x+y)/2 for x, y in zip(grid, grid[1:])}):
                path = [(r-int(b*max(0, r-p)), c+int(b*max(0, r-p)))
                        for r in range(n+2)]
                for j in range(n):
                    for a in range((j+1)//2, j+1):
                        for z in range(j-a+1):
                            h = a+z
                            if h < j-p:
                                continue
                            def rank(x, y):
                                return next((i for i, (u, v) in enumerate(path)
                                             if u >= x and v >= y), n+2)
                            r = rank(a, z)
                            if r > j:
                                continue
                            tight = (a, z) == path[r]
                            plus = (path[r+1][0] > a) if tight else (a < path[r][0])
                            forced = not plus and 2*a == j
                            plus |= forced
                            r2 = rank(a+int(plus), z+int(not plus))
                            assert r2 <= j+1
                            if r2 > r+int(tight):
                                assert forced
                                s = j+1
                                assert r2 <= Q(s, 2)+1+max(0, s-2*p)/8
                                violations += 1
                            if r2 > r+1:
                                jumped += 1
                            if h-c > p:
                                for gap in (0, 1, 2):
                                    x = b*(h-c-p+gap)
                                    assert (c+r-h <= gap) == (z-c <= x < z-c+gap+1)
                                    intervals += 1
                            cases += 1
    # A forced move can jump by two. At time 48 on the n=49 path
    # with cap 8 and slope 1/8, (24,8) is tight. Plus is compulsory.
    def first(x):
        for r in range(50):
            f = int(max(0, r-Q(49, 3))/8)
            if r-f >= x and 8+f >= 8:
                return r
    assert (first(24), first(25)) == (24, 26)
    assert violations and intervals
    return dict(labels=cases, free_rises=violations, grid_multi_step=jumped,
                separate_forced_jump=[first(24), first(25)],
                gap_equivalences=intervals)


def run():
    return dict(scalar=scalar(), vectors=small_vectors(),
                joint=label_histories(), ranks=rank_checks())


if __name__ == "__main__":
    print(run())
