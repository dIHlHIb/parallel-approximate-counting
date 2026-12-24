"""Exact enumerations of abstract service. No transition table is assumed."""
from collections import defaultdict
from itertools import combinations_with_replacement, product


def assignments(n, budget):
    """Count labelled calendars via remaining credit above the current date.
    Credit increases on service, otherwise decreases with reflection at 0.
    Permuting coordinates preserves the number of continuations. Branch on
    every labelled letter even when two sorted successor triples coincide.
    """
    goal = n // 7
    assert 7*goal == n
    dp = {((0, 0, 0), budget): 1}
    moves = [(a, max(0, sum(a)-1)) for a in product((0, 1), repeat=3)]
    for t in range(n):
        nxt = defaultdict(int)
        for (state, left), mult in dp.items():
            for a, cost in moves:
                if cost > left:
                    continue
                out = tuple(sorted(max(0, x+2*y-1) for x, y in zip(state, a)))
                if out[0]+n-t-1 >= goal:
                    nxt[out, left-cost] += mult
        dp = nxt
    return sum(dp.values())


def releases(n):
    """Enumerate all sorted integer starts using only suffix demand."""
    A = 4*n//7
    feasible = []
    for p in combinations_with_replacement(range(n+1), 3):
        cost = [A-x//2 for x in p]
        if all(sum(cost[i:]) <= n-p[i] for i in range(3)):
            feasible.append(p)
    assert feasible == [(0, A, 6*n//7)]
    return list(feasible[0])


def cuts(d, m, n):
    # Unit steps, half-integer releases. Scale even half-displacements
    # to integers. Choose the smallest possible allowance for each job.
    den = 2**d-1
    step = 4*den
    end = step*n
    A = end*2**(d-1)//den
    dates = [0]
    for _ in range(d):
        dates.append(A+dates[-1]//2)
    assert dates[-1] == end
    choices = []
    for bits in product((0, 1), repeat=n):
        first = next((i for i, x in enumerate(bits) if x), n)
        for p in range(0, min(first*step, dates[-2])+1, step//2):
            diff = sum(bits)*step-A+p//2
            choices.append((p, bits, max(-diff, 0), max(diff, 0)))
    count = overloads = exact = 0
    for jobs in product(choices, repeat=d*m):
        count += 1
        jobs = sorted(jobs, key=lambda x: x[0])
        p, bits, slack, surplus = zip(*jobs)
        load = list(map(sum, zip(*bits)))
        H = sum(slack)+step*sum(max(0, x-m) for x in load)
        Z = step*sum(max(0, m-x) for x in load)
        assert Z+sum(surplus) <= 2**d*H
        exact += (H == 0)
        displacement = [x-dates[i//m] for i, x in enumerate(p)]
        C = [2*H+sum(displacement[j*m:]) for j in range(d+1)]
        assert C[0] == 2*(Z+sum(surplus))
        for j in range(d):
            a, b = j*m, (j+1)*m
            x = p[b-1]
            assert max(abs(displacement[a]), abs(displacement[b-1]),
                       x-p[a]) <= m*2**(d+1)*H
            used = [sum(y*max(0, min(step, x-step*t))
                        for t, y in enumerate(row)) for row in bits[:b]]
            old = sum(sum(bits[i])*step-used[i] for i in range(a))
            idle = sum(x-p[i]-used[i] for i in range(a, b))
            assert 0 <= 2*(old+idle) <= 2*C[j+1]-C[j]
        for t, x in enumerate(load):
            if x > m:
                overloads += 1
                residual = min(sum(row[t:])*step for row in bits if row[t])
                assert residual <= (m+1)*2**(d+1)*H
    return [d, m, n, count, overloads, exact]


def run():
    trials = [[n, assignments(n, 0), releases(n)] for n in range(7, 36, 7)]
    assert all(x[1] == 6 for x in trials)
    extra = assignments(14, 1)
    assert extra == 11910
    return dict(rigid=trials, budget_one=extra,
                cuts=[cuts(*a) for a in [(2, 1, 3), (2, 1, 4), (3, 1, 3), (2, 2, 2)]])


if __name__ == "__main__":
    print(run())
