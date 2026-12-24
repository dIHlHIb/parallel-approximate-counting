# Verification supplement

## Exact terminal widths for two streams

The two input bits may vary independently in each round. For real outputs and error n/3 the maximum permitted diameter is floor(2n/3). Integer output would give a different problem.

| Length | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Diameter | 0 | 1 | 2 | 2 | 3 | 4 | 4 | 5 | 6 |
| Minimum width | 4 | 4 | 4 | 5 | 5 | 5 | 6 | 6 | 6 |
| Words verified | 4 | 16 | 64 | 256 | 1,024 | 4,096 | 16,384 | 65,536 | 262,144 |

### First calculation

[Backward search](computations/backward.py) uses a label of four nonnegative integers. For each stream these are lower bounds on the numbers of ones and zeros. Their sum is at most the current time. At the terminal layer both sums must reach the gain g = ceil(n/3). As in Wang's rectangle interpretation, any program has such labels by taking true minima. Conversely, if every transition leads to a label at most the current label plus the letter's increments, induction from the zero label proves these bounds. The two lower bounds determine an interval and its midpoint gives the answer. Every entry can be capped at g while preserving the step inequalities and the terminal test.

At each time take the minimal elements of the region allowed by a fixed choice of later layers. Replacing an allowed label by a smaller allowed label makes incoming inequalities easier, and its outgoing edges may be chosen afresh. Enumerate subsets of these minima up to the width budget. It suffices to use as many as possible since adding a label only expands the predecessor region. For every exact pair of prefix counts there must be a selected label below its four exact entries. A unique candidate is forced.

For each letter the predecessor region is the union of the upward closures of the successor labels minus the increments, truncated at zero. Intersect the four regions, restrict to valid labels and recurse. Accept precisely when the initial zero label survives. This proves completeness as well as soundness of the search. The program raises if a search limit is reached. [The saved records](expected/exact.jsonl) contain every tested width starting at four and all successful layer families.

### Second calculation

[The rectangle program](computations/rectangle_check.py) starts with terminal count rectangles of maximal allowed side lengths inside the count range. Any feasible smaller rectangle can be enlarged to one of these. For a chosen family the program intersects the rectangles shifted back by each possible letter in all combinations. It keeps maximal intersections, since a larger allowed rectangle can accept every incoming transition of a smaller one. It tests coverage of the whole exact count grid. This works directly with endpoints, without the first program's label representation or forced-choice rule.

At length six the second program excludes width four. At length nine it excludes width five, visiting layers of 1, 12, 60, 145, 345, 823 and 52 families before the empty set. An algorithm for a shorter horizon of equal required gain could ignore extra initial letters and add their midpoint. Thus the exclusions transfer to lengths four and five, and seven and eight, respectively. The four corner inputs require four distinct final states at every length.

For the positive certificates we build actual transitions by choosing the first valid successor, discard the labels and enumerate every word. Reconstructed terminal diameters equal the budgets in the table. The finite results do not identify asymptotic powers.

## Other computations

| Program | What it checks |
|---|---|
| [check.py](computations/check.py) | Terminal extrema on 710 programs. A separate literal calculation agrees on 50,960 words over 112 programs. Every depth-two width-two machine on two-bit letters is tested with 25 slope pairs, giving 102,400 paths over 4,096 machines. Includes deliberate decoding errors. |
| [lower.py](computations/lower.py) | True reachable count-vector sets and independent inversion of digital paths on 16,520 slope vectors over 25 programs. Checks the factorial estimate using integer products. |
| [attacks.py](computations/attacks.py) | The 90-round worked example and 432 large schedules at and near the thresholds, including exact coordinates and split jobs. Bit lengths replace logarithmic scales to test the integer inequalities. |
| [extensions.py](computations/extensions.py) | Signed reset differences, drops in adaptive paths, legal transitions under nonnegative balances, 146,505 legal ternary words in both scheduled roles, and rounding and prefix budgets. The three-phase variant is an additional construction test. |
| [general.py](computations/general.py) | Every eligible subset of marked times through length eleven, with 208,892 prefix checks. Tests 876 group schedules at common gain fractions and 5,402 tracking blocks. Uses rational parameters satisfying the scheduling hypotheses in place of logarithms. |

Only assertions and exact calculations decide the finite tests. Fixed pseudorandom seeds select test cases. Large schedules use interval lengths instead of materializing the entire stream. The substitutions above do not verify the logarithm estimates or the limiting statements.

## Lean coverage

[Core](lean/Core.lean), [Semantics](lean/Semantics.lean) and [Packing](lean/Packing.lean) cover the path rule, label witnesses, residual programs, prefix implications, grid counts in one coordinate and deterministic crossing inequalities. [Grid](lean/Grid.lean) proves finite sum exchange, factorization, a selection inequality and a crossing implication for integer masses. Applying these general results to the actual events and constants is a paper step.

[Two](lean/Two.lean) checks the two-stream algorithm on arbitrary lists of the specified lengths. [Upper](lean/Upper.lean) covers midpoint decoding, rounding and block arithmetic on given counts. [Extensions](lean/Extensions.lean) covers discrete reset and forced-step bounds, a last-low-rank implication, tracking reserve at one third and signed rounding.

The optional check compiles fresh objects with warnings as errors and inspects the declared dependency reports. Only the standard principles propext, Classical.choice and Quot.sound are allowed. No full theorem is certified. In particular, the proofs of the integrated probability bounds, random cuts, continuous slopes, weighted time integral, construction of schedule tables, asymptotics and exhaustive optimality remain outside Lean.
