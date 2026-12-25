# Partial Lean proof

| Claim of the README and papers | Coverage |
|---|---|
| Part I, Section 1: two streams, n = 6b, error n/3, width 4(3b+1) suffices | **PROVED in full** by `Width.twoStream` in [Width.lean](lean/Width.lean), for every b ≥ 1 |
| Width (cn)^k is not necessary in general at error n/3 | **PROVED in full** for k = 2 by `Width.noQuadratic`: for every c > 0 there are arbitrarily large n with a machine of width below (cn)² |
| A linear number of states is also necessary for two streams (known earlier) | **NOT covered** |
| Part I, Theorems 1 to 3: the width law, growing dimension and the transition at an integer | **NOT covered** |
| Lemma 4, the path rule | **PROVED in part** by `Counting.drift` in [Core.lean](lean/Core.lean), for any path with unit steps that eventually dominates every label. `digital` in [Packing.lean](lean/Packing.lean) supplies such paths for rational slopes |
| Lemma 5, the prefix restriction | **PROVED in part** by `prefix_floor` and `extremal_floor` in Core.lean, with the bound B for shorter programs as a hypothesis |
| Relations (2) and the grid counts behind (3) | **PROVED in part** by `growth`, `packing_budget`, `tight_count` and `loose_count`, as integer inequalities |
| Lemma 6, Corollary 7 and the resulting lower bounds | **NOT covered**. [Grid.lean](lean/Grid.lean) and Packing.lean prove single counting steps |
| The schedules that attain the upper bounds | **NOT covered**. [Upper.lean](lean/Upper.lean) proves rounding and block arithmetic only |
| Part II and Part III | **NOT covered**. [Extensions.lean](lean/Extensions.lean) proves single inequalities used there |
| Part IV, balances | **NOT covered** |
| Minimum widths 4 4 4 5 5 5 6 6 6 for lengths 1 to 9 | **NOT covered** |

## Reading the statements

* `Machine w` has w states, one start state and a transition that may use the time, the state and the whole input vector. The number of reachable states in any layer is therefore at most w. The clock is free and the answer depends on the last state only.
* An input vector is an infinite row of bits. The two-stream machine reads the first two and ignores the rest.
* `Runs P t q cs` says that some input of length t leads to state q with the pairs `cs`, where `(cs j).a` counts the ones and `(cs j).z` the zeros of stream j. `Width.covers` in [Checks.lean](lean/Checks.lean) proves that every input has such a run and that the first entry is its true count.
* `Accurate P n read` says that after n steps the answer z for each of the first two streams satisfies |z/2 − count| ≤ n/3. Answers are stored in half units and the inequality is multiplied by six.
* In `noQuadratic` the constant is c = 1/q for an arbitrary natural number q. The statement w·q² < n² says that the width is below (n/q)². For q = 0 it carries no information.
* `Width.extreme` shows that this machine attains the error n/3 for b = 2 on the zero input.
* `Two.correct` is the earlier form of the same algorithm on lists of input letters.

## Rebuilding and trust

`sh check.sh` rejects proof holes and added axioms in the sources, builds in a fresh temporary directory with the installed standard library and compares the reports with [AXIOMS.txt](lean/AXIOMS.txt). Nothing is downloaded.

The theorems use only `propext`, `Classical.choice` and `Quot.sound`. None uses native evaluation.

The seven files Core, Semantics, Packing, Grid, Two, Upper and Extensions are unchanged from the earlier release. Width.lean and Checks.lean are new.

As with the paper, the formalization and its review used AI systems extensively. No human expert or journal has reviewed this work.
