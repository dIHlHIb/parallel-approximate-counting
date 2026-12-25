**25 December 2026.** The README now states the ranges of the tolerance change ($v\ge0$) and of the gains (at most one, and below one for a common gain) that the theorems assume. No theorem changed.

# Lean addition · 25 December 2026

* Added `lean/Width.lean` and `lean/Checks.lean` with a proof of the two-stream answer at the start of Part I, and `STATUS.md`, `check.sh` and `lean/AXIOMS.txt`. The papers, programs, data and the seven older Lean files are unchanged.

# Version 3 · 24 December 2026

* Added Part IV in the folder [balances](balances/README.md), a separate paper with programs and data. It treats nonnegative balances at the error fractions (2^(d-1)-1)/(2^d-1) and small changes of the tolerance around them.
* At d = 2 its fixed-dimensional orders were already in Version 2 as Theorems 12 and 14. The orders for several balances and d of at least 3, the two-sided change near a threshold and the explicit bounds on the width are new.
* Updated the README and citation metadata. The papers, programs, data and Lean files of Parts I to III are unchanged.

# Version 2 · 24 December 2026

* Added Part III with full proofs for prefix accuracy at fixed integer gain, terminal accuracy for an even number of nonnegative balances, and the intermediate growth range for a fixed common gain.
* Specified the strict comparisons and subsequence limits. Section 16 adds an example of opposite width decisions at the same limiting approach-rate tie. It has not been separately reviewed.
* Added exact finite checks and reference results for these regimes. The default command now includes them. The optional Lean coverage is unchanged.
* Stated which text the AI reviews read. The proofs of Theorems 13 to 17 were reviewed as working notes, before Part III was written.

Version 1 contains the terminal width transition, the two leading regimes for growing dimension and the first signed-stream bounds. Its mathematical claims are retained.
