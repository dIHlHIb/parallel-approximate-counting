# Critical widths for parallel approximate counting

**dIHlHIb** · 24 December 2026 · [Paper](paper.pdf) · [LaTeX](paper.tex) · [Verification supplement](SUPPLEMENT.md)

The proofs, programs and text were produced with heavy use of AI systems. Two independent AI reviews re-derived the original core proofs. A further independent AI review re-derived the additional theorems. The reviews read earlier versions, and the text was then condensed without changing a theorem. No human expert or journal has reviewed this work.

## Prior work and contribution

[Yichuan Wang, SODA 2025](https://arxiv.org/pdf/2406.12149), proved the order of the bit cost in his regime. His Open Problems 1.8 and 5.7 ask about a stronger product bound on the **number of states**. Two streams already give a short counterexample. For one stream at error n/3 the linear lower bound is his Theorem 1.4, and it also covers two streams. The off-integer lower bound builds closely on Wang's method, and the schedule uses [McNaughton's rule](https://doi.org/10.1287/mnsc.6.1.1).

The main result is the width at the integer thresholds, including the logarithm at the first threshold. The machine reads one arbitrary vector of k bits at each of n steps, has a free clock, and must give a real estimate of every column sum on every input. Width includes all retained answers. At additive error n/3 and fixed k, the optimal widths up to constant factors are

| Number of streams | Minimum width up to a constant factor |
|---|---|
| k not divisible by three | $n^{\lceil k/3\rceil}$ |
| Three | $n^{3/2}/\sqrt{\log n}$ |
| Six, nine and larger multiples of three | $n^{k(k/3+1)/(k+1)}$ |

Part I gives the transition for unequal tolerances. Theorem 2 confirms the order $k\log n$ in bits. When both k and n grow, the leading coefficient at error n/3 is one third.

## Part II

[He and Yu, Theorem 12](https://arxiv.org/pdf/2612.10650#page=13), previously studied additive tracking with a free clock. Part II calculates the second terms for fixed common error fractions when $k\log\log n/\log n$ tends to infinity as n grows. Under this condition, requiring error t/3 at **every** time t instead of error n/3 at the end costs an extra $(1+o(1))k\log_2\log n$ bits. Requiring the fixed error n/3 at every time costs no extra states.

If each coordinate can change by minus one, zero or one in each round, the leading coefficient at terminal error n/3 becomes one half under the promise that balances stay nonnegative. Without that promise it becomes two thirds. Both statements concern growing k and n.

## Reproduce the numbers

In the repository root, run this one command with Python 3.10 or later.

```sh
python3 reproduce.py
```

The command uses the standard library, fixed seeds and local data only. It compares fresh calculations with the records in [expected](expected), runs two exact searches and verifies all 349,524 words at lengths one through nine. A discrepancy causes a nonzero exit. The final width row should be

```text
4 4 4 5 5 5 6 6 6
```

For the additional formal checks, install Lean 4.19.0 with Std and run `python3 reproduce.py --lean`. Set `LEAN` to the executable if necessary. The seven modules are built in a fresh temporary directory, one at a time. The verifier checks 32 dependency reports. No package manager or Mathlib dependency is required.

## Build the manuscript

Compile `paper.tex` with pdfLaTeX and the standard geometry, amsmath, amssymb and fontenc packages. [further.tex](further.tex) contains Part II. The included PDF uses the same text and a separate offline typesetting layout, so line and page breaks may differ. To typeset only Part I, including the common appendix and references, use a single switch.

```sh
pdflatex -jobname=core '\def\CoreOnly{1}\input{paper.tex}'
```

The corresponding computational subset is `python3 reproduce.py --core`. It also works with `--lean`.

## Limits

The estimates are deterministic worst-case bounds with simultaneous updates. They exclude the price of a time counter and transition logic. They do not apply directly to a stream updating just one named item per round. The fixed-dimensional transition uses a common positive lower bound on nontrivial gain fractions. Part II leaves the precise crossover near $k=\Theta(\log n/\log\log n)$, interior integer tracking thresholds at fixed dimension and the exact strict-stream order at fixed even dimension unresolved in this manuscript.

The computations test finite consequences. Lean verifies selected lemmas and the two-stream construction. It does not certify an entire asymptotic theorem. See the supplement for details.

## License and citation

[MIT for code and data, CC BY 4.0 for text](LICENSE). [Citation metadata](CITATION.cff).
