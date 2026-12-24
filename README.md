# Critical widths for parallel approximate counting

**dIHlHIb** · Version 2 · 24 December 2026 · [Paper](paper.pdf) · [LaTeX](paper.tex) · [Changes](CHANGES.md) · [Verification](SUPPLEMENT.md)

## Prior work and contribution

[Yichuan Wang, SODA 2025](https://arxiv.org/pdf/2406.12149) proved the order of the bit cost in his regime and developed the rectangle method. Open Problems 1.8 and 5.7 ask for a stronger lower bound on the number of states. A short two-stream construction settles that question. For one stream at error n/3 the linear lower bound is his Theorem 1.4, and it also covers two streams. The off-integer lower bound builds closely on his method. The main issue is the cost when the total required accuracy reaches an integer. The schedules use [McNaughton's rule](https://doi.org/10.1287/mnsc.6.1.1). [He and Yu, Theorem 12](https://arxiv.org/pdf/2612.10650#page=13) studied additive tracking with a free clock and gave bit-order bounds in a fixed-dimensional regime.

The proofs, programs and text were produced with heavy use of AI systems. Independent AI reviews re-derived the proofs of Parts I and II in earlier versions, and the text was then condensed without changing a theorem. One further independent AI review re-derived the proofs of the new Theorems 13 to 17 from working notes. Part III was then written from those notes, and its present wording has not been reviewed again. The boundary example in Section 16 arose in that review and has had no separate review. No human expert or journal has reviewed this work.

Each step supplies a whole vector of bits. A deterministic machine has a free clock and retains one state, including all saved answers. The width is the largest number of reachable states in any layer. Every real estimate must be correct on every input. Tracking requires an estimate at every prefix, with no readable transcript.

## Version 2

[Part III](paper.pdf#page=19) adds the following results. Orders in the table are up to constant factors for fixed dimension.

| Question | Answer | Where |
|---|---|---|
| Three binary streams with error $t/3$ at every time | $n^{5/3}$, compared with $n^{3/2}/\sqrt{\log n}$ at the end | Section 11, Theorem 13 |
| Prefix errors $(1-\alpha_i)t/2$ with fixed positive gains summing to an integer $0<m<k$ | $n^{m+2q/(m+1+2q)}$ for $q=k-m$ | Section 11 |
| $2m$ nonnegative balances with changes in $\{-1,0,1\}$ and terminal error $n/3$ | $n^{2m(m+1)/(2m+1)}$, including $n^{4/3}$ for two | Section 12, Theorem 14 |

When $k\log\log n/\log n$ tends to a positive finite constant, [Sections 13–15](paper.pdf#page=26) determine the exponent to additive $o(1)$ for a fixed common gain, with the subsequence conditions given there. For example, take multiples of three, ratio tending to $3/4$ and error one third of elapsed time. The exponent above $k/3$ tends to $5/6$ for output at the end and $9/5$ for tracking. The difference costs $(29/30+o(1))\log_2 n$ bits.

**The exact tie is excluded.** The terminal test applies at strict comparisons only. [Section 16](paper.pdf#page=35) gives two sequences with the same limiting data, negative gap and approach rate $\nu=v_*=1$. At the tested width with fractional exponent $4/5$ one succeeds eventually and the other fails eventually. Both have limiting offset $4/5$. This example has not been separately reviewed, and no theorem depends on it.

## Earlier results retained

[Part I](paper.tex) gives the terminal transition for unequal tolerances. At error $n/3$ and fixed $k$ the order is $n^{\lceil k/3\rceil}$ off multiples of three, $n^{3/2}/\sqrt{\log n}$ for three, and $n^{k(k/3+1)/(k+1)}$ for larger multiples of three. Theorem 2 confirms order $k\log n$ in bits even though width $(cn)^k$ fails as a general lower bound.

[Part II](further.tex) compares second terms in larger dimension. As $n$ and $k\log\log n/\log n$ diverge, tracking to error $t/3$ costs an extra $(1+o(1))k\log_2\log n$ bits over terminal error $n/3$. Requiring the same fixed tolerance $n/3$ at every time costs no extra states. Part II also treats slowly growing dimension, nonnegative balances in odd dimension and signed streams with or without a nonnegativity promise.

## Reproduce the numbers

From the repository root run the following command with Python 3.10 or later.

```sh
python3 reproduce.py
```

The default checks use only the standard library, fixed seeds and [local records](expected). The driver exits unsuccessfully on any mismatch. It checks all 349,524 binary vector words of lengths one through nine on two streams, with minimum widths

```text
4 4 4 5 5 5 6 6 6
```

The [new program](computations/regimes.py) checks prefix schedules, 69,853 signed terminal state and balance tuples, 4,270 ordered calendars, 497 strict thirds cases and exact arithmetic for the tie. These are finite tests. See [the supplement](SUPPLEMENT.md) for their scope.

For optional formal checks run `python3 reproduce.py --lean` with Lean 4.19.0 and Std. Set `LEAN` to the executable if needed. All seven modules are built afresh and 32 dependency reports are checked. The modules concern selected ingredients of Parts I and II. No full theorem has been formalized.

## Build the paper

Run `pdflatex paper.tex` with geometry, amsmath, amssymb and fontenc. Keep [further.tex](further.tex), [thresholds.tex](thresholds.tex) and [middle.tex](middle.tex) beside the main file. The included PDF uses the same body with a separate offline layout, so pagination can differ. For Part I with the common appendix and references, use

```sh
pdflatex -jobname=core '\def\CoreOnly{1}\input{paper.tex}'
```

The corresponding computation is `python3 reproduce.py --core`, optionally with `--lean`.

## Limits

The estimates concern worst-case simultaneous updates. They exclude the cost of the clock and transition logic. Updating just one named item per round changes the problem. The fixed-dimensional bounds allow constants depending on fixed positive gains. The middle-range results require a fixed common gain and give no constant-factor width guarantee. The signed even-dimensional result fixes the dimension and asks for terminal answers. The programs do not test probabilistic limit arguments.

## License and citation

[MIT for code and data, CC BY 4.0 for text](LICENSE). [Citation metadata](CITATION.cff).
