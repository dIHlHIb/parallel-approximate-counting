# Critical widths for parallel approximate counting

**dIHlHIb** · Version 3 · 24 December 2026 · [Paper, Parts I to III](paper.pdf) · [LaTeX](paper.tex) · [Paper, Part IV](balances/paper.pdf) · [Changes](CHANGES.md) · [Verification](SUPPLEMENT.md)

## Prior work and contribution

[Yichuan Wang, SODA 2025](https://arxiv.org/pdf/2406.12149) proved the order of the bit cost in his regime and developed the rectangle method. Open Problems 1.8 and 5.7 ask for a stronger lower bound on the number of states. A short two-stream construction settles that question. For one stream at error n/3 the linear lower bound is his Theorem 1.4, and it also covers two streams. The off-integer lower bound builds closely on his method. The main issue is the cost when the total required accuracy reaches an integer. The schedules use [McNaughton's rule](https://doi.org/10.1287/mnsc.6.1.1). [He and Yu, Theorem 12](https://arxiv.org/pdf/2612.10650#page=13) studied additive tracking with a free clock and gave bit-order bounds in a fixed-dimensional regime.

The proofs, programs and text were produced with heavy use of AI systems. Independent AI reviews re-derived the proofs of Parts I and II in earlier versions, and the text was then condensed without changing a theorem. One further independent AI review re-derived the proofs of the new Theorems 13 to 17 from working notes. Part III was then written from those notes, and its present wording has not been reviewed again. The boundary example in Section 16 arose in that review and has had no separate review. Two independent AI reviews re-derived the proofs of Part IV, the second from the text published here. No human expert or journal has reviewed this work.

Each step supplies a whole vector of bits. A deterministic machine has a free clock and retains one state, including all saved answers. The width is the largest number of reachable states in any layer. Every real estimate must be correct on every input. Tracking requires an estimate at every prefix, with no readable transcript.

## New in Version 3: nonnegative balances at a family of error thresholds

[Part IV](balances/README.md) is a separate paper with its own theorem numbers, programs and data. The input has $n$ steps, each a whole vector in $\lbrace -1,0,1\rbrace^k$. Balances start at zero and stay nonnegative. Only the final balances are estimated, and the width counts all retained states of an arbitrary joint machine.

For fixed integers $d\ge2$ and $k\ge1$ let the absolute error be

$$P=n\frac{2^{d-1}-1}{2^d-1}.$$

* If $d$ does not divide $k$, the minimum width has order $n^{\lceil k/d\rceil}$. If $k=dm$, it has order $n^{k(m+1)/(k+1)}$. For three balances at error $3n/7$ this is $n^{3/2}$, with no logarithmic factor.
* For $k=dm$ and a change of size $0\le v=o(n)$ in the tolerance, put $N=n^{k/(k+1)}$. The order is $(N+v)^{m+1}$ at error $P-v$ and $n^k/(N+v)^{k-m}$ at error $P+v$.
* Explicit bounds for large $n$ also control the exponent up to $o(1)$ when $k(\log(2k)+d)=o(\log n)$.

**Already known from the earlier parts.** At $d=2$ the error is $n/3$, and the fixed-dimensional orders are Theorem 12 of [Part II](further.tex) for odd $k$ and Theorem 14 of [Part III](thresholds.tex) for even $k$. They are not new here. For a single balance the linear order at every $d$ follows from the binary problem in Part I and exact counting. Theorem 12 also has a different estimate in bits for growing dimension at $d=2$. Part IV reuses the earlier adaptive choice of a deferred balance and the paths through minimum sign counts. New are the orders for several balances at $d\ge3$, the change of width near a threshold and the explicit bounds on the width. A limited literature search found no earlier statement of these.

## Added in Version 2

[Part III](paper.pdf#page=19) adds the following results. Orders in the table are up to constant factors for fixed dimension.

| Question | Answer | Where |
|---|---|---|
| Three binary streams with error $t/3$ at every time | $n^{5/3}$, compared with $n^{3/2}/\sqrt{\log n}$ at the end | Section 11, Theorem 13 |
| Prefix errors $(1-\alpha_i)t/2$ with fixed gains $0<\alpha_i\le1$ summing to an integer $0<m<k$ | $n^{m+2q/(m+1+2q)}$ for $q=k-m$ | Section 11 |
| $2m$ nonnegative balances with changes in $\lbrace -1,0,1\rbrace$ and terminal error $n/3$ | $n^{2m(m+1)/(2m+1)}$, including $n^{4/3}$ for two | Section 12, Theorem 14 |

When $k\log\log n/\log n$ tends to a positive finite constant, [Sections 13–15](paper.pdf#page=26) determine the exponent to additive $o(1)$ for a fixed common gain $0<\alpha<1$, with the subsequence conditions given there. For example, take multiples of three, ratio tending to $3/4$ and error one third of elapsed time. The exponent above $k/3$ tends to $5/6$ for output at the end and $9/5$ for tracking. The difference costs $(29/30+o(1))\log_2 n$ bits.

**The exact tie is excluded.** The terminal test applies at strict comparisons only. [Section 16](paper.pdf#page=35) gives two sequences with the same limiting data, negative gap and approach rate $\nu=v_*=1$. At the tested width with fractional exponent $4/5$ one succeeds eventually and the other fails eventually. Both have limiting offset $4/5$. This example has not been separately reviewed, and no theorem depends on it.

## Earlier results retained

[Part I](paper.tex) gives the terminal transition for unequal tolerances. At error $n/3$ and fixed $k$ the order is $n^{\lceil k/3\rceil}$ off multiples of three, $n^{3/2}/\sqrt{\log n}$ for three, and $n^{k(k/3+1)/(k+1)}$ for larger multiples of three. Theorem 2 confirms order $k\log n$ in bits even though width $(cn)^k$ fails as a general lower bound.

[Part II](further.tex) compares second terms in larger dimension. As $n$ and $k\log\log n/\log n$ diverge, tracking to error $t/3$ costs an extra $(1+o(1))k\log_2\log n$ bits over terminal error $n/3$. Requiring the same fixed tolerance $n/3$ at every time costs no extra states. Part II also treats slowly growing dimension, nonnegative balances in odd dimension and signed streams with or without a nonnegativity promise.

## Reproduce the numbers

From the repository root run the following command with Python 3.10 or later.

```sh
python3 reproduce.py
```

This covers Parts I to III. For Part IV run

```sh
python3 balances/verify.py
```

Both commands together take well under five minutes. The default checks use only the standard library, fixed seeds and [local records](expected). Each command exits unsuccessfully on any mismatch. The first one checks all 349,524 binary vector words of lengths one through nine on two streams, with minimum widths

```text
4 4 4 5 5 5 6 6 6
```

The [new program](computations/regimes.py) checks prefix schedules, 69,853 signed terminal state and balance tuples, 4,270 ordered calendars, 497 strict thirds cases and exact arithmetic for the tie. These are finite tests. See [the supplement](SUPPLEMENT.md) for their scope.

For optional formal checks run `python3 reproduce.py --lean` with Lean 4.19.0 and Std. Set `LEAN` to the executable if needed. All seven modules are built afresh and 32 dependency reports are checked. These seven modules concern selected ingredients of Parts I and II. They prove no numbered theorem of the papers, and nothing in Part IV has a formal check.

## Partial Lean proof

Lean proves the short two-stream answer at the start of Part I. For n = 6b steps and error n/3, a machine with 4(3b+1) states
answers correctly for both streams on every input. It follows that width (cn)^k is not a general lower bound, already for k = 2.
Lean does **not** prove Theorem 1 or any other numbered theorem of Parts I to IV. The older files in [lean](lean) prove single
steps of the arguments.

Run `sh check.sh` with Python 3 and Lean 4.19.0 on PATH, or set `LEAN` to the executable. It takes about 10 seconds and checks all
nine files. The option `--lean` above checks the seven older files only. See [STATUS.md](STATUS.md) for the statement comparison.

## Build the paper

For Parts I to III run `pdflatex paper.tex` with geometry, amsmath, amssymb and fontenc. Keep [further.tex](further.tex), [thresholds.tex](thresholds.tex) and [middle.tex](middle.tex) beside the main file. The included PDF uses the same body with a separate offline layout, so pagination can differ. For Part I with the common appendix and references, use

```sh
pdflatex -jobname=core '\def\CoreOnly{1}\input{paper.tex}'
```

The corresponding computation is `python3 reproduce.py --core`, optionally with `--lean`. Part IV is built from [its own source](balances/paper.tex).

## Limits

The estimates concern worst-case simultaneous updates. They exclude the cost of the clock and transition logic. Updating just one named item per round changes the problem. The fixed-dimensional bounds allow constants depending on fixed gains in $(0,1]$. The middle-range results require a fixed common gain in $(0,1)$ and give no constant-factor width guarantee. The signed even-dimensional result fixes the dimension and asks for terminal answers. The programs do not test probabilistic limit arguments.

Part IV assumes deterministic terminal answers and balances that stay nonnegative at every step. Its perturbation result fixes the dimension and needs $d$ to divide $k$. Fixed error fractions between the thresholds and the leading constants remain open there.

## License and citation

[MIT for code and data, CC BY 4.0 for text](LICENSE). [Citation metadata](CITATION.cff).
