# Counting nonnegative balances at geometric error thresholds

**dIHlHIb** · 24 December 2026 · [Paper](paper.pdf) · [LaTeX](paper.tex)

## Prior work and contribution

[Wang, SODA 2025, Section 5](https://arxiv.org/pdf/2406.12149) introduced the relevant parallel binary problem and the rectangle method. [Critical widths for parallel approximate counting, Version 2](https://github.com/dIHlHIb/parallel-approximate-counting) already treats nonnegative balances with error $n/3$. Its Theorems 12 and 14 give the fixed-dimensional orders for odd and even dimension, respectively. We reuse its adaptive choice of a deferred coordinate, minimum sign counts and shifted paths.

This continuation treats longer sequences of handovers. A construction advances successive boundaries to reserve time for recovering discarded precision. A lower bound turns the behavior of a joint machine into a schedule and uses cuts at sorted release times. It also gives explicit dimension-dependent bounds and a two-sided result for sublinear changes in the error.

The proofs, programs and text were produced with heavy use of AI systems. Independent AI reviews re-derived the proofs, including the earlier two-stage results. No human expert or journal has reviewed this work.

## Problem and result

The input has $n$ steps, each a whole vector in $\lbrace -1,0,1\rbrace^k$. All balances start at zero and remain nonnegative. A deterministic machine knows the horizon and has a free clock. Every legal word must receive real estimates of **all** final balances within the specified absolute error. Width counts every retained state, including at output, and takes the maximum over layers. Joint encodings are unrestricted.

For fixed integers $d\ge2$ and $k\ge1$ set

$$P=n\frac{2^{d-1}-1}{2^d-1},\qquad m=\lceil k/d\rceil,\qquad N=n^{k/(k+1)}.$$

Theorem 1 gives order $n^m$ when $d$ does not divide $k$ and order $N^{m+1}$ when $k=dm$. In particular $k=d$ gives exponent $2d/(d+1)$. The orders at $d=2$ are those of Version 2, and for a single balance the linear order already follows from binary counting. For three balances at $3n/7$ the width has order $n^{3/2}$. The explicit inequalities in the paper also control the exponent to absolute error $o(1)$ when $k(\log(2k)+d)=o(\log n)$.

For fixed $k=dm$ and $0\le v=o(n)$, Theorem 3 gives the following orders. Constants may depend on $k,d$.

| Terminal tolerance | Width | Three balances, $d=3$, $v=n^{9/10}$ |
|---|---|---|
| $P-v$ | $(N+v)^{m+1}$ | $n^{9/5}$ |
| $P$ | $N^{m+1}$ | $n^{3/2}$ |
| $P+v$ | $n^k/(N+v)^{k-m}$ | $n^{6/5}$ |

## Reproduce the finite checks

Run the following command in this directory with Python 3.10 or later, using only the standard library.

    python3 verify.py

The command checks the SHA-256 manifest, reruns the enumerations, and compares every field with [expected.json](expected.json). It needs no downloads. The manifest covers all distributed files except itself.

* [machines.py](machines.py) computes minimum one-coordinate widths for $n=1,\ldots,8$. Each row of the scalar table is indexed by the allowed integer diameter from zero to $n$. Vector records give dimension, length, optimal width, reachable terminal state and balance pairs, and legal words with multiplicity. The program also checks 4,096 pairs of transitions for sign inputs, ranks at rational slopes, and the final interval criterion.
* [service.py](service.py) counts labelled assignments using a reflected integer walk. At lengths 7, 14, 21, 28 and 35 there are six rigid assignments each. At length 14 the count is 11,910 with one unit of extra capacity. Cut records give stages, rows, length, tables, overloaded departures and zero-loss tables.
* [calendars.py](calendars.py) checks simultaneous threshold hits, propagates true balances with bit sets for each retained value, and sweeps 54 calendars with 284 jobs. Each role record gives the predicted diameter, attained diameter in the enlarged interval experiment and the number of layer and field-value pairs. The length-280 records give 238, 204, 179 and 232 in survivor, hit, no-hit and third-coordinate order.

## Build the paper

Run the following command with a standard LaTeX installation including geometry, amsmath, amssymb and fontenc.

    pdflatex paper.tex

The included PDF was typeset offline with Tectonic using the same document body and a separate font and layout setup. Pagination and the PDF hash will differ on a local rebuild. Use a separate directory for that build to preserve the checksummed release.

## Limits

The theorem concerns nonnegative prefixes and terminal estimates. It does not cover failure probability, general negative balances, separate players, or elapsed-time tracking. The perturbation result assumes fixed dimension and full stages. Fixed fractions between the thresholds and optimal leading constants remain open here. The finite checks are evidence about specific steps. Sections 3 through 7 give the mathematical proofs.

## License

Code and numerical data use the MIT license. Text, including the paper, uses CC BY 4.0. See [LICENSE](LICENSE) and [CITATION.cff](CITATION.cff).
