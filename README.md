# A sharp quantum Wielandt bound with a rank-one operator

[Read the six-page preprint](preprint/main.pdf) · [Lean proof of the grid argument](lean/Simplex.lean) · [Exact Python checks](preprint/experiments/check.py)

How many iterations can a primitive quantum channel take before its Choi matrix has full rank? We study channels whose Kraus span contains at least one rank-one matrix. This means a linear combination of the Kraus operators can have rank one. The other operators may have any rank.

**Theorem in the draft.** On an $n$-dimensional complex system, the worst first time of full Choi rank in this class is exactly $n^2-n+1$ for every $n\ge 2$. A two-Kraus channel attains the maximum. In dimension four the answer is 13, and the sharp example has Choi rank 15 at step 12 and 16 at step 13.

[Yu's lower bound](https://doi.org/10.5281/zenodo.24562446) already gives this number as a lower bound for the unrestricted problem in dimensions at least three. [Shitov's general upper bound](https://doi.org/10.1007/s00023-026-01728-6) gives $n^2+2n-3$. The proposed contribution is a matching upper bound under the rank-one span hypothesis and a cyclic construction with an explicit trace-preserving normalization. The unrestricted worst case remains undetermined here. Any example with a larger index must avoid rank one throughout its generator span.

## Proof idea

Write a rank-one element as $uv$ with column $u$ and row $v$. A return in $s$ steps means some product $X$ of length $s-1$ satisfies $vXu\ne0$. This permits another visit to the line through $u$. The spaces of reachable vectors then grow strictly at intervals of $s$ steps until full. If $s<n$, this gives the bound directly.

For the longest possible first return, $s=n$, the cumulative reachable spaces form a complete flag. One can choose a companion matrix in the generator span. Slow growth constrains its coefficients to a small set of cases. The pure cycle requires an additional argument for generator spaces of arbitrary dimension. The sharp example cycles $n+1$ vectors summing to zero, reducing the last two word lengths to a grid of reachable index pairs.

## Verification

This is an AI-generated research draft without peer review. The general upper bound, the reduction from matrices to a grid, and the channel normalization are mathematical arguments in the PDF. The Lean formalization covers the grid argument in Lemma 4 for **all** $n\ge2$.

- At length $L=n(n-1)+1$, `upper_grid` proves that a zero-row-sum, zero-column-sum array vanishing on every reachable pair must vanish everywhere.
- At length $L-1$, `lower_grid`, `cyclic_balanced`, `corner_balanced`, and `lower_independent` certify two independent such arrays.

The project uses Lean 4.24.0 and a pinned Mathlib revision. From the project root run

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

The audit reports only `propext`, `Classical.choice`, and `Quot.sound`. The Python script independently computes exact word-space ranks by integer elimination, checks the reachable pairs at both critical steps and verifies the normalization identities at $c=2$. The checks passed for $2\le n\le10$. From the project root run

```sh
python3 preprint/experiments/check.py --max-n 10
```

Python 3.10 or later suffices with the standard library.
