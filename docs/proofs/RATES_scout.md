# Rates scout (scouting note, no Lean written)

Notation: `a_n = E L_n` (`expectedTourLength`), `g(n) = a_n/sqrt n`, `beta = lim g(n)` (`bhh_existence`).
Existing inputs: `a_{k+j} <= a_k + C1 j/sqrt k` (`expectedTourLength_add_le`), `a` monotone, `a_k <= C2 sqrt k`,
`a_n >= c0 sqrt n`, cell inequality `a_n <= m a_kappa + C3 m kappa^{1/4}` for `(kappa-1)m^2 < n <= kappa m^2`
(`expectedTourLength_cell_ineq`), `acl_key` (`g n <= g kappa + 2 C2/kappa + 2 C3/kappa^{1/4}` for `n >= 4 kappa^3`),
`Var L_n <= V` (`variance_euclidTourLength_le`), `P(|L_n - a_n| >= t) <= 11 e^{-t/11}` (`Tail.tail_exp`).

## 1. Key observation: the cell inequality is one-sided, so only a one-sided bias rate exists

All existing machinery gives `L <= (sum of cell tours) + const*m` (upper bound on `a_n` by smaller `a_kappa`). Consequence of
`g(n) <= g(kappa) + eps(kappa)` for all `n >= 4 kappa^3`: letting `n -> infinity` (limit exists),

    beta <= g(kappa) + eps(kappa),   i.e.  a_kappa >= beta sqrt(kappa) - sqrt(kappa) eps(kappa).      (LOWER bound on a)

An UPPER bound `a_n <= beta sqrt n + err` does not follow, and cannot: any non-increasing `g` with limit `beta` (e.g.
`g(n) = beta + 1/log log n`) satisfies `g(n) <= g(kappa)` for `n >= kappa`, hence every inequality of the above form
(and the monotone/growth inputs, which are also compatible with slowly decreasing `g`). So rates for `limsup g - beta`
need a genuinely new ingredient: a reverse (superadditive) inequality, i.e. a boundary functional
`L_B` with `L_B(square) >= sum_cells L_B(cell)` and `L_B <= L <= L_B + O(boundary)` (Rhee, Steele, Alexander, Yukich).
Not in the repo; I estimate 1500-3000 Lean lines (new tour-with-contracted-boundary definition, measurability,
Efron-Stein-compatible, coupling). Do not start.

## 2. Candidate statements

**(A) bias, one-sided, exponent 1/4, existing lemmas only.** `a_n >= beta sqrt n - C n^{1/4}` for `n >= 2`.
Proof: `acl_key` + `hlim` (take `n -> infty`): `beta <= g(k) + 2 C2/k + 2 C3 k^{-1/4}`; multiply by `sqrt k`:
`a_k >= beta sqrt k - 2 C2/sqrt k - 2 C3 k^{1/4}`. For `k < 2` trivial adjust of `C`. Cost: ~40 Lean lines, no new math.

**(B) bias, one-sided, exponent 0 (sharp for this method).** `a_n >= beta sqrt n - C` for all `n`.
The `kappa^{1/4}` in the cell inequality is an artefact of the Chebyshev truncation in M4 2.5 (threshold `q = kappa^{3/4}`).
Direct argument: `N ~ Bin(n, m^-2)`, `mu = EN <= kappa`, `Var N <= mu <= kappa`. By monotonicity and
`a(kappa+j) <= a(kappa) + C1 j/sqrt(kappa)`, pointwise `a(N) <= a(kappa) + (C1/sqrt kappa)(N-kappa)_+`, and
`(N-kappa)_+ <= (N-mu)_+ <= ((N-mu)^2/sqrt(kappa) + sqrt(kappa))/2`. Taking expectations with `E(N-mu)^2 <= kappa`
(this is `hw3` in `Binomial.lean`): `E a(N) <= a(kappa) + C1`. Hence the sharper cell inequality
`a_n <= m a_kappa + (C1 + C') m` (no `C2`, no `kappa^{1/4}`). Dividing by `sqrt n >= m sqrt(kappa-1)`:
`g(n) <= sqrt(kappa/(kappa-1)) g(kappa) + C/sqrt(kappa-1)`; with `sqrt(kappa/(kappa-1)) - 1 <= 1/kappa` this is
`g(n) <= g(kappa) + 2 C2/kappa + 2C/sqrt kappa` for `n >= 4 kappa^3`; let `n -> infty`:
`a_k >= beta sqrt k - C'`. Exponent: the cell boundary cost is `c m` and `m ~ sqrt(n/kappa)`, relative error
`c/sqrt kappa`, times `sqrt kappa` = `O(1)`. The Poisson-fluctuation cost is also `O(1)`; nothing in the toolkit beats `O(1)`.
Plausible truth: `a_n - beta sqrt n` is `O(1)`-ish and positive (boundary effect), so (B) is consistent.

**(C) lower-tail form (the useful packaged statement).** For all `n >= 2`, `t >= 0`:
`P(L_n <= beta sqrt n - C - t) <= 11 e^{-t/11}`. Proof: (B) plus `tail_exp` (`a_n = E L_n` by definition). Immediate.
In `L^2`: `E[(beta sqrt n - C - L_n)_+^2] <= V` (from `Var <= V` and (B)). Cost ~50 lines.

**(D) a.s. lower rate.** For iid uniform `X_i`: a.s. eventually `L_n >= beta sqrt n - C - 22 log n`, i.e.
`liminf (L_n - beta sqrt n)/log n >= -22`. Proof: (C) with `t = 22 log n` gives `P <= 11 n^{-2}`; Borel-Cantelli
(infra exists in `Tail/CompleteConv`, `AlmostSure.map_firstN_eq`). Cost ~100 lines.

**(E) fluctuation scale (already proved, restate).** `Var L_n <= V`; so `L_n/sqrt n - a_n/sqrt n = O_{L^2}(n^{-1/2})`,
and (with `tail_exp`) `|L_n - a_n| <= 22 log n` a.s. eventually. This is a pure repackaging; the two-sided statement
`|L_n - a_n|` is fine, only `a_n` vs `beta sqrt n` is one-sided.

**(F) literature (from memory, UNCHECKED).** Rhee/Talagrand: `Var L_n = O(1)` (we have it). Alexander (1994) and
Yukich's book (Probability Theory of Classical Euclidean Optimization Problems, ch. 5): two-sided `|E L_n - beta sqrt n|`
rates for boundary-functional TSP in `d>=2`; I recall `O(n^{(d-2)/(2(d-1))})`-type exponents and `O(1)`/`O(log n)`
flavour in `d=2` for smooth/torus variants, and `Theta(1)`-order boundary terms. Treat all exponents as unverified; check
before citing. These rely on the superadditive boundary functional, i.e. exactly the missing ingredient in section 1.

## 3. Which is provable with existing lemmas

| Statement | New math | Lean estimate | Value |
|---|---|---|---|
| A (`n^{1/4}`) | none | ~40 lines | weak, superseded by B |
| B (`O(1)`) | pointwise lemma + variance (already `hw3`) | ~250 lines (new `p4a_pointwise`, new `integral_binomial_le'`, new cell ineq, `acl_alg` variant with constant `D`, bias corollary) | **good, sharp for method** |
| C (lower tail) | none beyond B | +50 | clean headline |
| D (a.s. `log n`) | Borel-Cantelli | +100 | optional |
| two-sided bias | boundary functional | 1500-3000 | out of scope |

## 4. Recommendation

Do B, then C (skip A as a standalone; it falls out as a by-product if B is delayed: do A first as a 40-line safety net
only if B stalls). Do D only if a headline a.s. statement is wanted. Do NOT attempt two-sided bias. Document in the README
that rates are one-sided (`E L_n >= beta sqrt n - C`) and why (section 1). Dimension `d`: same argument gives
`a_n >= beta n^{(d-1)/d} - C n^{(d-2)/d}` (cell cost `m^{d-1}`... unchecked); low priority.

Sketch checks done by hand only; no numerics run (exact TSP too costly; known empirics `E L_n ~ 0.7124 sqrt n + O(1)` with
positive boundary term are consistent with B).

## 5. Proposed first three statements (Lean-ready)

1. `expectedTourLength_cell_ineq'`: `exists C > 0, forall kappa >= 2, n m >= 1, (kappa-1) m^2 < n -> n <= kappa m^2 ->
   expectedTourLength n <= m * expectedTourLength kappa + C * m`.
2. `expectedTourLength_ge_beta_sub`: for `beta` from `exists_tendsto_expectedTourLength_div_sqrt`,
   `exists C, forall n >= 1, beta * sqrt n - C <= expectedTourLength n`.
3. `lowerTail_tourLength`: `exists C K, forall n >= 2, forall t >= 0,
   (unitSquarePi n).real {x | euclidTourLength x <= beta * sqrt n - C - t} <= K * exp (-t / K)`.
