# REVIEW_X: statements of Track X (BHHLean/DimDens, 51 sorry)

Scope: SKELETON_X, X1, all 17 modules. Numerics: /tmp/xrev/{n,sa}.py (`python3 -I`), Lean check /tmp/xrev/t.lean.
Sorry count 51 matches the table (7+6+9+3+5+5+6+4+6).

## Verdict: 50 of 51 statements TRUE as stated; ONE is FALSE (fix below); DAG closes; no vacuity.

## Required fix
`PathClosing.inv_g_le` is FALSE: no `1 <= k`. For `k = 0` (allowed by `k <= (g+1)^d`), `0^(-(1/d)) = 0` in Lean, so the claim is `1/g <= 0`. Machine-checked counterexample `d=1,k=0,g=1` (/tmp/xrev/t.lean). Fix: add `(hk1 : 2 <= k)` (or `1 <= k`); the only caller `merge_step` has `k >= 2`. Proof then: `k^(1/d) <= g+1 <= 2g`.

## Per module (edge cases n=0,1,2, ties, m=1, casts, junk, a.e., quantifiers)
- Packing: all TRUE. `pBox_disjoint` needs no `x != y` (r=s=0 gives empty boxes); `volume_pBox` r=0 ok; duplicates give `r_i=0`. Numerics: max `sum r^d/(2^d d^(d/2))` = 0.50, `sum r^2/(4d n^((d-2)/d))` = 0.50 (d=2,3,4).
- VarianceGen, Coupling, TVPath, TVCoupling, Defs, Final, Future, UpperDensity: no sorry; glue types match (`Dens.LimsupLE/LiminfGE`, `alpha d` is defeq to `((d:R)-1)/d`).
- AlmostSureGen: TRUE. Chebyshev exponent `(k^2)^((d-2)/d)/k^(4 alpha) = k^-2`. Sandwiches: if `c<0` the hypothesis is false (ratio >= 0), harmless. `n=0,1` junk only affects finitely many terms.
- StratifyW / StratifyWId: TRUE with `1 <= d`, `0 < m` (d=1: `powInt_stepFunD` both sides 1, alpha=0, `0^0=1`). `cellLawD_const` true (d=0 too). Boundary `x_i=1` null needs `d >= 1`: present. `w_j=0` and `m=1` fine; `cellProbWD` clamp is identity under `IsWeightD`.
- StepUpper: TRUE. `E N^a <= (np)^a` at a=0,1, n=0 ok. `beta >= 0` is derivable (used), so `(beta+eps) >= 0`. `S_m <= 1` is `sum w^alpha <= (m^d)^(1/d) = m`.
- GridApprox: TRUE (`d>=1` for TV -> 0; `d>=2` for `abs_powInt_sub_le`; Holder chain `int|f-g|^alpha <= (2TV)^alpha`).
- PathClosing: others TRUE. `exists_pigeon_g` (g=1 for k=2, d=1 gives k-1). `sum_rpow_neg_le` ok for r=0,1 (empty sum), MVT per term; checked r<5000, d<=7. `merge_step`: re-derived (2k slots > 2 g^d, run owns <= 2, reversal keeps `pc`, singleton has both slots at one point, s=0 gives `|pq|=0`). `exists_closing`: `cc <= pc + sqrt d s` for >=2 points, 0 for 1 point; `2 sqrt d s r^alpha/alpha = sqrt d s (2d/(d-1)) r^alpha`.
- SeparatedSuper: TRUE. `rpow_mul_le_linear_add`: exact max of `aK^alpha - gamma K` is the RHS; `sa_constant_eq` verified symbolically and numerically (d=2..6, 2000 draws each, rel err < 1e-9); power mean ok for `M=0`. D-SA: empty `iota` needs `0<=s` (present); one present class gives equality; 2 singleton classes ok. Brute force exact tours d=2,3, n<=8: max(lhs-rhs) = -0.19.
- StepLower: `sep_coreD` TRUE (gap `>= (1+eta-(1-eta))/m`; vacuous if `eta>1/2`). `sum_tour_cells_le`: re-derived `3 sqrt d m^(d-1) + 2 sqrt d^d/(d-1) (m/eta)^(d-1) <= ringConstD m^(d-1)/eta^(d-1)` since `eta<1`; strip per cell `c_S R_j^alpha/m`, `sum R_j^alpha <= m R^alpha`. `integral_rpow_binomial_ge`: exact sums, a in {.01..99}, n<=1000: min slack of `E N^a - (np)^a + 1` = 0.055; `1+a(u-1)-u^a <= (u-1)^2` excess 0. `lawTourD_stepMeasureD_ge`: `1-(1-2eta)^d <= 2 d eta` (Bernoulli). `expectedTourLength_ge_affine_pow` holds for ALL `eps>0` (if `beta-eps<0` then LHS <= 0 <= a), so no `eps <= beta` hypothesis is needed. `liminf_stepD_ge`: eps >= c case uses `u >= 0`.

## Doubts (non-blocking)
1. `liminf_stepD_ge` proof must split `beta S_m - eps <= 0` (trivial from `lawTourD >= 0`) from the `beta-eps' > 0` case.
2. `lawTourD_stepMeasureD_ge` bundles a pointwise lemma (`sum_tour_cells_le`), S1, and the law of `R`; write `R ~ Bin(n,q)` as a separate lemma (a function of `Z` only).
3. Doc X1 2.4 states PS only for `r >= 1` runs implicitly; Lean has `runs != []` (matches).

## Required fixes
`inv_g_le`: add `2 <= k` (or `1 <= k`).
