# SKELETON_R: Rates (one-sided bias and lower tail)

File: `BHHLean/Rates.lean` (imports `BHHLean.Main`, `BHHLean.Tail.Tail`; added to `BHHLean.lean`).
Result: **fully proved, zero `sorry`** (the two "sorry" hits are in a comment). `lake build BHHLean.Rates` passes;
`#print axioms` on the three headline theorems: propext, Classical.choice, Quot.sound only. Everything in the scout's
plan (B), (C) turned out to be short enough to prove outright, so no prove stage is needed.

| Declaration | Role | Status |
|---|---|---|
| `p4a_pointwise'` | `a k <= a kappa + C1/2 + C1 (k-mu)^2/(2 kappa)`, `mu <= kappa` | proved |
| `p4a_abstract'` | weighted sum `<= a kappa + C1` | proved |
| `integral_binomial_le_of_growth'` | `E a(N) <= a kappa + C1` (copy of original proof, new last step) | proved |
| `expectedTourLength_cell_ineq'` (frozen 1) | `a n <= m a kappa + C m` | proved |
| `acl_alg'` | `(g t + D)/s <= g + 2C/x + 2D/t` | proved |
| `acl_key'` | ACL with sharper cell ineq, `g n <= g kappa + 2C2/kappa + 2C3/sqrt kappa`, `n >= 4 kappa^3` | proved |
| `beta_le_ratio_add` | limit step | proved |
| `expectedTourLength_ge_beta_sub` (frozen 2) | `beta sqrt n - C <= a n` for all `n` | proved |
| `lowerTail_tourLength` (frozen 3) | `P(L_n <= beta sqrt n - C - t) <= K exp(-t/K)`, `n >= 2` | proved |

## Statement changes vs scout section 5 (all strengthenings or fixes of form)
* (2), (3) take `beta` as any limit of `E L_n/sqrt n` (`hbeta : Tendsto ...`), not a fixed existential; instantiate with
  `exists_tendsto_expectedTourLength_div_sqrt`. Hypothesis is satisfiable (T1), and `beta` is unique.
* (2) holds for all `n : N` (incl. 0, 1: `a 0 = a 1 = 0`, `beta <= C2` from the limit, `C >= 0`), `0 <= C` is returned.
* (3) additionally returns `0 < K` (scout omitted; without it the bound is vacuous/false-shaped for `K <= 0`) and `0 <= C`.
* (1) kept exactly (`kappa >= 2`, `n,m >= 1`, `(kappa-1) m^2 < n <= kappa m^2`); the strict/non-strict ranges match
  `acl_cover` and the original; `kappa - 1` in N is fine since `kappa >= 2`.

## Adversarial checks
* Edge cases: `kappa = 2` fine (`x >= 2` in `acl_alg'`, `s = sqrt(kappa-1) >= 1`); `n` small covered by the `n<2`
  case split; ties in the index range irrelevant (`k <= kappa` by monotonicity, `k = kappa + j` otherwise); no junk
  values (only `Real.sqrt` of nonneg args, divisions by positive quantities).
* Scout gap: none. Plan B's constants check out; the `ge` bound uses `2C2/sqrt kappa <= 2C2` and `C = 3C2 + 2C'`.
* Remaining scout caveat is mathematical, not a gap: the bias bound is one-sided only (scout section 1); no upper
  bound `a n <= beta sqrt n + err` is claimed or derivable from these tools.

## Difficulty / next
Nothing to prove. Optional extras from the scout (not started): (D) a.s. `L_n >= beta sqrt n - C - 22 log n` eventually
(Borel-Cantelli over `lowerTail_tourLength` with `t = 22 log n`), and the `L^2` form. Dimension-`d` analogue not attempted.
