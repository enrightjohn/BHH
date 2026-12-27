# SKELETON_C: Clark-Evans `N_n/sqrt n -> 1/2` (namespace `BHHLean`, files `BHHLean/ClarkEvans/*.lean`)

Main: `clarkEvans : IsClarkEvansConstant (1/2) ∧ IsClarkEvansConstantL2 (1/2)` (`ClarkEvans/Main.lean`), same
quantification as `IsBHHConstant`/`IsBHHConstantL2` (all `Ω : Type`, iid uniform `X`). Plan: `C1_clark_evans.md`.
Everything compiles in order; one line `import BHHLean.ClarkEvans.Main` appended to `BHHLean.lean`. 25 sorries.

| Module | Content (C1 section) | State |
|---|---|---|
| Defs | `nnSum`, `nn2To` (=max_i d(z;y_{-i})), bridges to `nnDist`/`nnDistTo`, `d ≤ d_2`, measurability, `N ≤ n√2` | proved |
| Cone | L1: `coneSet`, `cone_card_le` (≤ 8, proved from the 2 lemmas below) | `cone_same_class`, `cone_pair` sorry |
| Delete | L2: `nnSum_sub_le` (`6 d_j + D_j`), `≤ 7 D_j`, incremental form on sequences (proved glue) | L2 core sorry |
| SecondMoment | L3: `E d_2² ≤ 48/k`; peel lemma proved | split, 2 marginals, L3, integrability sorry |
| Var | T-V: `Var N_n ≤ 3600` (n ≥ 3), `memLp_nnSum` proved | Efron-Stein step sorry |
| ExpectTail | exact tail `P(d>r)=∫(1-A)^k`, layer cake, `integral_nnSum_eq` (proved), rescaling, `G_n ≤ e^{-s²/16}` | 5 sorry |
| Expect | disc area, `G_n(s) -> e^{-πs²}`, DCT, Gaussian `=1/2` (proved), T-E glue (proved) | 3 sorry |
| Sandwich | quasi-monotone sandwich (telescoping proved; main limit sorry) | 1 sorry |
| AS | Chebyshev along k² (abstract f_n), law of `(X_l;X_{<l})`, block sums, a.s. and L² glue | 6 sorry |
| Main | defs, `clarkEvans_ae/L2`, `clarkEvans` (proved from above), uniqueness of the constant (proved, non-vacuity) | proved from above |

## Deliberate choices
* Cone bound is the crude `|Q| ≤ 8` (trig-free), so deletion constant is `7 D_j`, not the sharp `5 D_j`. Fine for T-V and T-AS (only the constant changes); C1 numerics cover `K=6`, which implies `K=8`.
* L2 is stated with the SECOND-neighbour distance `D_j = d_2(x_j; x_{-j})`; the scout's `|Δ| ≤ 7 d_j` is false (C1 top). Not stated anywhere.
* `nnSum` uses `iInf` over `{j // j ≠ i}`; `n ≤ 1` gives junk 0, harmless (limits only). `nn2To` needs `k ≥ 2` wherever used (`d ≤ d_2` and L2 carry the hypothesis).
* `Var` uses `V = 3600` explicitly; `variance` is junk for non-`L²` functions, so `memLp_nnSum` (proved) and `MemLp` hypotheses are explicit in `AS`.
* Layout differs from C1 §4 only by splitting `Expect` into `ExpectTail` (exact formula, domination) and `Expect` (limits).

## Difficulty (honest)
Hard: `Delete` (finite `iInf` case analysis A/B, 350-450 lines), `ExpectTail` (Fubini + layer cake + rescaling bookkeeping, ~300).
Medium: `Expect` (two DCTs, disc area via Complex/EuclideanSpace volume bridge), `AS` (Borel-Cantelli over blocks).
Easy: `Cone` algebra, `Sandwich`, `Var`, `SecondMoment`. Total remaining estimate 1.8-2.3k lines.

## Doubts
* Cone class split: `coneClass` uses `0 ≤ a`, `0 ≤ b`, `|b| ≤ |a|` (ties go to the same class); strictness of `cone_same_class` checked by hand and by C1's 2.5M-pair test, not in Lean.
* `tailG_le` relies on `jointB_tail` for `t ≤ 2` only; the case `s²/n > 2` is the null event `d > √2` (needs `d ≤ √2` a.e.).
* Extensions (k-th NN, dimension d, densities) not in this skeleton.
