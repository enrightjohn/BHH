# SKELETON D3(a): BHH with a singular part, compact support (T_A, T_A', L2)

Status 2026-12-27: skeleton builds (`lake build BHHLean` passes, 0 errors). Statements follow `D3_singular_unbounded.md` section 6 with the `D3_REVIEW.md` corrections F1-F5. Part (b) (unbounded support, T_B, shell lemma) is NOT in this skeleton.

## Modules (all under `BHHLean/Dens/`, imported from `BHHLean.lean`)
| Module | Content | Sorries |
|---|---|---|
| `CellIdx` | `cellIdx` (clamped floor, `[NeZero m]`), `cellSetC` (partition of S, last cells closed), `inCell` (closed square of the cell, sup-norm form); measurability, partition, `inCell_cellIdx`, `inCell_cellMap`, `euclidDist_le_of_inCell` | none (proved) |
| `Split` | `acDens`, `exists_null_split` (with F5 conjunct `mu.restrict N = singularPart`) | none (proved) |
| `NullCover` | C1 `exists_cells_cover` | 1 |
| `CellsTour` | C2: `euclidTourLengthOn_le_of_inCell`, `euclidTourLength_le_of_mem_cells` | none (proved) |
| `NullCoupling` | C4: two deterministic bounds, binomial-count Jensen bound, `abs_lawTour_sub_le_of_null_coupling` (constant 16, F2) | 4 |
| `NullReplace` | explicit coupling `nullKappa`, density `repDens`; marginal/diff/cell/rest lemmas proved; `exists_nullReplace` assembled (proved from the lemmas below) | 5 |
| `General` | `sqrtInt_le_sqrtInt`, `tendsto_lawTour_general` (T_A, expectation; PROVED from the pieces), `integrableOn_sqrt_acDens`, `bhh_density_general` (a.s. + L2), `bhh_density_general_unconditional` (final theorem, same quantification as `bhh_density_unconditional`) all proved | 1 (consistency) |
| `GeneralSquare` | T_A' on `Q_R`: `affToUnit`, tour scaling, carried-by-S, `tendsto_lawTour_general_square` (proved from S1-S3) | 4 |

## Sorry list (ordered; each is small and independent unless noted)
1. `NullCover.exists_cells_cover` (C1): outer regularity, dyadic nesting of clamped floors, continuity from below. Medium.
2. `NullCoupling.euclidTourLength_le_add_null`, `euclidTourLength_le_add_null'` (C4a/b): deterministic G1 + two G3 merges + `euclidTourLength_le_of_mem_cells` + strip. Index sets by `Finset.filter`; empty-group cases. Medium-high (the fiddly one).
3. `NullCoupling.integral_sqrt_card_le` (C4c): Jensen/AM-GM for `Bin(n, q)`, `q <= eps`. Low-medium.
4. `NullCoupling.abs_lawTour_sub_le_of_null_coupling` (C4): assembly, clone of `TVCoupling.lean` using 2 and 3 (needs 2 first). Medium-high.
5. `NullReplace.acDens_setIntegral` (M1): `int_S f = 1 - mu N`, integrable. Low-medium.
6. `NullReplace.isWeight_repWeight` (M2): fibers of `cellIdx` partition `Pt`. Low.
7. `NullReplace.isDens_repDens` (M3): needs 5, 6 (case split `s = 0` / `s > 0`). Medium.
8. `NullReplace.nullKappa_map_snd` (M4): second marginal `= dens g`; uses `stepMeasure_eq_dens` (case `s > 0`), `Measure.map` over three pieces. Highest risk (about 400 lines).
9. `NullReplace.sqrtInt_repDens_le` (C3): `sqrt(a+b) <= sqrt a + sqrt b`, cell sum, Cauchy-Schwarz. Medium.
10. `General.sqrtInt_acDens_dens`: sanity/consistency (`acDens (dens f) = f` a.e.). Low-medium (not needed for the main theorem).
11. `GeneralSquare.lawTour_map_affToUnit` (S2): `pi_map_pi`, `integral_map`, `euclidTourLength_affToUnit` (proved). Low.
12. `GeneralSquare.sqrtInt_acDens_map_affToUnit` (S3): `rnDeriv` of an affine pushforward, change of variables. Medium (Mathlib search needed).
13. `GeneralSquare.integrableOn_sqrt_acDens_square`: `int_Q f <= 1`, C-S on finite measure. Low.
14. `GeneralSquare.bhh_density_general_square`: `Y_i = T X_i`, `iIndepFun.comp`, law of `Y_i`, pointwise `L(X) = 2R L(Y)`, a.s. and L2. Medium.

Proved glue worth noting: `exists_null_split`, all of CellsTour (C2), `exists_nullReplace`, `tendsto_lawTour_general` (the epsilon argument), `bhh_density_general(_unconditional)`.

## Deviations from D3_REVIEW's list (all deliberate)
* `inCell` is the sup-norm closed-square form `|y - centre|_inf <= 1/(2m)`, not the Euclidean `<= sqrt2/(2m)` of the review. Reason: with the Euclidean disc, C2's constant 4 (strip bound on a square of side `1/m`) would be false (needs `4 sqrt 2`); the sup form implies the Euclidean bound (`euclidDist_le_of_inCell`, proved), holds for `cellMap` images and `cellSetC` points, so everything downstream is unchanged.
* `cellIdx` needs `[NeZero m]` (`Fin 0` is empty); existentials read `∃ m (_ : NeZero m), ...`.
* C4 keeps `#Wc` in the additive constant and the review's `16 sqrt(n eps)` (the paper argument gives 8; 16 is a safe weakening).
* `exists_nullReplace` returns the null set `N`, `volume N = 0`, `IsProbabilityMeasure kappa`, both marginals, the three coupling hypotheses of C4, `acDens <= g` pointwise, and the C3 bound; no case split on `s` in any statement (for `mu N = 0` the weights are junk `x/0 = 0` and `g = f`).
* Weights use `mu` (restricted to `N`) instead of `singularPart` (equal by F5), so `s = (mu N).toReal`.

## Adversarial check of statements (edge cases)
* `s = 0`: `repWeight` is `0` (division by `0`), `g = f`, `kappa` effectively diagonal; limit `beta int sqrt f`, existing theorem recovered. OK.
* `s = 1`: `f = 0` a.e., `g = h`, `IsDens g`; limit `0` (`sqrtInt` of an a.e.-zero function). OK. `acDens` may be nonzero on a null set: harmless (integral, and `g >= f` pointwise is by construction).
* Atoms, including on `x = 1`, `y = 1`, `(1,1)`: covered by `cellSetC` (closed last cells); replacement point is `cellMap` into the closed last cell, which `inCell_cellMap` accepts. With the old half-open `cellSet` C1 was false (F1). Atoms in `N \ W` go to a uniform point of `S`.
* `m` small / `n` small: `n = 0, 1` give `lawTour = 0`; C4 bound is trivially true; `tendsto_lawTour_general` uses `n >= 1` eventually. `Nat.floor` of negative reals is `0` (clamped), irrelevant on `S`.
* Bochner junk: `sqrtInt (acDens mu)` is a genuine integral (`integrableOn_sqrt_acDens`, proved, via `g >= f`); same for `Q_R` (sorry 13).
* Vacuity: statements are satisfiable (uniform law; `delta_0`; mixtures); `kappa` is explicit. `sqrtInt_acDens_dens` (sorry 10) ties the new functional to the old one.
* C4's hypotheses `hdiff`, `hcell`, `hrest` are stated a.e./measure-wise on `kappa`; they are exactly what `nullKappa_*` proves (all three proved).
* T_A' limit is `beta * int_{Q_R} sqrt f` (scale-free; checked by hand: `L(X) = 2R L(TX)`, `int_S sqrt f_T = (2R)^-1 int_Q sqrt f`).

## Doubts
* `nullKappa_map_snd` is the largest single obligation; if it stalls, the alternative (review F3a) is to decompose it as `dens f + s * stepMeasure` in two lemmas (a.c. part, singular part) before assembling.
* `abs_lawTour_sub_le_of_null_coupling` is stated with the full n-dependence `16 sqrt(n eps)`; the integrability/measurability bookkeeping of the pi measure is copied from `TVCoupling.lean` (187 lines), expect 400+ lines.
* The `NeZero m` existential pattern worked with instance resolution here (`exists_nullReplace` compiles); watch for it when a prover destructures.

## Difficulty
Proved so far in the skeleton: about 700 lines. Remaining: items 1-4 and 8-9 are the real work (about 1500-2000 lines), items 5-7, 10-14 about 600. Stage A overall consistent with the paper estimate (about 2900 lines).
