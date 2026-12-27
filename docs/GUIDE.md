# Reading guide

Goal: decide in about an hour whether to trust the results, without reading the ~hundreds of proof files.

## 1. What to read (statements only)
1. `BHHLean/Defs.lean`: the definitions everything rests on.
   - `euclidDist` (explicit Euclidean distance on `Pt = R x R`; Mathlib's `dist` there is the sup metric).
   - `euclidTourLength x = inf over permutations of the cycle length` (`tourLengthWith`); `n = 0,1` give 0.
   - `unitSquareMeasure`, `unitSquareInf` (`Measure.infinitePi`), and
   - `IsBHHConstant beta`: for every probability space and iid uniform `X`, `L_n/sqrt n -> beta` a.s.
2. `BHHLean/Main.lean`: `bhh_existence`, `exists_iid_uniform_sequence` (hypotheses are satisfiable,
   so the statement is not vacuous).
3. Same pattern for the extensions: `Dim/Defs.lean` then `Dim/Main.lean` (`bhh_existence_dim`);
   `Dens/Defs.lean` (`IsDens`, `dens`, `sqrtInt`) then `Dens/Future.lean` (`bhh_density`),
   `Dens/Final.lean` (`bhh_density_unconditional`), `Dens/UpperDensity.lean` (`bhh_density_upper`),
   and `exists_iid_dens_sequence` for non-vacuity.
4. Optional, independent statements: `nnCost_le` (`NearestNeighbor.lean`), `nn_ratio_log`,
   `mstWeight_le_tourLength_le_two_mul`, `mcdiarmid_two_sided`, `efronStein`.

If the definitions in step 1 are right, the theorems in 2-3 are what is claimed; the proofs are checked by Lean.

## 2. Where proofs are, if you want them
Paper proofs are in `docs/proofs/` (M1 concentration, M2 nearest neighbour, M3 geometry, M4 BHH,
D1 dimension d, D2 density). Lean modules follow them: see the module table in `README.md`.
Suggested order: `Main.lean` (assembly, short) -> `AlmostSure.lean` -> `Variance.lean` -> `ACL.lean` -> `CellSubadd.lean`.

## 3. Audit docs (`docs/proofs/`)
| File | Content |
|---|---|
| `INDEX.md` | original proof index and corrections (written before proving; status line is stale) |
| `HYGIENE.md`, `AXIOM_AUDIT.md` | build, `#print axioms` on headline theorems (standard axioms only), grep for `sorry`/`axiom`/`native_decide`; no kernel replay |
| `FAITHFULNESS.md`, `FAITHFULNESS_2.md` | do the statements mean what they say (uniform square; Dim, Dens) |
| `DRIFT_AUDIT.md`, `DRIFT_AUDIT_2.md` | frozen statements unchanged between skeleton and proof |
| `REVIEW_D.md`, `REVIEW_F.md`, `REVIEW_F2.md`, `SKELETON_*.md` | reviews of the Dim/Dens skeletons before proving |
| `MATHLIB_PR_NOTES.md` | which pieces could go upstream (McDiarmid, Efron-Stein) |

## 4. Re-checking yourself
```
lake build BHHLean
grep -rn "sorry\|axiom\|native_decide" BHHLean   # expect only comment hits
```
then `#print axioms` on the three headline theorems (see README). To go further, run `lean4checker`
on `BHHLean.Main` (not done so far).

## 5. Scope reminders
No value of `beta` beyond `[0.1995, 4]` in 2D; densities on the unit square only; no rates.
