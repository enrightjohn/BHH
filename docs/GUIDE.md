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
4. Later tracks, same pattern (definitions in the track's `Defs.lean`, statement in `Main.lean`): `RandMST/Main.lean`
   (`randMST`), `Steiner/Main.lean` (`steiner_existence`), `Rates.lean` (`expectedTourLength_ge_beta_sub`,
   `lowerTail_tourLength`), `Dens/General.lean` and `Dens/GeneralSquare.lean` (`bhh_density_general_unconditional`,
   `bhh_density_general_square`: measures with a singular part; only the a.c. part `acDens` contributes),
   `Dens/Unbounded.lean` (`bhh_moment_ae`, `bhh_moment_L2`, assuming `E|X|^(2+delta) < inf`; helpers `Shell`,
   `Truncate`), `Dens/UnboundedLower.lean` (`bhh_lower_general`), `Dens/Necessity.lean`
   (`not_bounded_of_infinite_second_moment`). Results table: `README.md`.
5. Optional, independent statements: `nnCost_le` (`NearestNeighbor.lean`), `nn_ratio_log`,
   `mstWeight_le_tourLength_le_two_mul`, `mcdiarmid_two_sided`, `efronStein`.

If the definitions in step 1 are right, the theorems in 2-3 are what is claimed; the proofs are checked by Lean.

## 2. Where proofs are, if you want them
Paper proofs are in `docs/proofs/` (M1 concentration, M2 nearest neighbour, M3 geometry, M4 BHH,
D1 dimension d, D2 density). Lean modules follow them: see the module table in `README.md`.
Suggested order: `Main.lean` (assembly, short) -> `AlmostSure.lean` -> `Variance.lean` -> `ACL.lean` -> `CellSubadd.lean`.

## 3. Audit docs (`docs/proofs/`)
| File | Content |
|---|---|
| `INDEX.md` | original proof index and corrections (written before proving; status line updated, size estimates are original) |
| `KERNEL_REPLAY.md` | core-only kernel replay of all `BHHLean` constants; toolchain `leanchecker` run |
| `HYGIENE.md`, `AXIOM_AUDIT.md` | build, `#print axioms` on headline theorems (standard axioms only), grep for `sorry`/`axiom`/`native_decide` |
| `FAITHFULNESS.md`, `FAITHFULNESS_2.md` | do the statements mean what they say (uniform square; Dim, Dens) |
| `DRIFT_AUDIT.md`, `DRIFT_AUDIT_2.md` | frozen statements unchanged between skeleton and proof |
| `REVIEW_D.md`, `REVIEW_F.md`, `REVIEW_F2.md`, `SKELETON_*.md` | reviews of the Dim/Dens skeletons before proving |
| `MATHLIB_PR_NOTES.md` | which pieces could go upstream (McDiarmid, Efron-Stein) |

## 4. Re-checking yourself
```
lake build BHHLean
grep -rn "sorry\|axiom\|native_decide" BHHLean   # expect only comment hits
```
then `#print axioms` on the headline theorems (see README). For an independent kernel check see
`docs/proofs/KERNEL_REPLAY.md` (core-only replay: `lake env lean --run docs/proofs/replay/Replay.lean`; and
`leanexport` + `leanchecker`).

## 5. Scope reminders
- Not proved: the value of `beta` (only `[0.1995, 4]` in 2D), two-sided rates, the sharp borderline moment
  condition (`2+delta` suffices, a finite second moment is necessary), Mathlib upstreaming.
- Several unbounded-support results (`bhh_moment_*`, `bhh_lower_general`, `bhh_density_general_square`) take the 2D
  limit `beta` as a hypothesis; `bhh_density_general_unconditional` and `bhh_existence` discharge it.
- Prior art: earlier Lean repos worked on constants/bounds and assumed the limit; to our knowledge this is the
  first Lean proof that the limit exists (classical on paper).
