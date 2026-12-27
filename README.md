# BHHLean

Lean 4 + Mathlib (`leanprover/lean4:v4.38.0-rc2`) formalization of the Beardwood-Halton-Hammersley (BHH)
theorem for the random Euclidean TSP, with the concentration and tour-geometry results it needs.
Full build: 0 `sorry`, no custom axioms (standard axioms only). Start with [docs/GUIDE.md](docs/GUIDE.md).

## Prior art
Earlier Lean repos worked on constants and bounds for the TSP and assumed that the limit exists. To our
knowledge this is the first Lean proof that the limit exists; existence on paper is classical
(Beardwood-Halton-Hammersley, Steele), so the contribution is the formal proof. The value of `beta` is not determined.

## Results
`L_n` = shortest tour of `n` iid points, `S = [0,1]^2`, `X_i` iid. File paths are under `BHHLean/`.
| Theorem | File | Meaning |
|---|---|---|
| `bhh_existence` | `Main` | uniform on `S`: `L_n/sqrt n -> beta` a.s. and in `L^2`, `beta` in `[1/(2 sqrt(2 pi)), 4]` |
| `Dim.bhh_existence_dim` | `Dim/Main` | same on `[0,1]^d`, `d >= 2`, normalised by `n^((d-1)/d)` |
| `Dens.bhh_density_unconditional` | `Dens/Final` | density `f` on `S`: limit `beta * int_S sqrt f` (`bhh_density` takes `beta` as hypothesis) |
| `Dens.bhh_density_general_unconditional` | `Dens/General` | any law on `S` with a singular part: `beta * int sqrt(acDens mu)` (a.c. part only) |
| `Dens.bhh_density_general_square` | `Dens/GeneralSquare` | same for law supported in `[-R,R]^2`, given the 2D limit `beta` |
| `Dens.bhh_moment_ae`, `Dens.bhh_moment_L2` | `Dens/Unbounded` | unbounded support, `E\|X\|^(2+delta) < inf`: a.s. and `L^2` limit, given `beta` |
| `Dens.bhh_lower_general` | `Dens/UnboundedLower` | liminf lower bound `beta * sqrtLint mu` for any law, given `beta` |
| `Dens.not_bounded_of_infinite_second_moment` | `Dens/Necessity` | `E\|X\|^2 = inf` implies `limsup L_n/sqrt n = inf` a.s. (finite 2nd moment is necessary) |
| `expectedTourLength_ge_beta_sub`, `lowerTail_tourLength` | `Rates` | one-sided rate `E L_n >= beta sqrt n - C`; exponential lower tail |
| `Beta.bhh_bounds`, `Beta.mst_bounds`, `Beta.steiner_bounds` | `Beta/Main` | independent bounds: `5/8 <= beta_T <= 2`, `1/2 <= beta_M <= 1`, `5/16 <= beta_S <= 1` (do not use the ported strip lemma; checker `docs/proofs/strip_independence_check.lean`) |
| `BetaHat.bhh_bounds_hat` | `BetaHat/Main` | `5/8 <= beta <= 0.946`: hat-weighted chord majorant on 5 nodes (own derivation, independent of the ported strip lemma; checkers in `docs/proofs/`) |
| `BetaStrip.bhh_bounds_strip_J`, `BetaStrip.bhh_bounds_strip_L` | `BetaStrip/Main` | strip-expectation upper bounds: `beta <= (4/3)^(1/4) ~ 1.0746` (and `2/sqrt 3 ~ 1.1547`), with `5/8 <= beta`; own derivation, independent of the ported strip lemma (proof-term level; checkers in `docs/proofs/`) |
| `randMST` | `RandMST/Main` | random Euclidean MST has its own constant `beta_M` in `[1/4, 4]`, `beta_T/2 <= beta_M <= beta_T` |
| `Steiner.steiner_existence` | `Steiner/Main` | same for the Steiner tree, `beta_T/2 <= beta_S <= beta_T` |
| `mcdiarmid_two_sided`, `efronStein`, `efronStein_pi` | `Concentration`, `EfronSteinAux`, `McDiarmidGeneral` | McDiarmid, Efron-Stein (also non-identical marginals) |
| `nnCost_le`, `nn_ratio_log` | `NearestNeighbor`, `NNLowerLog` | NN `<= (ceil(log2 n)+1)/2 * OPT`; ratio `>= (1/8) log n` (`NNLower.nn_ratio_unbounded`) |
| `mstWeight_le_tourLength_le_two_mul` | `MST` | `MST <= OPT <= 2 MST` |

## Verification
`lake build BHHLean`, then `#print axioms BHHLean.bhh_existence` (also `randMST`, `Steiner.steiner_existence`,
`Dens.bhh_density_general_unconditional`): only `propext, Classical.choice, Quot.sound`
(`docs/proofs/HYGIENE.md`, `AXIOM_AUDIT.md`). Independent kernel checks:
- core-only replay of all `BHHLean` constants (`docs/proofs/KERNEL_REPLAY.md`);
- toolchain `leanchecker` over the exported root (commit 2f5fffd, all tracks): passed, exit 0.

## Proof strategy (Poisson-free)
1. Strip bound: `n` points in `S` have a tour `<= 4 sqrt n + 4`. 2. Cell inequalities give approximate subadditivity of `E L_n`.
3. NN-distance tails and growth bounds control errors. 4. An almost-subadditive lemma (ACL) gives `E L_n / sqrt n -> beta`.
5. Efron-Stein: `Var L_n <= C`. 6. Chebyshev along `n = k^2` plus monotone sandwich gives a.s. convergence.
7. Densities by step-function approximation; singular part and unbounded support by splitting, coupling and truncation.

## Open items
- The value of `beta` (proved range in 2D: `5/8 <= beta <= 0.946`; the existence theorems themselves still carry the older, strip-based `beta <= 4`).
- Two-sided rates of convergence (only the one-sided bias and lower tail are proved).
- The sharp (borderline) moment condition: `2+delta` is sufficient, a finite second moment is necessary.
- Upstreaming McDiarmid and Efron-Stein to Mathlib (`docs/proofs/MATHLIB_PR_NOTES.md`).
- Statement faithfulness was checked by review (`docs/proofs/FAITHFULNESS*.md`), not by a formal spec.

## Credits
- `devinokeefe/travelling-salesman-constant-bounds` (MIT, (c) 2026 Devin O'Keefe): definitions match theirs;
  `TourGeomAux_strip.lean` is ported from their `tourLength_unitSquare_le` (MIT notice kept in the header).
- McNelly (Christofides, MST <= OPT) and `mahdi-jfri` (metric TSP shortcutting) were surveyed; no code copied.
- Mathematics: Beardwood-Halton-Hammersley (1959), Steele (1981/1997), Rosenkrantz-Stearns-Lewis (1977),
  Pritchard (arXiv cs/0702114).

## Authors and license
John Enright and Claude (Anthropic). Apache-2.0 (`LICENSE`, `NOTICE`). How it was made: `docs/HOW_THIS_WAS_MADE.md`.
