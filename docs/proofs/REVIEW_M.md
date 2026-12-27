# REVIEW_M: adversarial statement review, Track M (random Euclidean MST)

Scope: `SKELETON_M.md`, `R1_rand_mst.md`, `BHHLean/RandMST/*.lean` (12 modules, 20 sorries in 8 files,
counted: Defs 5, Link 2, Delete 2, Cells 1, Growth 2, Strat 6, Binom 1, Half 1). `lake build BHHLean.RandMST.Main`
passes (only `declaration uses sorry` warnings). Python checks: `/tmp/revM/chk.py`, `chk2.py` (`python3 -I`).

**Verdict: all 20 sorry-statements are TRUE as stated; DAG closes; no required fixes.**

| Sorry | Edge cases checked | Result |
|---|---|---|
| `mstOn_eq_mstE` (M0) | `Fin 0`: only `F=∅`, `mstOn=0`; `mstWeight`: no trees (`IsTree` needs `Nonempty`), `iInf ∅ = 0`. `Fin 1`: both 0. `n≥2`: spanning tree inside conn. `F` has weight `≤ w(F)` (loops/zero edges nonneg) | true |
| `mstOn_comp_equiv`, `_smul` (`s=0`: both sides 0), `_translate`, `measurable_mstOn` (finite `iInf`) | | true |
| `mstOn_sum_le`, `mstE_le_add_nnDist` | `A i`, `B k` force nonempty; `m=0`: 0 ≤ 0 (`nnDistTo` over `Fin 0` = 0) | true |
| `deg_pair` | `T'=T\{s(j,u')}∪{s(u,u')}` conn (path j-u-u'); `s(u,u')≠s(j,u')`, `s(j,u)` kept since `u≠u'`; ties `a_u=a_u'` fine; any minimiser, not only Kruskal | true (random-tie Kruskal on grids/dups/hex: 0 violations) |
| `mstE_succAbove_le_add` (K=8) | hub `F'` argument rechecked: `w(T)≥w(T-j)+Σ_N a_u` (loop at `j` weighs 0), `|x_u-x_m0|≤a_u+d`, `d=0` split, `d>0 ⇒ N⊆posNbrs`, `|N|≤8`. `m=0` trivial | true (6000 cases, ties/duplicates: 0 violations; sup ratio up 0.63, down 1.0) |
| `mstOn_cells_le` | `n=0`, empty cells, `m=1`; links `≤ (Δs+√2)/m`, telescoping `≤ m+√2 m`; hypothesis only needs `x` near centres | true (max `(M-Σ)/m` 1.04 vs 2.41) |
| `expectedMST_succ_sub_le` | `k≥1`; `8·E d ≤ 24/√k` | true |
| `abs_sub_le_of_succ_le` | `C≥0` forced by `k=1`; cases `N≥κ`, `1≤N<κ`, `N=0` (uses `a0=a1`); `κ=2` ok (`√(κ-1)≥√κ/√2`) | true (random walks, 0 violations) |
| `integral_mstOn_pi`, `integral_stratum_marginal_mst` | `ι` empty: Dirac, both 0 | true |
| `measurable_stratumMST`, `integrable_stratumMST` | dependent index type `{i // (ω i).1=j}` takes finitely many values; bound `n√2` a.e.; same shape as the proved tour version | true |
| `stratified_identity_mst`, `expectedMST_le_stratified` | statement is the `Stratify.lean` one with `mstOn`; `m=1` consistent; scaling `(1/m)≥0` | true |
| `integral_binomial_le_of_lipschitz` | `(κ-1)*m^2` has `κ≥2` so no ℕ truncation; `cellProb` clamp irrelevant for `m≥1`; `E|N-κ|≤√κ+1/(2√κ)` | true (exact binomial sums: `E|N-κ|/√κ ≤ 0.84 ≤ 2`) |
| `nnSum_le_two_mul_mstE` | `n≤1`: `nnSum=0`; `n≥2` each vertex has non-loop incident edge, each edge charged ≤2 | true (checked in chk.py) |

## Quantifiers, junk values, vacuity
* `IsMSTConstant`/`L2` have the exact hypothesis list of `IsBHHConstant`/`IsBHHConstantL2` (all `Ω : Type`, iid uniform, `P.map = volume.restrict unitSquare`). Satisfiable (`exists_iid_uniform_sequence`), so `randMST` and `mstConstant_unique` are not vacuous. TSP comparison quantifies over every `βT` with `IsBHHConstant βT`; `bhh_existence` supplies one. Numerics: `β_MST≈0.633` lies in `[β_TSP/2, β_TSP]≈[0.356,0.712]`, `≥1/4`.
* `variance_mstE_le` is `∃ V` for `n ≥ 2`; `expectedMST_cell_ineq` is `∃ C₃` over all admissible `(κ,n,m)`; both match the consumers (`tendsto_of_cell_ineq` typechecks).
* `nnDist`/`nnDistTo` junk `0` for `Fin 0` only enters `m=0`, where all sides are 0. No a.e. vs everywhere gap: pointwise lemmas are everywhere; `n√2` bounds are a.e. and used only for integrability.
* Measure-dependent index types: the measurability sorry is exactly what prevents a junk Bochner `0`; keep it first among the Strat chunks.

## DAG
`Defs → Link → {Cone, Delete} → Var → Growth → {Cells, Strat} → Binom`, `Var → AS`, `Growth → Half`, all into `Main`. Every sorry is consumed (Half by `quarter_le_of_tendsto`, `Link` by `Delete`/`Cells`). No cycles, no unused stubs, no extra hypotheses introduced by glue.

## Cosmetic (not required)
* `R1_rand_mst.md` still says `K=6` and "existing `mstE`" (Lean: `K=8`, `mstE` defined in `Defs`); SKELETON documents both.
* Honest difficulty: `Delete` (F' on `ι\{j}` with a first-hit-neighbour path argument and `succAbove` reindexing) is likely 500-700 lines, above the quoted ~450.

**Required fixes: none.**
