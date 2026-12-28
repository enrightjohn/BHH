# Statement drift audit 2 (Dim and Dens tracks; HEAD 9a6b669)
Method: whitespace-normalized signatures (all text before `:=`) compared exactly; defs, headers diffed.
## Baseline
- Every `Dim/*` and `Dens/*` module was FIRST committed in 1f466a8, already proved. The only
  committed `sorry` statements are 6 in `Dens/Future.lean` @1f466a8.
- The Dim (3) and Dens-upper (9) sorry skeletons were never committed; their frozen form is the
  prose in `SKELETON_D.md`/`SKELETON_F.md` and `D1`/`D2`. Those were compared by hand.
## 1. Committed sorries (Future.lean, 1f466a8 vs HEAD): NO drift
`exists_closing`, `sum_tour_le_tour_add_of_separated`, `integral_sqrt_binomial_ge`,
`lawTour_stepMeasure_ge`, `liminf_step_ge`, `liminf_lawTour_density_ge`, and glue
`tendsto_lawTour_density`, `bhh_density`: identical signatures and headers. Only new decl:
support lemma `expectedTourLength_ge_affine_sqrt`. No other pre-existing file changed since
1f466a8, so all relied-on defs (`IsDens`, `dens`, `tvDens`, `sqrtInt`, `LimsupLE`, ...) are unchanged.

## 2. Uncommitted skeleton sorries vs prose: NO drift found
Dim: `bhh_existence_dim`, `exists_cell_index`, `euclidTourLength_unitCube_le`,
`integral_nnDistTo_sq_le`. Dens: `sum_nnDist_sq_le`, `variance_..._le_gen`,
`euclidTourLength_le_add_sqrt_card_ne`, `exists_maximal_coupling`, `lawTour_le_of_coupling`,
`stepMeasure_eq_dens`, `sqrtInt_stepFun`, `isWeight_cellWeight`, `stratified_identity_w`,
`tendsto_tvDens_stepDens`, `bhh_density_upper`.

## 3. Documented deviations from D1/D2 (not drift; need owner approval per thesis rule)
- Dim: upper bound is `stripConst d`, not thesis `C_d`; lex cell index `2(2+sqrt d)`; Holder-free P4.
- D-grid in TV form (`tendsto_tvDens_stepDens`) instead of L1; equivalent.
- D-SA gained `0 <= s` (false without it); `stratified_identity_w` dropped `1 <= n` (harmless).
- `bhh_density` assumes `hbeta`; `bhh_density_upper_unconditional` discharges it (upper half only).
`lake build` OK; `#print axioms` of all above: propext, Classical.choice, Quot.sound only.
LOW: `Dens/Future.lean:12` still says "sorry-ed STATEMENT" (stale).
Verdict: no statement drift. Residual risk: Dim/Dens skeleton check rests on prose, not frozen Lean.
