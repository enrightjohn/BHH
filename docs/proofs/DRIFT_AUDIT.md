# Statement drift audit (951a6c0 vs working tree; HEAD 18e50b7 + uncommitted NNTail.lean)

Method: scripted extraction of every top-level decl in the 9 target files at both versions.
Whitespace-normalized signatures (name, binders, hypotheses, conclusion: all text before `:=`)
compared exactly; def bodies compared in full; header lines (`open`, `variable`, `namespace`,
`section`, `instance`, `notation`, `attribute`) diffed. `lake build` passes; no `sorry` or
`axiom` remains in `BHHLean/*.lean`.

## Result: NO statement drift in the 9 files

- All 43 formerly-sorry decls (TourGeom 13, CellSubadd 1, NNTail 6, Growth 6, Stratify 10,
  Binomial 1, ACL 1, Variance 1, AlmostSure 4) have identical signatures. All other
  pre-existing decls are also identical.
- Helper defs are identical, bodies included: `nnDist`, `nnDistTo`, `euclidTourLengthOn`,
  `nnLaw` (and its `IsProbabilityMeasure` instance), `cellCentre`, `cellSubaddConst`,
  `expectedTourLength`, `cellMap`, `cellUniform`, `cellPair`, `cellProb`, `IsBHHConstantL2`.
- `Defs.lean` has an empty diff and imports only Mathlib. `IsBHHConstant`,
  `IsBHHConstantCanonical` and `IsBHHConstant.canonical` are unchanged. `Concentration.lean`
  and `Main.lean` are also unchanged.
- Header context is unchanged: the only changes are new imports of the aux files
  (`TourGeomAux_a`, `TourGeomAux_strip`, `NNTailAux_B`, `StratifyAux_A`) and a new
  `section P4aAux` in Binomial. No `open`, `variable`, notation or attribute lines changed
  in the 9 files.

## Additions (new decls only; no old decl altered)
TourGeom: euclidDist_smul, euclidDist_add_right, euclidTourLength_reindex,
continuous_euclidDist_pair, euclidDist_le_sqrt_two, finRotate_ne_self,
measurable_euclidDist_pair, measurable_edge. CellSubadd: snakeCol, snakeIdx, snake lemmas,
insertCellEquiv, cells_induction. NNTail: measurable_nnDist_aux, ae_nnDist_le_aux.
Stratify: vol_slice, vol_union, key1D, measurable_cellMap, integral_stratum_*. Binomial:
binW_*, p4a_*. ACL: acl_cover, acl_alg, acl_key.

## Outside the 9 files (LOW)
- NearestNeighbor.lean: the sorry'd DRAFT `exists_nn_lower_bound` (constant
  `(1/3) logb 2 (n+1) + 4/9`, "from memory") was deliberately deleted in 18e50b7. It is
  superseded by `nn_ratio_log` (NNLowerLog.lean, ratio >= (1/8) log n). Nothing references
  the old name. `finRotate_ne_self` was renamed `nn_finRotate_ne_self` (same statement).

## Action items
None.
