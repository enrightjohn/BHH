import BHHLean
open Lean Elab Command

partial def collect (env : Environment) (n : Name) (seen : IO.Ref NameSet) : IO Unit := do
  if (← seen.get).contains n then return
  seen.modify (·.insert n)
  match env.find? n with
  | none => pure ()
  | some ci =>
    let mut cs : Array Name := #[]
    for c in ci.type.getUsedConstants do cs := cs.push c
    if let some v := ci.value? (allowOpaque := true) then
      for c in v.getUsedConstants do cs := cs.push c
    for c in cs do collect env c seen

def check (n : Name) : CommandElabM Unit := do
  let env ← getEnv
  let seen ← IO.mkRef ({} : NameSet)
  collect env n seen
  let s ← seen.get
  let hit := s.toList.filter fun c => match env.getModuleIdxFor? c with | some i => env.header.moduleNames[i.toNat]! == `BHHLean.TourGeomAux_strip | none => false
  logInfo m!"{n}: strip-dependent = {!hit.isEmpty} {hit}"

elab "#chk " ids:ident* : command => do
  for i in ids do check i.getId
#chk BHHLean.BetaStrip.beta_le_two_div_sqrt_three BHHLean.BetaStrip.beta_le_four_thirds_pow_quarter BHHLean.BetaStrip.walk_le BHHLean.expectedTourLength_le_strip BHHLean.euclidTourLength_comp_le BHHLean.Beta.bhh_bounds
#chk BHHLean.BetaHat.beta_le_0_946 BHHLean.BetaHat.beta_le_Kc BHHLean.BetaHat.bhh_bounds_hat BHHLean.BetaHat.expectedTourLength_le_H BHHLean.BetaHat.pointwise_H BHHLean.BetaHat.dist_le_hat BHHLean.BetaHat.tendsto_bH
