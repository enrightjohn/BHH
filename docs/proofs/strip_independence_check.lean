import BHH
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
  let hit := s.toList.filter fun c => c == `BHH.euclidTourLength_unitSquare_le_aux || c == `BHH.euclidTourLength_unitSquare_le || c == `BHH.expectedTourLength_le_strip
  logInfo m!"{n}: strip-dependent = {!hit.isEmpty} {hit}"

elab "#chk " ids:ident* : command => do
  for i in ids do check i.getId
#chk BHH.Beta.bhh_bounds BHH.Beta.mst_bounds BHH.Beta.steiner_bounds BHH.Beta.bhh_existence_improved BHH.Beta.randMST_improved BHH.Beta.steiner_improved BHH.Beta.le_two_of_isBHHConstant BHH.Beta.half_le_of_isBHHConstant BHH.Beta.five_eighths_le_of_tendsto
#chk BHH.BetaStrip.beta_le_two_div_sqrt_three BHH.BetaStrip.beta_le_four_thirds_pow_quarter BHH.BetaStrip.bhh_bounds_strip_L BHH.BetaStrip.bhh_bounds_strip_J BHH.BetaStrip.expectedTourLength_le_L1 BHH.BetaStrip.expectedTourLength_le_J BHH.BetaStrip.walk_le
#chk BHH.BetaHat.beta_le_0_946 BHH.BetaHat.beta_le_Kc BHH.BetaHat.bhh_bounds_hat BHH.BetaHat.expectedTourLength_le_H BHH.BetaHat.pointwise_H
