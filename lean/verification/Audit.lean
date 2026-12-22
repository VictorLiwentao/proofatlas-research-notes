import Solution
import Lean.Util.CollectAxioms

#print axioms ProofAtlas.Checkpoints.curvature
#print axioms ProofAtlas.Checkpoints.localization
#print axioms ProofAtlas.Checkpoints.momentEstimate
#print axioms ProofAtlas.Checkpoints.transfer
#print axioms ProofAtlas.Checkpoints.radialMinimum

-- Check all declarations by defining module, including private auxiliaries.
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let modules := env.header.moduleNames
  let mut count : Nat := 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := modules[idx.toNat]!
    if (`ProofAtlas).isPrefixOf mod || mod == `Solution then
      count := count + 1
      for ax in ← collectAxioms name do
        unless allowed.contains ax do
          throwError "{name} in {mod} depends on unexpected axiom {ax}"
  if count == 0 then throwError "Empty project audit"
  logInfo m!"Checked {count} project declarations"
