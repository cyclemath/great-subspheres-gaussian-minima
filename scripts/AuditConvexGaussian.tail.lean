
-- Appended to a temporary copy to inspect every local declaration, including private ones.
example : ConvexGaussianLean.Spec.CompletionContract :=
  ConvexGaussianLean.CompletionBinding.completionContract

example : ConvexGaussianLean.Spec.Theorem_1_1 :=
  ConvexGaussianLean.Theorem11Binding.theorem_1_1

set_option maxHeartbeats 0 in
run_cmd do
  let env ← Lean.getEnv
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut failures : Array (Lean.Name × Array Lean.Name) := #[]
  for (name, _) in env.constants.map₂ do
    count := count + 1
    let unexpected := (← Lean.collectAxioms name).filter (fun axiomName => !allowed.contains axiomName)
    if !unexpected.isEmpty then
      failures := failures.push (name, unexpected)
  if count < 6659 then
    throwError "Incomplete proof audit: {count} local declarations"
  if !failures.isEmpty then
    throwError "Unexpected transitive axioms: {repr failures}"
  Lean.logInfo m!"Integrated audit passed: {count} local declarations"
