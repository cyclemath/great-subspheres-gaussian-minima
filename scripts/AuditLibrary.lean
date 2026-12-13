import ConvexGaussianLean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← Lean.getEnv
  let modules := env.allImportedModuleNames
  let auditedModules := #[`ConvexGaussianLean.Definitions.Core, `ConvexGaussianLean.Definitions.Measure,
    `ConvexGaussianLean.Definitions.Active, `ConvexGaussianLean.Definitions.Geometry,
    `ConvexGaussianLean.Statements.Core, `ConvexGaussianLean.Statements.Intrinsic,
    `ConvexGaussianLean.Statements.Active, `ConvexGaussianLean.Statements.Reduction,
    `ConvexGaussianLean.Statements.Comparison, `ConvexGaussianLean.Statement]
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Array Nat := Array.replicate auditedModules.size 0
  for (name, _) in env.constants.map₁ do
    if let some moduleIdx := env.getModuleIdxFor? name then
      if let some i := auditedModules.idxOf? modules[moduleIdx.toNat]! then
        let unexpected := (← Lean.collectAxioms name).filter (fun axiomName => !allowed.contains axiomName)
        if !unexpected.isEmpty then
          throwError "{name} depends on unexpected axioms: {repr unexpected}"
        counts := counts.modify i (· + 1)
  for i in [:auditedModules.size] do
    if counts[i]! == 0 then
      throwError "No declarations audited in {auditedModules[i]!}"
    Lean.logInfo m!"Library audit passed: {auditedModules[i]!} ({counts[i]!} declarations)"
