import ConcreteShells
import LocalBudget
import Lean.Util.FoldConsts

open Lean Elab Command

namespace Hearthline.Independence

/-- Follow constants in the types and available values of imported declarations. -/
private def reachable (env : Environment) (start : Name) : NameSet := Id.run do
  let mut todo := #[start]
  let mut seen : NameSet := ({} : NameSet).insert start
  let mut i := 0
  while i < todo.size do
    let current := todo[i]!
    i := i+1
    let some entry := env.find? current | continue
    let refs := entry.type.getUsedConstants ++
      ((entry.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
    for name in refs do
      if seen.contains name then continue
      seen := seen.insert name
      todo := todo.push name
  return seen

run_cmd do
  let env ← getEnv
  let start := `Hearthline.FixedFamily.exact_all_coordinate_counts
  let seen := reachable env start
  for target in [`Hearthline.PositiveShells.positive_stage,`Hearthline.RememberedRoot.credit,
      `Hearthline.ShellSampling.sample_prefix,`Lagrange.leadingCoeff_eq_sum,
      `New.Selmer.ellVal_pow_sub_one_of_isPrimitiveRoot] do
    unless seen.contains target do throwError "Expected dependency absent: {target}"
  for target in [`New.Selmer.exists_rootOfUnity_eval_le_gaussVal_add,
      `New.Selmer.exists_rootsOfUnity_ellVal_eval_le_add,`New.Selmer.exists_rootsOfUnity_fixed_family,
      `New.Selmer.exists_anticyclotomic_twist,`riemannHypothesis,`New.grh,`sorryAx] do
    if seen.contains target then throwError "Forbidden dependency found: {target}"
  for target in [`riemannHypothesis,`New.grh] do
    if env.contains target then throwError "Unexpected terminal import: {target}"
  logInfo "Reconstructed the fixed-family proof from interpolation and the harmonic sum."

#print axioms Hearthline.ShellSampling.sample_prefix
#print axioms Hearthline.LocalBudget.single_polynomial_iff
#print axioms Hearthline.FamilyBudget.covers_iff
#print axioms Hearthline.UniformEndpoint.uniform_iff_below_limit
#print axioms Hearthline.FixedFamily.exact_all_coordinate_counts
#print axioms Hearthline.ConcreteShells.at_the_boundary

end Hearthline.Independence
