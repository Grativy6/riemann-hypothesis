import AllRootTargets
import ResidueArity
import SameReducedPoint
import Lean

open Lean Elab Command

run_cmd do
  let env ← getEnv
  for name in [`New.Selmer.selmerAtPoint, `New.Selmer.BoundsSelmer, `Hearthline.ActualBoard.exact_board_size,
      `Hearthline.ActualBoard.strict_threshold, `Hearthline.ResidueArity.smallest_finite_obstruction,
      `Hearthline.AllRootTargets.sharp_at_every_root, `Hearthline.CyclotomicReading.primitive_witness] do
    unless env.contains name do throwError "Missing statement {name}"
  for name in [`riemannHypothesis, `New.grh] do
    if env.contains name then throwError "Unexpected final project theorem {name}"

#print axioms Hearthline.MarkedTwist.exactReadingEquiv
#print axioms Hearthline.ResidueArity.smallest_finite_obstruction
#print axioms Hearthline.ActualBoard.exact_board_size
#print axioms Hearthline.ActualBoard.strict_threshold
#print axioms Hearthline.AllRootTargets.sharp_at_every_root
#print axioms Hearthline.CyclotomicReading.primitive_witness
#print axioms Hearthline.SameReducedPoint.same_submodule
