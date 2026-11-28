import SameArithmeticInput
import FiniteRows
import LengthReadings
import Lean

open Lean Elab Command

run_cmd do
  let env ← getEnv
  for name in [`New.Selmer.selmerAtPoint, `New.Selmer.exists_matrix_selmerAtPoint_equiv,
      `Hearthline.SameArithmeticInput.same_input, `Hearthline.FiniteRows.finite_valuation_readings,
      `Hearthline.UnboundedRows.no_uniform_original_rows, `Hearthline.LengthReadings.no_finite_valuation_family] do
    unless env.contains name do throwError "missing input or result {name}"
  for name in [`riemannHypothesis, `New.grh] do
    if env.contains name then throwError "unexpected final project theorem {name}"

#print axioms Hearthline.SameArithmeticInput.same_input
#print axioms Hearthline.SelmerObservation.redundant_for_all_iff
#print axioms Hearthline.FiniteRows.finite_valuation_readings
#print axioms Hearthline.UnboundedRows.no_uniform_original_rows
#print axioms Hearthline.LengthReadings.no_finite_valuation_family
