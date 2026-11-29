import UnitMatrix137
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.UnitTest

open Polynomial New.Selmer.CriticalDepth.Seven
open scoped Classical

private local instance : Fact (Nat.Prime 137) := ⟨by decide⟩

private theorem small (a : ℤ_[137]) : PadicInt.toZMod a = 0 ↔ ‖a‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton, PadicInt.norm_lt_one_iff_dvd]

private theorem value (a : ℤ_[137]) :
    aeval a (form ℤ) = a ^ 3 - 5 * a - 5 := by
  simp [form, cubic, Cubic.toPoly, map_ofNat]
  ring

private theorem deriv (a : ℤ_[137]) :
    aeval a (form ℤ).derivative = 3 * a ^ 2 - 5 := by
  simp [form, cubic, Cubic.toPoly, derivative_add, derivative_mul, map_ofNat]
  ring

theorem lifted_root (i : Fin 3) : ∃ z : ℤ_[137],
    z ^ 3 - 5 * z - 5 = 0 ∧ PadicInt.toZMod z = residues i := by
  let a : ℤ_[137] := (residues i).val
  have reduction : PadicInt.toZMod a = residues i := by simp [a]
  have hs : ‖aeval a (form ℤ)‖ < 1 := (small _).1 (by
    simp only [value, map_sub, map_pow, map_mul, map_ofNat, reduction]
    exact (residue_roots i).1)
  have nonzero : ¬ ‖aeval a (form ℤ).derivative‖ < 1 := by
    rw [← small]
    simp only [deriv, map_sub, map_pow, map_mul, map_ofNat, reduction]
    exact (residue_roots i).2
  have hu := le_antisymm (PadicInt.norm_le_one (aeval a (form ℤ).derivative)) (le_of_not_gt nonzero)
  obtain ⟨z, hz, close, -, -⟩ := hensels_lemma (F := form ℤ) (a := a)
    (by simpa [hu] using hs)
  refine ⟨z, (value z).symm.trans hz, ?_⟩
  rw [hu, ← small, map_sub, sub_eq_zero, reduction] at close
  exact close

end New.Selmer.ClassTransfer.Sextic.UnitTest
