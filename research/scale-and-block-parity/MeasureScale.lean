import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.NormNum

/-! Exact conditions for comparing two scalar multiples of an arbitrary measure. -/

open MeasureTheory Set
open scoped ENNReal

namespace Hearthline.MeasureScale

variable {X : Type*} [MeasurableSpace X]

/-- Doubling leaves a measure unchanged exactly when every measurable set has mass zero
or infinity. -/
theorem double_eq_iff (μ : Measure X) :
    (2 : ℝ≥0∞) • μ = μ ↔ ∀ S, MeasurableSet S → μ S = 0 ∨ μ S = ∞ := by
  constructor
  · intro h S _
    by_cases hzero : μ S = 0
    · exact Or.inl hzero
    right
    by_contra htop
    have e := congrArg (fun ν : Measure X ↦ ν S) h
    change 2 * μ S = μ S at e
    have : (2 : ℝ≥0∞) = 1 := (ENNReal.mul_eq_right hzero htop).1 e
    norm_num at this
  · intro h
    ext S hS
    rcases h S hS with hs | hs <;> simp [smul_eq_mul, hs]

/-- One finite, positive reading is necessary and sufficient to recover the order of *all*
scalar multipliers, including infinity. -/
theorem reflects_order_iff (μ : Measure X) :
    (∀ a b : ℝ≥0∞, a • μ ≤ b • μ → a ≤ b) ↔
      ∃ S, MeasurableSet S ∧ 0 < μ S ∧ μ S < ∞ := by
  constructor
  · intro reflect
    by_contra missing
    have h : (2 : ℝ≥0∞) • μ = μ := (double_eq_iff μ).2 fun S hS ↦ by
      by_cases hz : μ S = 0
      · exact Or.inl hz
      right
      by_contra ht
      exact missing ⟨S, hS, pos_iff_ne_zero.mpr hz, lt_top_iff_ne_top.mpr ht⟩
    have : (2 : ℝ≥0∞) ≤ 1 := reflect 2 1 (by rw [h, one_smul])
    norm_num at this
  · rintro ⟨S, -, hp, hf⟩ a b h
    exact (ENNReal.mul_le_mul_iff_left hp.ne' hf.ne).1 (h S)

/-- A nonzero sigma-finite measure always has such a test set. -/
theorem reflects_order_of_sigmaFinite (μ : Measure X) [SigmaFinite μ] (hμ : μ ≠ 0)
    (a b : ℝ≥0∞) (h : a • μ ≤ b • μ) : a ≤ b := by
  obtain ⟨S, hS, -, hp, hf⟩ := Measure.exists_subset_measure_lt_top (μ := μ)
    MeasurableSet.univ (show 0 < μ univ from Measure.measure_univ_pos.mpr hμ)
  exact (reflects_order_iff μ).2 ⟨S, hS, hp, hf⟩ a b h

/-- The opposite case, already possible on a one-point space. The nonzero atom has infinite mass and doubling
the measure leaves it fixed. -/
theorem infinite_atom (x : X) :
    (2 : ℝ≥0∞) • ((∞ : ℝ≥0∞) • Measure.dirac x) = (∞ : ℝ≥0∞) • Measure.dirac x ∧
    (∞ : ℝ≥0∞) • Measure.dirac x ≠ 0 := by
  constructor
  · rw [smul_smul]
    simp
  · simp

end Hearthline.MeasureScale
