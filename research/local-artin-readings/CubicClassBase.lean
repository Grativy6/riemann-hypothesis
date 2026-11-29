import SplittingCharacter
import TauCeti.NumberTheory.EffectiveBounds.Discriminant.Basic
import TauCeti.RingTheory.Norm.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Norm

noncomputable section

namespace New.Selmer.ClassTransfer

open Polynomial NumberField Module Ideal
open New.Selmer.CriticalDepth.Seven
open scoped NumberField nonZeroDivisors Real Classical

scoped instance cubicIrreducible : Fact (Irreducible (form ℚ)) := ⟨rational_irreducible⟩
abbrev K := AdjoinRoot (form ℚ)
abbrev powerBasis : PowerBasis ℚ K := AdjoinRoot.powerBasis (monic ℚ).ne_zero
scoped instance nf : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := powerBasis.finite

abbrev root : K := AdjoinRoot.root (form ℚ)

theorem degree_three : finrank ℚ K=3 := powerBasis.finrank.trans ((AdjoinRoot.powerBasis_dim _).trans (degree ℚ))

theorem cubic_equation : root^3-5*root-5=0 := by
  have form_eq : form ℚ=X^3-5*X-5 := by simp [form,cubic,Cubic.toPoly,sub_eq_add_neg,map_ofNat]
  have h := (congrArg (AdjoinRoot.mk (form ℚ)) form_eq).symm.trans AdjoinRoot.mk_self
  simpa [root,map_ofNat] using h

theorem minimum : minpoly ℚ powerBasis.gen=form ℚ := by
  apply (minpoly.eq_of_irreducible_of_monic rational_irreducible _ (monic ℚ)).symm
  rw [show powerBasis.gen=root from AdjoinRoot.powerBasis_gen _]
  simpa [form,cubic,Cubic.toPoly,sub_eq_add_neg,map_ofNat] using cubic_equation

theorem root_integral : IsIntegral ℤ root := by
  refine ⟨form ℤ,monic ℤ,?_⟩
  simpa [form,cubic,Cubic.toPoly,sub_eq_add_neg,map_ofNat] using cubic_equation

def integralRoot : 𝓞 K := ⟨root,root_integral⟩

theorem discr_bound : (NumberField.discr K).natAbs ≤ 175 := by
  apply NumberField.natAbs_discr_le_of_basis_isIntegral_of_discr_eq_int powerBasis.basis
    (d:= -175)
  · intro i
    rw [powerBasis.basis_eq_pow]
    exact root_integral.pow _
  · rw [Algebra.discr_powerBasis_eq_minpoly_discr,minimum,discriminant]
    norm_num

theorem norm_at_two : Algebra.norm ℚ (root+2)=3 := by
  have h := powerBasis.norm_algebraMap_sub_gen (-2)
  rw [minimum,show (form ℚ).eval (-2) = -3 by norm_num [form,cubic,Cubic.toPoly,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_neg,Polynomial.eval_pow]] at h
  have e : algebraMap ℚ K (-2)-powerBasis.gen= -(root+2) := by
    rw [AdjoinRoot.powerBasis_gen,map_neg,map_ofNat];ring
  rw [e,Algebra.norm_neg,degree_three] at h
  linarith

theorem norm_ideal_three : Ideal.absNorm (Ideal.span {integralRoot+2})=3 := by
  have hn : Algebra.norm ℤ (integralRoot+2)=3 := by
    exact_mod_cast (show (Algebra.norm ℤ (integralRoot+2) : ℚ)=3 by
      rw [Algebra.coe_norm_int];exact norm_at_two)
  rw [Ideal.absNorm_span_singleton,hn];decide

theorem minkowski_lt_four :
    (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K *
      ((finrank ℚ K).factorial / (finrank ℚ K : ℝ) ^ (finrank ℚ K) * Real.sqrt |(NumberField.discr K : ℝ)|)<4 := by
  have places := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [degree_three] at places ⊢
  have places_le : InfinitePlace.nrComplexPlaces K≤1 := by omega
  have p : (4/Real.pi)^InfinitePlace.nrComplexPlaces K ≤ (4/3 : ℝ) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 places_le with z|o
    · rw [z,pow_zero];norm_num
    · rw [o,pow_one]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_three.le
  have bound : |(NumberField.discr K : ℝ)| ≤ 175 := by
    have b : ((NumberField.discr K).natAbs:ℝ) ≤ 175 := by exact_mod_cast discr_bound
    simpa using b
  have sq : Real.sqrt |(NumberField.discr K:ℝ)| < 27/2 := by
    rw [Real.sqrt_lt' (by norm_num : (0:ℝ)<27/2)]
    linarith
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right p (by positivity))
  norm_num
  linarith

end New.Selmer.ClassTransfer
