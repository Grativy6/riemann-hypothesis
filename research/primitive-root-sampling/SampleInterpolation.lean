import New.Congruences.Selmer.RootsOfUnity
import Mathlib.LinearAlgebra.Lagrange

noncomputable section
open Finset Polynomial New New.Selmer

namespace Hearthline.SampleInterpolation

/-- One Lagrange term must have norm at least one because the terms sum to the leading
coefficient. The comparison uses the denominator at the same selected node. -/
theorem one_node {K : Type*} [NormedField K] [IsUltrametricDist K]
    {m : ℕ} (v : ℕ → K) (inj : Set.InjOn v (range (m+1))) (P : K[X])
    (monic : P.Monic) (degree : P.natDegree = m) :
    ∃ i ∈ range (m+1), ‖∏ j ∈ (range (m+1)).erase i, (v i-v j)‖ ≤ ‖P.eval (v i)‖ := by
  let s := range (m+1)
  let den (i : ℕ) := ∏ j ∈ s.erase i, (v i-v j)
  let term (i : ℕ) := P.eval (v i)/den i
  have balance : ∑ i ∈ s, term i = 1 := by
    have shape : (s.card : WithBot ℕ) = P.degree+1 := by
      rw [degree_eq_natDegree monic.ne_zero,degree]
      simp [s]
    exact (Lagrange.leadingCoeff_eq_sum inj shape).symm.trans monic
  obtain ⟨i,hi,largest⟩ := s.exists_max_image (fun i ↦ ‖term i‖) nonempty_range_add_one
  have one_le : 1 ≤ ‖term i‖ := by
    simpa only [balance,norm_one] using
      (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty
        (s := s) nonempty_range_add_one (f := term) largest)
  have d0 : den i ≠ 0 := prod_ne_zero_iff.2 fun j hj ↦
    sub_ne_zero.2 fun eq ↦ (mem_erase.1 hj).1 (inj (mem_erase.1 hj).2 hi eq.symm)
  rw [show ‖term i‖ = ‖P.eval (v i)‖ / ‖den i‖ from norm_div ..] at one_le
  exact ⟨i,hi,(one_le_div (norm_pos_iff.2 d0)).1 one_le⟩

/-- The same statement for the integral coefficients, norm and valuation used by the
maintained project. It applies to every monic polynomial of the specified degree. -/
theorem one_integral_node {p : ℕ} [ThePrime p] {m : ℕ} (v : ℕ → intQpBar p)
    (inj : Set.InjOn v (range (m+1))) (P : (intQpBar p)[X])
    (monic : P.Monic) (degree : P.natDegree = m) :
    ∃ i ∈ range (m+1), ellVal (P.eval (v i)).val ≤
      ellVal (∏ j ∈ (range (m+1)).erase i, (v i-v j)).val := by
  let incl := (intQpBar p).subtype
  have inj' : Set.InjOn (fun i ↦ incl (v i)) (range (m+1)) := fun _ hi _ hj eq ↦
    inj hi hj (Subtype.ext eq)
  obtain ⟨i,hi,h⟩ := one_node _ inj' (P.map incl) (monic.map incl) ((monic.natDegree_map _).trans degree)
  refine ⟨i,hi,ellVal_le_ellVal ?_⟩
  change ‖incl (∏ j ∈ (range (m+1)).erase i, (v i-v j))‖ ≤ ‖incl (P.eval (v i))‖
  simpa only [map_prod,map_sub,eval_map_apply] using h

end Hearthline.SampleInterpolation
