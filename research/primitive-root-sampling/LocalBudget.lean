import FamilyBudget

noncomputable section
open Finset Polynomial New New.Selmer Hearthline.ShellIndices Hearthline.ShellSampling
open Hearthline.CyclotomicNodes Hearthline.FamilyBudget
open scoped ENNReal NNReal NNRat Classical

namespace Hearthline.LocalBudget

variable {p : ℕ} [ThePrime p]

/-- For comparison to the Gauss valuation at the *sampled* radius, even one polynomial
can block all the selected shells. Its factors are the shell-by-shell blockers. -/
theorem single_polynomial_iff {ρ : ℚ≥0} (K : Finset ℕ) (allow : ∀ n ∈ K, rootRadius p (n+1) ≤ ρ)
    (B δ : ℝ≥0) :
    (∀ g : (intQpBar p)[X], gaussVal ρ g ≤ B → ∃ n ∈ K, ∃ ζ : intQpBar p,
      IsPrimitiveRoot ζ (p^(n+1)) ∧ ellVal (g.eval (ζ-1)).val ≤ gaussVal (rootRadius p (n+1)) g + δ)
    ↔ B < threshold p K δ := by
  refine ⟨?_,fun below _ ↦ select_poly K allow below _⟩
  intro works
  by_contra! enough
  choose ω pr using fun n : ℕ ↦ exists_isPrimitiveRoot_pow (ℓ := p) (n+1)
  let m (n : ℕ) := firstFailure p n δ
  let f (n : ℕ) := extremal (ω n) (m n)
  let g := ∏ n ∈ K, f n
  have initial : gaussVal ρ g ≤ B := by
    have eq : gaussVal ρ g = threshold p K δ := by
      dsimp only [g]
      rw [gaussVal_prod,threshold,ENNReal.ofNNReal_finsetSum]
      refine sum_congr rfl fun n hn ↦ ?_
      dsimp only [f]
      rw [extremal_gauss (pr n),coe_mass]
      rw [min_eq_left (by exact_mod_cast allow n hn : radius p n ≤ (ρ:ℝ≥0))]
    exact eq.le.trans (ENNReal.coe_le_coe.2 enough)
  obtain ⟨n,hn,z,prim,hit⟩ := works g initial
  let Q := ∏ i ∈ K.erase n, f i
  let a := rootRadius p (n+1)
  have split : g = f n * Q := (Finset.mul_prod_erase K f hn).symm
  have finite : gaussVal a Q ≠ ⊤ := by
    dsimp only [Q]
    rw [gaussVal_prod]
    apply ENNReal.sum_ne_top.2
    intro i _
    dsimp only [f]
    rw [extremal_gauss (pr i)]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))
  have shell : gaussVal a (f n) = ellVal ((f n).eval 0).val := by
    dsimp only [f]
    rw [extremal_gauss (pr n),extremal_origin (pr n),coe_mass]
    simp [a,radius]
  have fail : gaussVal a (f n)+δ < ellVal ((f n).eval (z-1)).val := shell ▸ block_shell (pr n) δ prim
  have boundQ := gaussVal_le_eval Q (ellVal_sub_one_eq_rootRadius (by omega : 1 ≤ n+1) prim).ge
  apply hit.not_gt
  rw [split,gaussVal_mul,eval_mul,ellVal_val_mul]
  calc _ = (gaussVal a (f n)+δ)+gaussVal a Q := by ac_rfl
    _ < ellVal ((f n).eval (z-1)).val+gaussVal a Q := (ENNReal.add_lt_add_iff_right finite).2 fail
    _ ≤ _ := add_le_add_right boundQ _

end Hearthline.LocalBudget
