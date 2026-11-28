import RememberedRoot

noncomputable section
open Finset Polynomial New New.Selmer Hearthline.CoordinateTransfer Hearthline.RememberedRoot
open scoped ENNReal NNReal NNRat Classical

namespace Hearthline.FixedFamily

variable {p : ℕ} [ThePrime p]

/-- With at most k as-yet unmarked polynomials, k+1 sampling stages suffice.
Each subsequent numerical order bound is fixed before any polynomials are supplied. -/
private theorem finish_pending {ρ : ℚ≥0} (hρ : 0 < ρ) (B : ℝ≥0) (k : ℕ) :
    ∀ lo : ℚ≥0, 0 < lo → ∃ H : ℕ,
    ∀ (ι : Type) [Fintype ι] (g : ι → (intQpBar p)[X]) (x : ι → intQpBar p) (U : Finset ι),
      U.card ≤ k → (∀ i ∉ U, marked lo ρ (g i)) → (∀ i, (ρ:ℝ≥0) ≤ ellVal (x i).val) →
      (∑ i, ellVal ((g i).eval (x i)).val ≤ B) →
      ∃ ζ : intQpBar p, ζ^(p^H)=1 ∧ ellVal (ζ-1).val ≤ (ρ:ℝ≥0) ∧
        ∀ i, ellVal ((g i).eval (ζ-1)).val ≤ ellVal ((g i).eval (x i)).val := by
  induction k with
  | zero =>
    intro lo pos
    obtain ⟨H,_,_,_,step⟩ := stage (p := p) hρ pos B
    refine ⟨H,?_⟩
    intro ι _ g x U card paid deep init
    have empty := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero card)
    obtain ⟨z,power,far,ok,_⟩ := step ι g x deep init
    exact ⟨z,power,far,fun i ↦ ok i (paid i (by simp [empty]))⟩
  | succ k ih =>
    intro lo pos
    obtain ⟨H,lo',pos',smaller,step⟩ := stage (p := p) hρ pos B
    obtain ⟨J,rest⟩ := ih lo' pos'
    refine ⟨max H J,?_⟩
    intro ι _ g x U card paid deep init
    obtain ⟨z,power,far,ok,mark⟩ := step ι g x deep init
    by_cases done : ∀ i, ellVal ((g i).eval (z-1)).val ≤ ellVal ((g i).eval (x i)).val
    · exact ⟨z,lift_order (le_max_left ..) power,far,done⟩
    · obtain ⟨i,failed⟩ := not_forall.1 done
      have member : i ∈ U := by_contra fun absent ↦ failed (ok i (paid i absent))
      have short : (U.erase i).card ≤ k := by rw [card_erase_of_mem member];omega
      have kept (j : ι) (out : j ∉ U.erase i) : marked lo' ρ (g j) := by
        by_cases eq : j=i
        · exact eq ▸ mark i failed
        · exact marked_mono smaller (paid j (fun inside ↦ out (mem_erase.2 ⟨eq,inside⟩)))
      obtain ⟨w,wp,wf,all⟩ := rest ι g x (U.erase i) short kept deep init
      exact ⟨w,lift_order (le_max_right ..) wp,wf,all⟩

/-- At fixed family size, exact sampling works with every finite starting budget.
The order bound is independent of polynomial degrees, coefficients and initial points. -/
theorem exact_scalar {ρ : ℚ≥0} (hρ : 0 < ρ) (B : ℝ≥0) (k : ℕ) :
    ∃ H, scalarRule p (· ≤ k) ρ B H := by
  obtain ⟨H,go⟩ := finish_pending (p := p) hρ B k ρ hρ
  exact ⟨H,fun ι _ g x count deep init ↦ go ι g x univ (by simpa using count)
    (by simp) deep init⟩

theorem exact_all_coordinate_counts {ρ : ℚ≥0} (hρ : 0 < ρ) (B : ℝ≥0) (k : ℕ) :
    ∃ H, ∀ s₀, jointRule p (· ≤ k) ρ B H s₀ := by
  obtain ⟨H,select⟩ := exact_scalar (p := p) hρ B k
  exact ⟨H,lift_coordinates select⟩

end Hearthline.FixedFamily
