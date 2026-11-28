import CoordinateTransfer
import ZeroBudget

noncomputable section
open Finset Polynomial New New.Selmer Hearthline.CyclotomicNodes Hearthline.FamilyBudget
open Hearthline.CoordinateTransfer Hearthline.ZeroBudget
open scoped ENNReal NNReal NNRat Classical

namespace Hearthline.UniformEndpoint

variable {p : ℕ} [ThePrime p]

def candidates (p : ℕ) (ρ : ℚ≥0) (H : ℕ) := (range H).filter fun n ↦ rootRadius p (n+1) ≤ ρ

theorem at_fixed_order (ρ : ℚ≥0) (B : ℝ≥0) (H : ℕ) :
    scalarRule p (fun _ ↦ True) ρ B H ↔ B < threshold p (candidates p ρ H) 0 := by
  let K := candidates p ρ H
  have allowed (n : ℕ) (hn : n ∈ K) := (mem_filter.1 hn).2
  rw [← covers_iff K allowed B 0]
  constructor
  · intro works ι _ g x deep init
    obtain ⟨z,pow,far,each⟩ := works ι g x trivial deep init
    obtain ⟨n,nH,prim,small⟩ := recover_order pow far
    exact ⟨n,mem_filter.2 ⟨mem_range.2 nH,small⟩,z,prim,by simpa using each⟩
  · intro works ι _ g x _ deep init
    obtain ⟨n,hn,z,pr,each⟩ := works ι g x deep init
    have nH := mem_range.1 (mem_filter.1 hn).1
    have val := ellVal_sub_one_eq_rootRadius (by omega : 1 ≤ n+1) pr
    refine ⟨z,lift_order (Nat.succ_le_of_lt nH) pr.pow_eq_one,?_,by simpa using each⟩
    exact val.le.trans (by exact_mod_cast (allowed n hn))

/-- Exact zero-error endpoint at the original order of quantifiers and any nonzero
coordinate bound. H is selected before the size and contents of the test family. -/
theorem uniform_iff_below_limit {ρ : ℚ≥0} {N : ℕ}
    (start : ∀ n, rootRadius p (n+1) ≤ ρ ↔ N ≤ n) (B : ℝ≥0) {s₀ : ℕ} (nonempty : 1 ≤ s₀) :
    (∃ H, jointRule p (fun _ ↦ True) ρ B H s₀) ↔ B < limit p N := by
  constructor
  · rintro ⟨H,joint⟩
    have h := (at_fixed_order ρ B H).1 ((joint_iff_scalar nonempty).1 joint)
    exact h.trans (threshold_lt_limit (candidates p ρ H) (fun n hn ↦ (start n).1 (mem_filter.1 hn).2))
  · intro below
    obtain ⟨L,small⟩ := (exists_window N).2 below
    have cover : window N L ⊆ candidates p ρ (N+L) := fun n hn ↦
      mem_filter.2 ⟨mem_range.2 (window_mem.1 hn).2,(start n).2 (window_mem.1 hn).1⟩
    have total : threshold p (window N L) 0 ≤ threshold p (candidates p ρ (N+L)) 0 :=
      sum_le_sum_of_subset_of_nonneg cover (fun _ _ _ ↦ zero_le)
    exact ⟨N+L,lift_coordinates ((at_fixed_order ρ B _).2 (small.trans_le total)) s₀⟩

/-- When no variables are allowed, all evaluations are the original evaluations. -/
theorem no_coordinates (ρ : ℚ≥0) (B : ℝ≥0) : jointRule p (fun _ ↦ True) ρ B 0 0 := by
  intro σ ι _ _ P x card _ _ _
  have : IsEmpty σ := Fintype.card_eq_zero_iff.1 (Nat.eq_zero_of_le_zero card)
  refine ⟨fun j ↦ isEmptyElim j,fun j ↦ isEmptyElim j,fun j ↦ isEmptyElim j,fun i ↦ ?_⟩
  exact le_of_eq (congrArg (fun y ↦ ellVal (MvPolynomial.eval y (P i)).val) (Subsingleton.elim _ _))

end Hearthline.UniformEndpoint
