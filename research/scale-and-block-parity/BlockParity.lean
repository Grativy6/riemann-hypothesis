import Mathlib.Algebra.BigOperators.ModEq
import New.UpperBound.Objects.InsertBlock

/-! When parity-mismatched block lengths cancel in the actual centre-system definitions. -/

namespace Hearthline.BlockParity

open Finset

variable {ι : Type}

/-- Chosen centres whose lengths have parity opposite to the length of the stem. -/
def mismatches (X : New.CentreSystem ι) (B : Finset ι) : Finset ι :=
  B.filter fun c ↦ X.length c % 2 ≠ #X.stem % 2

/-- Each mismatched block contributes one extra unit modulo two. -/
theorem rank_residue (X : New.CentreSystem ι) (B : Finset ι) :
    X.rank B ≡ #X.stem + #B * #X.stem + #(mismatches X B) [MOD 2] := by
  classical
  have term (c : ι) : X.length c ≡ #X.stem +
      (if X.length c % 2 ≠ #X.stem % 2 then 1 else 0) [MOD 2] := by
    unfold Nat.ModEq
    split_ifs <;> omega
  have h := Nat.ModEq.sum (s := B) fun c _ ↦ term c
  simpa only [New.CentreSystem.rank, mismatches, Finset.sum_add_distrib, sum_const, nsmul_eq_mul,
    sum_boole, Nat.cast_id, add_assoc] using
    Nat.ModEq.add_left (#X.stem) h

/-- For one chosen set of centres the prescribed lowering gives the right parity exactly
when the count of mismatches is even. -/
theorem lowering_correct_iff (X : New.CentreSystem ι) (B : Finset ι) :
    ((X.rank B : ℤ) % 2 = (#X.stem : ℤ) % 2 - X.lowering B) ↔ Even #(mismatches X B) := by
  have h := rank_residue X B
  change X.rank B % 2 = (#X.stem + #B * #X.stem + #(mismatches X B)) % 2 at h
  have hm := Nat.mul_mod (#B) (#X.stem) 2
  grind [New.CentreSystem.lowering]

/-- If every subset must work, the singleton choices force each individual length to match. -/
theorem all_subsets_iff (X : New.CentreSystem ι) (C : Finset ι) :
    (∀ B ⊆ C, (X.rank B : ℤ) % 2 = (#X.stem : ℤ) % 2 - X.lowering B) ↔
      ∀ c ∈ C, X.length c % 2 = #X.stem % 2 := by
  classical
  constructor
  · intro all c hc
    have one := (lowering_correct_iff X {c}).1 (all {c} (singleton_subset_iff.mpr hc))
    by_contra h
    have hm : mismatches X {c} = {c} := filter_eq_self.mpr fun i hi ↦ (mem_singleton.mp hi) ▸ h
    simp [hm] at one
  · intro all B hB
    apply (lowering_correct_iff X B).2
    have h : mismatches X B = ∅ := filter_eq_empty_iff.mpr fun c hc ↦ not_not.mpr (all c (hB hc))
    simp [h]

/-- A two-centre test observes whether their two lengths have equal parity. -/
theorem pair_correct_iff [DecidableEq ι] (X : New.CentreSystem ι) {i j : ι} (hij : i ≠ j) :
    ((X.rank {i,j} : ℤ) % 2 = (#X.stem : ℤ) % 2 - X.lowering {i,j}) ↔
      X.length i % 2 = X.length j % 2 := by
  rw [lowering_correct_iff]
  by_cases hi : X.length i % 2 = #X.stem % 2 <;>
    by_cases hj : X.length j % 2 = #X.stem % 2 <;>
    simp [mismatches, filter_insert, filter_singleton, hi, hj, hij] <;> omega

/-- An anchored singleton and the pairs through it test every subset of C. -/
theorem anchored_tests_iff [DecidableEq ι] (X : New.CentreSystem ι) (C : Finset ι)
    {o : ι} (ho : o ∈ C) :
    (((X.rank {o} : ℤ) % 2 = (#X.stem : ℤ) % 2 - X.lowering {o}) ∧
      ∀ i ∈ C, o ≠ i → (X.rank {o,i} : ℤ) % 2 = (#X.stem : ℤ) % 2 - X.lowering {o,i}) ↔
    ∀ B ⊆ C, (X.rank B : ℤ) % 2 = (#X.stem : ℤ) % 2 - X.lowering B := by
  constructor
  · rintro ⟨single, pairs⟩
    have anchor : X.length o % 2 = #X.stem % 2 := by
      apply (all_subsets_iff X {o}).1 _ o (mem_singleton_self o)
      intro B hB
      rcases subset_singleton_iff.mp hB with rfl | rfl
      · simp [New.CentreSystem.rank, New.CentreSystem.lowering]
      · exact single
    apply (all_subsets_iff X C).2
    intro i hi
    by_cases h : o = i
    · simpa [← h] using anchor
    · exact ((pair_correct_iff X h).1 (pairs i hi h)).symm.trans anchor
  · intro all
    exact ⟨all _ (singleton_subset_iff.mpr ho), fun i hi _ ↦
      all _ (insert_subset ho (singleton_subset_iff.mpr hi))⟩

end Hearthline.BlockParity
