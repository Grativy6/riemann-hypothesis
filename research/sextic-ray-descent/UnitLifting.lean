import FiveTests

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.UnitTest

/-- If S generates a commutative group modulo seventeenth powers, then testing S
suffices for every homomorphism into a group killed by a bounded power of 17. -/
theorem test_at_all_levels {U C : Type*} [CommGroup U] [CommGroup C]
    {ι : Type*} (u : ι → U) (cover : ∀ x : U, ∃ l ∈ Subgroup.closure (Set.range u),
      ∃ y : U, x = l * y ^ 17)
    (n : ℕ) (f : U →* C) (killed : ∀ x : U, f x ^ (17 ^ n) = 1)
    (tests : ∀ i, f (u i) = 1) : ∀ x, f x = 1 := by
  have trivial : Subgroup.closure (Set.range u) ≤ f.ker := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    exact tests i
  have lift (m : ℕ) (x : U) : ∃ y : U, f x = f y ^ (17 ^ m) := by
    induction m generalizing x with
    | zero => exact ⟨x, by simp⟩
    | succ k ih =>
      obtain ⟨l, hl, z, rfl⟩ := cover x
      obtain ⟨y, hy⟩ := ih z
      refine ⟨y, ?_⟩
      rw [map_mul, show f l = 1 from trivial hl, one_mul, map_pow, hy, ← pow_mul, pow_succ]
  intro x
  obtain ⟨y, hy⟩ := lift n x
  exact hy.trans (killed y)

end New.Selmer.ClassTransfer.Sextic.UnitTest
