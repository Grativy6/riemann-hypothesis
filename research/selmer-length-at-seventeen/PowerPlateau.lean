import New.Congruences.Selmer.Line

noncomputable section

namespace New.Selmer.LengthAudit

open Module Submodule IsDiscreteValuationRing

variable {A : Type} [CommRing A] [DVR A] {V : Type} [AddCommGroup V] [Module A V]

/-- If the next power kills no new elements in a torsion module over a DVR, every element is
already killed at the earlier power. Multiplying by a uniformizer brings any later element
back one step at a time. -/
theorem all_killed_of_one_step {π : A} (hπ : Irreducible π) (d : ℕ)
    (tors : ∀ z : V, ∃ t : A, t ≠ 0 ∧ t • z = 0)
    (step : ∀ z : V, π^(d+1) • z = 0 → π^d • z = 0) (z : V) : π^d • z = 0 := by
  have back (x : V) (hx : π^d • (π • x) = 0) : π^d • x = 0 :=
    step x (by simpa [pow_succ,mul_smul] using hx)
  have descend (n : ℕ) (x : V) : π^d • (π^n • x) = 0 → π^d • x = 0 := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      intro h
      exact back x (ih (π • x) (by simpa [pow_succ,mul_smul] using h))
  obtain ⟨a,ha,hz⟩ := tors z
  obtain ⟨n,u,rfl⟩ := eq_unit_mul_pow_irreducible ha hπ
  rw [mul_smul,u.isUnit.smul_eq_zero] at hz
  exact descend n z (by rw [hz,smul_zero])

variable {E n : Type} [Field E] [EmbeddedNumberField E] [Fintype n] [DecidableEq n]
  (ρ : Gal(Ω/E) → Matrix n n A) (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n A))

/-- It suffices to test the coefficient quotient at the next uniformizer power. The
coefficient maps preserve and reflect the actual Selmer conditions at the fixed support. -/
theorem torsion_top_of_next_quotient {π : A} (hπ : Irreducible π) (d : ℕ)
    (next : ∀ c ∈ selmerModule ρ S L (QuotSpan (π^(d+1))), π^d • c = 0) :
    torsionBy A (selmerModule ρ S L (DivisibleQuot A)) (π^d) = ⊤ := by
  apply Submodule.eq_top_iff'.2
  intro z
  apply (mem_torsionBy_iff _ _).2
  apply all_killed_of_one_step hπ d (exists_smul_eq_zero_of_mem_selmerModule ρ S L) _ z
  intro y hy
  have hne := pow_ne_zero (d+1) hπ.ne_zero
  let f := selmerModuleMapOfInjective ρ S L (divQuot_injective hne)
  have in_range : y ∈ f.range := by
    rw [show f.range = torsionBy A _ (π^(d+1)) from
      range_selmerModuleMapOfInjective ρ S L (divQuot_injective hne) (fun _ hh ↦ exists_divQuot_eq hne hh)]
    exact (mem_torsionBy_iff _ _).2 hy
  obtain ⟨v,rfl⟩ := in_range
  have hz : π^d • v = 0 := Subtype.ext (next v v.property)
  rw [← map_smul,hz,map_zero]

theorem length_eq_of_next_quotient {π : A} (hπ : Irreducible π) (d : ℕ)
    (next : ∀ c ∈ selmerModule ρ S L (QuotSpan (π^(d+1))), π^d • c = 0) :
    length A (selmerModule ρ S L (DivisibleQuot A)) =
      length A (selmerModule ρ S L (QuotSpan (π^d))) := by
  rw [← length_torsionBy_selmerModule_divisibleQuot ρ S L (pow_ne_zero d hπ.ne_zero),
    torsion_top_of_next_quotient ρ S L hπ d next,length_top]

end New.Selmer.LengthAudit
