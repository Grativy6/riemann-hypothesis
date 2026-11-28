import RootIdeal
import OneBound

namespace New.Selmer.DatumAudit.BoundaryExamples

/-- Linked coordinates can cancel even though each coordinate violates its own root equation.
The input group is additive modulo 17. Both coordinate characters record the same exponent. -/
theorem duplicated_coordinate :
    (∀ t : ZMod 17, (2 : ZMod 17)^t.val * 9^t.val = 1) ∧
    ((2 : ZMod 17)^17 - 1 ≠ 0) ∧ ((9 : ZMod 17)^17 - 1 ≠ 0) ∧
    (∀ g h : ZMod 17, g+h = g + ((2 : ZMod 17)^g.val * 9^g.val)*h) ∧
    (1 : ZMod 17) ≠ 0 := by
  have trivial (t : ZMod 17) : (2 : ZMod 17)^t.val * 9^t.val = 1 := by
    rw [← mul_pow,show (2 : ZMod 17)*9 = 1 by decide,one_pow]
  exact ⟨trivial,by decide,by decide,fun g h ↦ by rw [trivial,one_mul],by decide⟩

/-- At modulus one every exponent representative is zero, including the representative of
one. With coordinate value two the putative first root equation still fails. -/
theorem trivial_modulus :
    (∀ t : ZMod 1, (2 : ℤ)^t.val = 1) ∧ (2 : ℤ)^1-1 ≠ 0 := by
  constructor
  · intro t
    have he : t = 0 := Subsingleton.elim _ _
    simp [he]
  · decide

open Module
variable {p : ℕ} [ThePrime p] {O : CoeffRing p} {E n σ : Type}
  [Field E] [EmbeddedNumberField E] [Fintype n] [DecidableEq n] [Fintype σ] {N : ℕ}

/-- At precision zero the quotient by p⁰ is zero for every input. This is why the
reverse implication in the universal criterion is stated with positive precision. -/
theorem precision_zero (lam : σ → Gal(Ω/E) →* Multiplicative (ZMod (p^N)))
    (ρ : Gal(Ω/E) →* Matrix n n O.val) (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n O.val)) :
    BoundsSelmer p 0 lam ρ S L 1 := by
  intro A _ _ _ e x
  let : Subsingleton (QuotSpan ((p : A)^0)) :=
    Ideal.Quotient.subsingleton_iff.2 (Ideal.span_singleton_eq_top.2 (by simp))
  exact (Module.length_eq_zero (M := selmerAtPoint p 0 lam ρ S L e x)).trans_le zero_le

end New.Selmer.DatumAudit.BoundaryExamples
