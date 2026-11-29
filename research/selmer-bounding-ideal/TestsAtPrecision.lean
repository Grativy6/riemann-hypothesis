import ConcreteTester
import OriginCoefficients

noncomputable section

namespace New.Selmer.CriticalDepth

open Module IsDiscreteValuationRing MvPolynomial

/-- At the actual quadratic coefficient ring, a single point in the cubic extension
tests the project's bound once the arithmetic length is known at every point. -/
theorem bound_at_cubic_point {E n : Type} [Field E] [EmbeddedNumberField E]
    [Fintype n] [DecidableEq n] {q : ℕ} (M : ℕ)
    (lam : Fin 2 → Gal(Ω/E) →* Multiplicative (ZMod q)) (ρ : Gal(Ω/E) →* Matrix n n SourceRing)
    (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n SourceRing)) (P : Plane SourceRing)
    (model : ∀ (A : Type) [CommRing A] [DVR A] [CharZero A] (e : SourceRing →+* A) (x : Fin 2 → A),
      length A (selmerAtPoint 17 M lam ρ S L e x) =
        2 * min (addVal A (e ((17 : SourceRing)^min M 2))) (min (addVal A (x 0)) (addVal A (x 1)))) :
    let b := (17 : SourceRing)^min M 2
    let e := algebraMap SourceRing ProbeRing
    BoundsSelmer 17 M lam ρ S L P ↔ (e b)^2 ∣ eval₂ e ![e b*probe,e b*probe^2] P := by
  have nz : (17 : SourceRing)^min M 2 ≠ 0 := pow_ne_zero _ (by norm_num)
  exact (bounds_iff_three 17 M lam ρ S L nz P model).trans (concrete_one_point nz P)

end New.Selmer.CriticalDepth
