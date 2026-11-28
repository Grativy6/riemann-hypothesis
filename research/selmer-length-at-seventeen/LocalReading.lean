import FirstVariation
import ExactDepth

noncomputable section

namespace New.Selmer.LengthAudit

open Filter IsLocalRing Matrix.Module

variable {A E : Type} [CommRing A] [DVR A] [Field E] [EmbeddedNumberField E]

/-- Divide the first-order commutation equation by the common uniformizer power and
read the residue. Both inertia and Frobenius may move at that same depth. -/
theorem residue_determinant {π : A} (hπ : Irreducible π) (d : ℕ) (positive : 0<d)
    (m : ℕ) (odd : Odd m) (dead : (m : QuotSpan (π^(d+1)))=0) (χ : Gal(Ω/E) →* A) (lcχ : IsLocallyConstant χ)
    {v : FinPlace E} {P : ClosurePlace} (hP : IsPlaceOver P v) (away : P.valuation m=1)
    (inert : ∀ g ∈ inertiaGroup Gal(Ω/E) P, π^d ∣ χ g-1) (qone : v.q ≡ 1 [MOD m])
    {φ : Gal(Ω/E)} (fr : IsFrob P v.q φ) (s : inertiaGroup Gal(Ω/E) P)
    {F I : A} (hF : χ φ-1 = π^d*F) (hI : χ s-1 = π^d*I)
    {c : Gal(Ω/E) → Unit → QuotSpan (π^(d+1))} (hc : ∀ g h, c (g*h) = c g + scalarLine χ g • c h)
    (lc : IsLocallyConstant c) (i : Unit) :
    F • firstReading hπ d (c s i) = I • firstReading hπ d (c φ i) := by
  let e := Ideal.Quotient.mk (Ideal.span {π^(d+1)})
  let ψ := e.toMonoidHom.comp χ
  have co (g h) : c (g*h) = c g + scalarLine ψ g • c h := by
    rw [hc,scalarLine_apply,scalarLine_apply]
    rfl
  have sq (g : Gal(Ω/E)) (hg : g ∈ inertiaGroup Gal(Ω/E) P) : (ψ g-1)^2=0 := by
    change (e (χ g) - 1)^2 = 0
    rw [← map_one e,← map_sub,← map_pow]
    apply (Ideal.Quotient.eq_zero_iff_dvd _ _).2
    obtain ⟨t,eq⟩ := inert g hg
    rw [eq,mul_pow,← pow_mul]
    exact (pow_dvd_pow π (by omega : d+1 ≤ d*2)).trans (dvd_mul_right _ _)
  have pairing := tame_first_order_of_odd m odd dead ψ (lcχ.comp e) co lc hP away sq qone fr s i
  change (e (χ φ)-1)*c s i=(e (χ s)-1)*c φ i at pairing
  have prod : (χ φ-1) • c s i = (χ s-1) • c φ i := by
    change e (χ φ-1) * c s i = e (χ s-1) * c φ i
    simpa only [map_sub,map_one] using pairing
  have killed : π^d • (F • c s i - I • c φ i) = 0 := by
    rw [smul_sub,← mul_smul,← mul_smul,← hF,← hI,sub_eq_zero]
    exact prod
  have reduced := (kill_iff_first_zero hπ d _).1 killed
  rw [map_sub,map_smul,map_smul,sub_eq_zero] at reduced
  exact reduced

end New.Selmer.LengthAudit
