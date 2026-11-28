import LocalReading
import TwoPrimeDetector
import ReadoutFrame
import ScalarDefect

noncomputable section

namespace New.Selmer.LengthAudit

open Finset Module Submodule IsDiscreteValuationRing IsLocalRing MvPolynomial Matrix.Module
open scoped Classical

private local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The two linear readings at the next layer can be compared even if the scalar
character exists only in the quotient, with no character lift to A. -/
theorem cancel_first_layer {A : Type} [CommRing A] [DVR A] {π : A}
    (hπ : Irreducible π) (d : ℕ) (F I : A) (t q : QuotSpan (π^(d+1)))
    (h : (π^d*F) • t = (π^d*I) • q) :
    F • firstReading hπ d t = I • firstReading hπ d q := by
  have kill : π^d • (F • t - I • q) = 0 := by rw [smul_sub,← mul_smul,← mul_smul,sub_eq_zero];exact h
  have first := (kill_iff_first_zero hπ d _).1 kill
  simpa only [map_sub,map_smul,sub_eq_zero] using first

/-- Positive-depth increments in the quotient at d+1 square to zero. Since 289 kills
this quotient at precision two, every evaluated coordinate there is a genuine 289th root. -/
theorem next_root {A : Type} [CommRing A] {π x : A} (d : ℕ) (positive : 0<d)
    (small : π^d ∣ x) (level : π^(d+1) ∣ (289:A)) :
    (1 + Ideal.Quotient.mk (Ideal.span {π^(d+1)}) x)^289=1 := by
  let e := Ideal.Quotient.mk (Ideal.span {π^(d+1)})
  have zero : (289 : QuotSpan (π^(d+1)))=0 := by
    simpa only [map_ofNat] using (Ideal.Quotient.eq_zero_iff_dvd _ _).2 level
  have nilp : (e x)^2=0 := by
    rw [← map_pow]
    apply (Ideal.Quotient.eq_zero_iff_dvd _ _).2
    obtain ⟨t,eq⟩ := small
    rw [eq,mul_pow,← pow_mul]
    exact (pow_dvd_pow π (by omega : d+1≤d*2)).trans (dvd_mul_right _ _)
  change (1 + e x)^289=1
  rw [pow_of_square_zero (a := 1+e x) (by simpa using nilp)]
  simp [zero]

/-- For arbitrary positive-depth point coordinates the *projected evaluated weight*
agrees with the honest character built from the roots at depth d+1. -/
theorem next_character {A G σ : Type} [CommRing A] [Group G] [Fintype σ] {π : A}
    (d : ℕ) (positive : 0<d) (lam : σ → G →* Multiplicative (ZMod 289)) (x : σ → A)
    (small : ∀ j, π^d ∣ x j) (level : π^(d+1) ∣ (289 : A)) :
    let e := Ideal.Quotient.mk (Ideal.span {π^(d+1)})
    ∃ h : ∀ j, (1+e (x j))^289=1, ∀ g,
      e (eval x (universalChar lam g)) = pointChar lam (fun j ↦ 1+e (x j)) h g := by
  dsimp only
  refine ⟨fun j ↦ next_root d positive (small j) level,fun g ↦ ?_⟩
  simp [eval_universalChar,pointChar_apply]

/-- The cyclic exponent wrap at an independent coordinate is a unit obstruction when
its increment has nonzero 17-residue. This applies directly to the evaluated Selmer
module, including a nonmultiplicative weight. -/
theorem off_origin_zero {O A E n σ : Type} [CommRing O] [CommRing A] [DVR A]
    [CharP (ResidueField A) 17] [Field E] [EmbeddedNumberField E]
    [Fintype n] [DecidableEq n] [Fintype σ]
    (M : ℕ) (lam : σ → Gal(Ω/E) →* Multiplicative (ZMod 289)) (ρ : Gal(Ω/E) →* Matrix n n O)
    (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n O)) (e : O →+* A) (x : σ → A)
    (i : σ) (unit : IsUnit (x i)) {g : Gal(Ω/E)}
    (indep : ∀ j, (lam j g).toAdd = if j=i then 1 else 0) :
    selmerAtPoint 17 M lam ρ S L e x = ⊥ := by
  have nr := (residue_ne_zero_iff_isUnit _).2 unit
  have hu : IsUnit ((1+x i)^289-1) := by
    apply (residue_ne_zero_iff_isUnit _).1
    rw [map_sub,map_pow,map_add,map_one,show 289=17^2 by decide,add_pow_char_pow]
    simpa only [one_pow,add_sub_cancel_left] using pow_ne_zero (17^2) nr
  apply eq_bot_iff.2
  intro c hc
  change c=0
  funext t k
  have killed := DatumAudit.root_defect_annihilates lam x e ρ (by decide) i indep
    (mem_selmerModule_iff.1 hc).1 t
  exact congrFun (hu.smul_eq_zero.1 killed) k

/-- Every term of the integer readout is divisible by t² when t divides the two
increments and 17². This suffices for the bound over arbitrary DVRs at precision two. -/
theorem square_divides_readout {A : Type} [CommRing A] {t x y : A} (h₀ : t ∣ (17:A)^2)
    (hx : t ∣ x) (hy : t ∣ y) : t^2 ∣ readout x y := by
  obtain ⟨u,hu⟩ := h₀
  obtain ⟨r,rfl⟩ := hx
  obtain ⟨s,rfl⟩ := hy
  refine ⟨u^2+FrobeniusRows.quadratic r s,?_⟩
  unfold readout FrobeniusRows.quadratic
  linear_combination ((17:A)^2+t*u)*hu

/-- Apply the finite point-length calculation to the project's all-points predicate.
The input is the common depth controlling the finite module, with no valuation
hypothesis on the polynomial. -/
theorem boundsSelmer_from_common_depth {O E n σ : Type} [CommRing O]
    [Field E] [EmbeddedNumberField E] [Fintype n] [DecidableEq n] [Fintype σ]
    (M : ℕ) (lam : σ → Gal(Ω/E) →* Multiplicative (ZMod 289)) (ρ : Gal(Ω/E) →* Matrix n n O)
    (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n O)) (v w : σ)
    (depth : ∀ (A : Type) [CommRing A] [DVR A] [CharZero A] (e : O →+* A) (x : σ → A),
      ∃ t : A, t ∣ (17:A)^2 ∧ t ∣ x v ∧ t ∣ x w ∧
        length A (selmerAtPoint 17 M lam ρ S L e x) ≤ 2*addVal A t) :
    BoundsSelmer 17 M lam ρ S L (readout (X v) (X w)) := by
  intro A _ _ _ e x
  obtain ⟨t,ht,hv,hw,cost⟩ := depth A e x
  have val := (addVal_le_iff_dvd (R := A)).2 (square_divides_readout ht hv hw)
  rw [addVal_pow,nsmul_eq_mul] at val
  apply (cost.trans val).trans_eq
  congr 1
  simp [readout,FrobeniusRows.quadratic]

end New.Selmer.LengthAudit
