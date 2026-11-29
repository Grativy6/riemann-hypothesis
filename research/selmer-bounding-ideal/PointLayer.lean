import CardinalityLayer
import FourReadings
import New.Congruences.Selmer.Untied

noncomputable section

namespace New.Selmer.CriticalDepth

open Finset IsDiscreteValuationRing IsLocalRing MvPolynomial
open New.Selmer.LengthAudit
open scoped Classical

section Ring
variable {R : Type} [CommRing R]

/-- At the first quotient above the common depth the increments are square-zero and
are killed by 17. There is no requirement that 289 vanish in this quotient. -/
theorem increment_relations {π x : R} (h : ℕ) (pos : 0<h) (small : π^h ∣ x) (prime : π ∣ (17:R)) :
    let f := Ideal.Quotient.mk (Ideal.span {π^(h+1)})
    (f x)^2=0 ∧ 17*f x=0 := by
  obtain ⟨u,hu⟩ := small
  dsimp only
  constructor
  · rw [← map_pow,Ideal.Quotient.eq_zero_iff_dvd,hu,mul_pow,← pow_mul]
    exact (pow_dvd_pow π (by omega : h+1≤h*2)).trans (dvd_mul_right _ _)
  · rw [← show Ideal.Quotient.mk (Ideal.span {π^(h+1)}) (17:R)=17 by rw [map_ofNat],
      ← map_mul,Ideal.Quotient.eq_zero_iff_dvd,pow_succ']
    exact mul_dvd_mul prime ⟨u,hu⟩

/-- Even a nonmultiplicative point weight becomes a genuine root character on the needed
next layer. At the critical depth the coefficient quotient itself can still see 289. -/
theorem honest_next {G σ : Type} [Group G] [Fintype σ] {π : R} (h : ℕ) (pos : 0<h)
    (lam : σ → G →* Multiplicative (ZMod 289)) (x : σ → R) (small : ∀ j, π^h ∣ x j)
    (prime : π ∣ (17:R)) :
    let f := Ideal.Quotient.mk (Ideal.span {π^(h+1)})
    ∃ roots : ∀ j, (1+f (x j))^289=1, ∀ g,
      f (eval x (universalChar lam g)) = pointChar lam (fun j ↦ 1+f (x j)) roots g := by
  dsimp only
  refine ⟨fun j ↦ ?_, fun g ↦ by simp [eval_universalChar,pointChar_apply]⟩
  obtain ⟨sq,dead⟩ := increment_relations h pos (small j) prime
  rw [pow_of_square_zero (a := 1+Ideal.Quotient.mk _ (x j)) (by simpa using sq)]
  push_cast
  linear_combination 17*dead

/-- When the two coordinates have common depth h, read both exponents at first order. -/
theorem exponent_pair {π x y : R} (h : ℕ) (pos : 0<h) (hx : π^h ∣ x) (hy : π^h ∣ y)
    (prime : π ∣ (17:R)) (i j : ℕ) :
    let f := Ideal.Quotient.mk (Ideal.span {π^(h+1)})
    (1+f x)^i*(1+f y)^j = 1+i*f x+j*f y := by
  dsimp only
  let f := Ideal.Quotient.mk (Ideal.span {π^(h+1)})
  obtain ⟨sx,-⟩ := increment_relations h pos hx prime
  obtain ⟨sy,-⟩ := increment_relations h pos hy prime
  have mix : f x*f y=0 := by
    rw [← map_mul,Ideal.Quotient.eq_zero_iff_dvd]
    have sub := mul_dvd_mul hx hy
    rw [← pow_add] at sub
    exact (pow_dvd_pow π (by omega : h+1 ≤ h+h)).trans sub
  rw [pow_of_square_zero (a := 1+f x) (by simpa using sx),pow_of_square_zero (a := 1+f y) (by simpa using sy)]
  simp only [add_sub_cancel_left]
  linear_combination ((i:QuotSpan (π^(h+1)))*(j:QuotSpan (π^(h+1))))*mix

end Ring

/-- Divide the unshortened Frobenius equation by the common power of π and read its
residue. The term k*S comes from q−1 = 289*k and 289 = π^h*S. -/
theorem read_norm_term {A : Type} [CommRing A] [DVR A] {π : A} (hπ : Irreducible π)
    (h k : ℕ) (F I S : A) (cap : (289:A)=π^h*S)
    (φ γ t v : QuotSpan (π^(h+1)))
    (fr : φ-1=Ideal.Quotient.mk _ (π^h*F)) (ir : γ-1=Ideal.Quotient.mk _ (π^h*I))
    (eq : (φ-(1+289*k:ℕ))*t=(γ-1)*v) :
    (F-k*S) • firstReading hπ h t=I • firstReading hπ h v := by
  let e := Ideal.Quotient.mk (Ideal.span {π^(h+1)})
  have cor : φ-(1+289*k:ℕ)=e (π^h*(F-k*S)) := by
    unfold e
    push_cast
    rw [mul_sub,map_sub,← fr,show π^h*((k:A)*S)=((k:A)*289) by rw [cap];ring,map_mul,map_natCast,map_ofNat]
    ring
  have killed : π^h • ((F-k*S) • t - I • v)=0 := by
    rw [smul_sub,← mul_smul,← mul_smul,sub_eq_zero]
    change e (π^h*(F-k*S))*t=e (π^h*I)*v
    rw [← cor,← ir]
    exact eq
  have reduced := (kill_iff_first_zero hπ h _).1 killed
  simpa only [map_sub,map_smul,sub_eq_zero] using reduced

end New.Selmer.CriticalDepth
