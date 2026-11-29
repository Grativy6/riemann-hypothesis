import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic

noncomputable section

namespace New.Selmer.CriticalDepth

open MvPolynomial

abbrev Plane (R : Type*) [CommRing R] := MvPolynomial (Fin 2) R

variable {R : Type*} [CommRing R]

def jet (c a b : R) (r s t : Plane R) : Plane R :=
  C c + C a * X 0 + C b * X 1 + X 0^2*r + X 0*X 1*s + X 1^2*t

/-- Keep the constant and linear terms and exhibit the quadratic remainder. -/
theorem expand_plane (P : Plane R) : ∃ c a b r s t, P = jet c a b r s t := by
  induction P using MvPolynomial.induction_on with
  | C x => exact ⟨x,0,0,0,0,0,by simp [jet]⟩
  | add f g hf hg =>
    obtain ⟨c,a,b,r,s,t,rfl⟩ := hf
    obtain ⟨c',a',b',r',s',t',rfl⟩ := hg
    refine ⟨c+c',a+a',b+b',r+r',s+s',t+t',?_⟩
    simp only [jet,map_add]
    ring
  | mul_X f i hf =>
    obtain ⟨c,a,b,r,s,t,rfl⟩ := hf
    obtain rfl | rfl : i=0 ∨ i=1 := by fin_cases i <;> decide
    · refine ⟨0,c,0,C a+r*X 0,C b+s*X 0,t*X 0,?_⟩
      simp only [jet,map_zero,zero_mul,zero_add,add_zero]
      ring
    · refine ⟨0,0,c,r*X 1,C a+s*X 1,C b+t*X 1,?_⟩
      simp only [jet,map_zero,zero_mul,zero_add,add_zero]
      ring

def threeReadings (q : R) (P : Plane R) : Prop :=
  q^2 ∣ eval ![0,0] P ∧ q^2 ∣ eval ![q,0] P ∧ q^2 ∣ eval ![0,q] P

def scaledJet (q c a b : R) (r s t : Plane R) := jet (q^2*c) (q*a) (q*b) r s t

private theorem linear_dvd [IsDomain R] {q c a v : R} (hq : q≠0) (hc : q^2 ∣ c)
    (h : q^2 ∣ c+a*q+q^2*v) : q ∣ a := by
  have cut := dvd_sub h (dvd_add hc (dvd_mul_right (q^2) v))
  have mid : q*q ∣ q*a := by
    rw [← pow_two]
    convert cut using 1
    ring
  exact (mul_dvd_mul_iff_left hq).1 mid

/-- Three ordinary values force exactly the constant and two linear divisibilities. -/
theorem scaled_of_three [IsDomain R] {q : R} (hq : q≠0) (P : Plane R) (h : threeReadings q P) :
    ∃ c a b r s t, P = scaledJet q c a b r s t := by
  obtain ⟨c,a,b,r,s,t,rfl⟩ := expand_plane P
  have hc : q^2 ∣ c := by simpa [jet] using h.1
  have h₁ : q^2 ∣ c+a*q+q^2*(eval ![q,0] r) := by simpa [jet] using h.2.1
  have h₂ : q^2 ∣ c+b*q+q^2*(eval ![0,q] t) := by simpa [jet] using h.2.2
  obtain ⟨a',ea⟩ := linear_dvd hq hc h₁
  obtain ⟨b',eb⟩ := linear_dvd hq hc h₂
  obtain ⟨c',ec⟩ := hc
  exact ⟨c',a',b',r,s,t,by rw [ec,ea,eb];rfl⟩

/-- Every common divisor of the base modulus and the two coordinates occurs twice in
the evaluated polynomial. The coefficient change may be any ring homomorphism. -/
theorem dvd_eval_of_three [IsDomain R] {q : R} (hq : q≠0) (P : Plane R) (h : threeReadings q P)
    {A : Type*} [CommRing A] (e : R →+* A) (x : Fin 2 → A) (d : A)
    (h₀ : d ∣ e q) (h₁ : d ∣ x 0) (h₂ : d ∣ x 1) : d^2 ∣ eval₂ e x P := by
  obtain ⟨c,a,b,r,s,t,rfl⟩ := scaled_of_three hq P h
  obtain ⟨u,hu⟩ := h₀
  obtain ⟨v,hv⟩ := h₁
  obtain ⟨w,hw⟩ := h₂
  refine ⟨u^2*e c + u*e a*v + u*e b*w + v^2*eval₂ e x r + v*w*eval₂ e x s + w^2*eval₂ e x t,?_⟩
  simp only [scaledJet,jet,eval₂_add,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X,map_mul,map_pow,hu,hv,hw]
  ring

def boundGenerators (q : R) : Ideal (Plane R) := Ideal.span {C q, X 0, X 1}

private theorem eval_generator_mem {A : Type*} [CommRing A] (e : R →+* A) (x : Fin 2 → A) (d q : R)
    (h₀ : e d ∣ e q) (h₁ : e d ∣ x 0) (h₂ : e d ∣ x 1) :
    (boundGenerators q).map (eval₂Hom e x) ≤ Ideal.span {e d} := by
  rw [Ideal.map_le_iff_le_comap, boundGenerators, Ideal.span_le]
  rintro _ (h | h | h)
  · subst_vars
    simpa [Ideal.mem_span_singleton] using h₀
  · subst_vars
    simpa [Ideal.mem_span_singleton] using h₁
  · obtain rfl := Set.mem_singleton_iff.1 h
    simpa [Ideal.mem_span_singleton] using h₂

/-- The exact ideal of polynomials passing the three readings is the square of (q,X,Y). -/
theorem three_iff_ideal [IsDomain R] {q : R} (hq : q≠0) (P : Plane R) :
    threeReadings q P ↔ P ∈ (boundGenerators q)^2 := by
  let I := boundGenerators q
  have hc : C q ∈ I := Ideal.subset_span (by simp)
  have hx : X 0 ∈ I := Ideal.subset_span (by simp)
  have hy : X 1 ∈ I := Ideal.subset_span (by simp)
  constructor
  · intro good
    obtain ⟨c,a,b,r,s,t,rfl⟩ := scaled_of_three hq P good
    have term {x y : Plane R} (px : x ∈ I) (py : y ∈ I) (u : Plane R) : x*y*u ∈ I^2 := by
      rw [pow_two];exact (I*I).mul_mem_right _ (Ideal.mul_mem_mul px py)
    have sum := (I^2).add_mem ((I^2).add_mem ((I^2).add_mem ((I^2).add_mem
      ((I^2).add_mem (term hc hc (C c)) (term hc hx (C a))) (term hc hy (C b))) (term hx hx r))
      (term hx hy s)) (term hy hy t)
    change scaledJet q c a b r s t ∈ I^2
    convert sum using 1
    simp only [scaledJet,jet,map_mul,map_pow]
    ring
  · intro h
    have atPoint (x : Fin 2 → R) (h₀ : q ∣ x 0) (h₁ : q ∣ x 1) : q^2 ∣ eval x P := by
      have sub := eval_generator_mem (RingHom.id R) x q q dvd_rfl h₀ h₁
      have lim := pow_le_pow_left' sub 2
      have mem := Ideal.mem_map_of_mem (eval₂Hom (RingHom.id R) x) h
      rw [Ideal.map_pow] at mem
      have hit := lim mem
      simpa [Ideal.span_singleton_pow,Ideal.mem_span_singleton] using hit
    exact ⟨atPoint _ (by simp) (by simp),atPoint _ (by simp) (by simp),atPoint _ (by simp) (by simp)⟩

end New.Selmer.CriticalDepth
