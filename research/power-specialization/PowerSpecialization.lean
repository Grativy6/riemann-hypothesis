/-
Christopher Daniel Pang and Hearthline, 29 November 2026.
An exact kernel criterion for passing polynomial-power information between two coefficient maps.
The proof uses Mathlib's coefficient integrality, lying over, algebraic lifting and preservation
of root multiplicity under injective maps.
-/
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.Algebra.Polynomial.Roots

open Polynomial

namespace HearthlineSpecialization

/-- A map to an algebraically closed field extends across an integral algebra when the
algebra map kills only elements already killed by the given map. -/
theorem exists_extension {R B Ω : Type*} [CommRing R] [CommRing B] [Algebra R B]
    [Algebra.IsIntegral R B] [Field Ω] [IsAlgClosed Ω] (f : R →+* Ω)
    (hker : RingHom.ker (algebraMap R B) ≤ RingHom.ker f) :
    ∃ g : B →+* Ω, g.comp (algebraMap R B) = f := by
  let p := RingHom.ker f
  have : p.IsPrime := RingHom.ker_isPrime f
  obtain ⟨P, -, hP, hover⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p (⊥ : Ideal B)
    (show (⊥ : Ideal B).under R ≤ p from hker)
  let : P.IsPrime := hP
  let : P.LiesOver p := (Ideal.liesOver_iff _ _).mpr hover.symm
  let : Algebra (R ⧸ p) Ω := f.kerLift.toAlgebra
  have : Module.IsTorsionFree (R ⧸ p) Ω :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr f.kerLift_injective
  let lift : (B ⧸ P) →ₐ[R ⧸ p] Ω := IsAlgClosed.lift
  refine ⟨lift.toRingHom.comp (Ideal.Quotient.mk P), ?_⟩
  ext r
  exact lift.commutes (Ideal.Quotient.mk p r)

attribute [local instance] Polynomial.algebra in
/-- Every polynomial that becomes a natural power in A already has a power representation over
the integral closure of the image of R in A. This also covers exponent zero. -/
theorem power_over_integralClosure {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {p : R[X]} {Q : A[X]} {j : ℕ} (h : p.map (algebraMap R A) = Q ^ j) :
    ∃ b : (integralClosure R A)[X], p.map (algebraMap R (integralClosure R A)) = b ^ j := by
  let B := integralClosure R A
  let inc : B →+* A := B.val.toRingHom
  have hinj := Polynomial.map_injective inc (show Function.Injective inc from Subtype.val_injective)
  have comp : inc.comp (algebraMap R B) = algebraMap R A := rfl
  obtain rfl | hj := Nat.eq_zero_or_pos j
  · refine ⟨1, hinj ?_⟩
    rw [pow_zero, Polynomial.map_one, Polynomial.map_map]
    change p.map (algebraMap R A) = 1
    simpa only [pow_zero] using h
  have hQ : IsIntegral R[X] Q := IsIntegral.of_pow hj (h ▸ isIntegral_algebraMap (x := p))
  obtain ⟨b, hb⟩ := Q.mem_lifts.mp <| (Q.lifts_iff_coeff_lifts (f := inc)).mpr
    fun n ↦ ⟨⟨Q.coeff n, hQ.coeff n⟩, rfl⟩
  exact ⟨b, hinj (by rw [Polynomial.map_map, comp, Polynomial.map_pow, hb, h])⟩

/-- A compatible algebraically closed field receives an actual power of polynomials. -/
theorem exists_power_in_closed_field {R A Ω : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Field Ω] [IsAlgClosed Ω] (f : R →+* Ω)
    (hker : RingHom.ker (algebraMap R A) ≤ RingHom.ker f) {p : R[X]} {Q : A[X]} {j : ℕ}
    (h : p.map (algebraMap R A) = Q ^ j) : ∃ V : Ω[X], p.map f = V ^ j := by
  let B := integralClosure R A
  have compatible : RingHom.ker (algebraMap R B) ≤ RingHom.ker f := by
    intro a ha
    have ha' : algebraMap R A a = 0 := congrArg Subtype.val (show algebraMap R B a = 0 from ha)
    exact hker ha'
  obtain ⟨g, hg⟩ := exists_extension (B := B) f compatible
  obtain ⟨b, hb⟩ := power_over_integralClosure h
  exact ⟨b.map g, by rw [← hg, ← Polynomial.map_map, hb, Polynomial.map_pow]⟩

/-- Root multiplicities of powers survive every specialization to a domain that respects the
kernel of the original coefficient map. -/
theorem dvd_specialized_multiplicity {R A S : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing S] [IsDomain S] (f : R →+* S)
    (hker : RingHom.ker (algebraMap R A) ≤ RingHom.ker f) (p : R[X]) (Q : A[X]) (j : ℕ)
    (x : S) (h : p.map (algebraMap R A) = Q ^ j) : j ∣ (p.map f).rootMultiplicity x := by
  classical
  let Ω := AlgebraicClosure (FractionRing S)
  let incl : S →+* Ω := (algebraMap (FractionRing S) Ω).comp (algebraMap S (FractionRing S))
  have hi : Function.Injective incl :=
    (algebraMap (FractionRing S) Ω).injective.comp (IsFractionRing.injective S _)
  have compatible : RingHom.ker (algebraMap R A) ≤ RingHom.ker (incl.comp f) :=
    fun a ha ↦ show incl (f a) = 0 by rw [show f a = 0 from hker ha, map_zero]
  obtain ⟨V, hV⟩ := exists_power_in_closed_field (incl.comp f) compatible h
  rw [eq_rootMultiplicity_map hi x, Polynomial.map_map, hV]
  exact ⟨V.roots.count (incl x), by rw [← count_roots, roots_pow, Multiset.count_nsmul]⟩

/-- With an injective first coefficient map, every target-domain specialization is compatible. -/
theorem dvd_after_injective_map {R A S : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing S] [IsDomain S] (hi : Function.Injective (algebraMap R A)) (f : R →+* S)
    (p : R[X]) (Q : A[X]) (j : ℕ) (x : S) (h : p.map (algebraMap R A) = Q ^ j) :
    j ∣ (p.map f).rootMultiplicity x :=
  dvd_specialized_multiplicity f (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hi]; exact bot_le)
    p Q j x h

/-- The single family X(X-a) detects every failure of kernel containment. Its degree and
leading coefficient stay fixed even when its two roots coalesce. -/
theorem monic_quadratic_tests_iff_ker_le {R A S : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing S] [IsDomain S] (f : R →+* S) :
    (∀ a : R, algebraMap R A a = 0 →
      2 ∣ ((X * (X - C a)).map f).rootMultiplicity 0) ↔
      RingHom.ker (algebraMap R A) ≤ RingHom.ker f := by
  classical
  constructor
  · intro h a ha
    by_contra hn
    have ha' : algebraMap R A a = 0 := ha
    have hf : f a ≠ 0 := hn
    have htest := h a ha'
    have hlin : ¬ (X - C (f a)).IsRoot 0 := by simpa [Polynomial.IsRoot] using hf
    have hX : (X : S[X]).rootMultiplicity 0 = 1 := by
      simpa only [C_0, sub_zero] using rootMultiplicity_X_sub_C_self (x := (0 : S))
    have hone : ((X * (X - C a)).map f).rootMultiplicity 0 = 1 := by
      rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        rootMultiplicity_mul (mul_ne_zero X_ne_zero (monic_X_sub_C (f a)).ne_zero),
        hX, rootMultiplicity_eq_zero hlin, add_zero]
    rw [hone] at htest
    omega
  · intro h a ha
    exact dvd_specialized_multiplicity f h _ X 2 0 (by simp [ha, pow_two])

/-- The inclusion of kernels is necessary and sufficient for every natural exponent and every
target point. -/
theorem all_powers_iff_ker_le {R A S : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing S] [IsDomain S] (f : R →+* S) :
    (∀ (p : R[X]) (Q : A[X]) (j : ℕ) (x : S),
      p.map (algebraMap R A) = Q ^ j → j ∣ (p.map f).rootMultiplicity x) ↔
      RingHom.ker (algebraMap R A) ≤ RingHom.ker f := by
  constructor
  · intro h
    apply (monic_quadratic_tests_iff_ker_le f).mp
    intro a ha
    exact h _ X 2 0 (by simp [ha, pow_two])
  · exact dvd_specialized_multiplicity f

end HearthlineSpecialization
