/-
Christopher Daniel Pang and Hearthline, 29 November 2026.
Reduced target rings, necessary small tests and their witnesses modulo 4, 6 and 9.
-/
import PowerSpecialization
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Algebra.Polynomial.RingDivision

open Polynomial

namespace HearthlineSpecialization

private lemma trailing_eq_of_first {S : Type*} [Semiring S] (p : S[X]) (n : ℕ)
    (hc : p.coeff n ≠ 0) (hz : ∀ i < n, p.coeff i = 0) : p.natTrailingDegree = n := by
  have hp : p ≠ 0 := fun h ↦ hc (by simp [h])
  exact le_antisymm (natTrailingDegree_le_of_ne_zero hc) <|
    le_of_not_gt fun h ↦ (coeff_natTrailingDegree_ne_zero.mpr hp) (hz _ h)

/-- For a nonzero polynomial over a reduced ring, some prime quotient retains the first
nonzero coefficient of its expansion at x, hence its root multiplicity there. -/
theorem exists_prime_preserving_order {S : Type*} [CommRing S] [IsReduced S] {p : S[X]}
    (hp : p ≠ 0) (x : S) :
    ∃ (P : Ideal S), P.IsPrime ∧ (p.map (Ideal.Quotient.mk P)).rootMultiplicity
      (Ideal.Quotient.mk P x) = p.rootMultiplicity x := by
  classical
  let t := p.comp (X + C x)
  have ht : t ≠ 0 := comp_X_add_C_ne_zero_iff.mpr hp
  have hc := coeff_natTrailingDegree_ne_zero.mpr ht
  have hn : ¬ IsNilpotent (t.coeff t.natTrailingDegree) := fun h ↦ hc (IsReduced.eq_zero _ h)
  rw [nilpotent_iff_mem_prime] at hn
  push Not at hn
  obtain ⟨P, hP, hkeep⟩ := hn
  let π := Ideal.Quotient.mk P
  refine ⟨P, hP, ?_⟩
  have hfirst : (t.map π).coeff t.natTrailingDegree ≠ 0 := by
    rw [coeff_map]
    exact fun h ↦ hkeep ((Ideal.Quotient.eq_zero_iff_mem).mp h)
  have hsmall (i : ℕ) (hi : i < t.natTrailingDegree) : (t.map π).coeff i = 0 := by
    rw [coeff_map, coeff_eq_zero_of_lt_natTrailingDegree hi, map_zero]
  have hshift : (p.map π).comp (X + C (π x)) = t.map π := by simp [t, Polynomial.map_comp]
  simp only [rootMultiplicity_eq_natTrailingDegree]
  change ((p.map π).comp (X + C (π x))).natTrailingDegree = t.natTrailingDegree
  rw [hshift]
  exact trailing_eq_of_first _ _ hfirst hsmall

/-- Different roots can use different prime quotients. Reducedness makes each nonzero
coefficient visible in at least one of them. -/
theorem dvd_over_reduced {R A S : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing S]
    [IsReduced S] (f : R →+* S) (hker : RingHom.ker (algebraMap R A) ≤ RingHom.ker f)
    (p : R[X]) (Q : A[X]) (j : ℕ) (x : S) (h : p.map (algebraMap R A) = Q ^ j) :
    j ∣ (p.map f).rootMultiplicity x := by
  classical
  by_cases hzero : p.map f = 0
  · simp [hzero]
  obtain ⟨P, hP, horder⟩ := exists_prime_preserving_order hzero x
  let : P.IsPrime := hP
  let π := Ideal.Quotient.mk P
  have compatible : RingHom.ker (algebraMap R A) ≤ RingHom.ker (π.comp f) :=
    fun a ha ↦ show π (f a) = 0 by rw [show f a = 0 from hker ha, map_zero]
  rw [← horder, Polynomial.map_map]
  exact dvd_specialized_multiplicity (π.comp f) compatible p Q j (π x) h

private lemma quadratic_simple {S : Type*} [CommRing S] {a : S} (ha : a ≠ 0) :
    (X * (X - C a)).rootMultiplicity 0 = 1 := by
  rw [rootMultiplicity_eq_natTrailingDegree']
  apply trailing_eq_of_first
  · simpa using ha
  · intro i hi
    have : i = 0 := by omega
    simp [this]

private lemma sq_at_square_zero {S : Type*} [CommRing S] {a : S}
    (ha : a ^ 2 = 0) (h2 : a * 2 ≠ 0) : ((X : S[X]) ^ 2).rootMultiplicity a = 1 := by
  rw [rootMultiplicity_eq_natTrailingDegree, X_pow_comp]
  apply trailing_eq_of_first
  · simpa [coeff_X_add_C_pow] using h2
  · intro i hi
    have : i = 0 := by omega
    simp [this, coeff_X_add_C_pow, ha]

private lemma cube_at_square_zero {S : Type*} [CommRing S] {a : S}
    (ha : a ^ 2 = 0) (h3 : a * 3 ≠ 0) : ((X : S[X]) ^ 3).rootMultiplicity a = 2 := by
  rw [rootMultiplicity_eq_natTrailingDegree, X_pow_comp]
  apply trailing_eq_of_first
  · simpa [coeff_X_add_C_pow] using h3
  · intro i hi
    have hcube : a ^ 3 = 0 := by rw [pow_succ, ha, zero_mul]
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> simp [coeff_X_add_C_pow, ha, hcube]

/-- Squares and cubes of X detect every nonzero nilpotent in the target: for a nonzero
square-zero element a, at least one of 2a and 3a is nonzero. -/
theorem reduced_of_square_and_cube {S : Type*} [CommRing S]
    (h₂ : ∀ x : S, 2 ∣ ((X : S[X]) ^ 2).rootMultiplicity x)
    (h₃ : ∀ x : S, 3 ∣ ((X : S[X]) ^ 3).rootMultiplicity x) : IsReduced S := by
  apply (isReduced_iff_pow_one_lt 2 one_lt_two).mpr
  intro a ha
  by_contra hn
  by_cases h2 : a * 2 = 0
  · have h3 : a * 3 ≠ 0 := by
      rwa [show a * 3 = a * 2 + a by ring, h2, zero_add]
    have bad := h₃ a
    rw [cube_at_square_zero ha h3] at bad
    omega
  · have bad := h₂ a
    rw [sq_at_square_zero ha h2] at bad
    omega

/-- The quadratic test for the two coefficient maps works over any commutative target ring. -/
theorem ker_le_of_quadratics {R A S : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing S] (f : R →+* S) (h : ∀ a : R, algebraMap R A a = 0 →
      2 ∣ ((X * (X - C a)).map f).rootMultiplicity 0) :
    RingHom.ker (algebraMap R A) ≤ RingHom.ker f := by
  intro a ha
  by_contra hn
  have test := h a ha
  rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    quadratic_simple (show f a ≠ 0 from hn)] at test
  omega

/-- For arbitrary commutative target rings the two exact requirements are reducedness of the
target and containment of the first kernel in the observer's kernel. -/
theorem all_powers_iff_reduced_and_ker {R A S : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing S] (f : R →+* S) :
    (∀ (p : R[X]) (Q : A[X]) (j : ℕ) (x : S),
      p.map (algebraMap R A) = Q ^ j → j ∣ (p.map f).rootMultiplicity x) ↔
      IsReduced S ∧ RingHom.ker (algebraMap R A) ≤ RingHom.ker f := by
  classical
  constructor
  · intro h
    have mono (j : ℕ) (x : S) : j ∣ ((X : S[X]) ^ j).rootMultiplicity x := by
      simpa using h (X ^ j) X j x (by simp)
    exact ⟨reduced_of_square_and_cube (mono 2) (mono 3),
      ker_le_of_quadratics f fun a ha ↦ h _ X 2 0 (by simp [ha, pow_two])⟩
  · rintro ⟨hr, hk⟩
    let : IsReduced S := hr
    exact dvd_over_reduced f hk

/-- Three test families characterize the universal statement: the marked quadratic at zero,
and the square and cube monomials at every point of the receiving ring. -/
theorem all_powers_iff_three_tests {R A S : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing S] (f : R →+* S) :
    (∀ (p : R[X]) (Q : A[X]) (j : ℕ) (x : S),
      p.map (algebraMap R A) = Q ^ j → j ∣ (p.map f).rootMultiplicity x) ↔
    (∀ a : R, algebraMap R A a = 0 → 2 ∣ ((X * (X - C a)).map f).rootMultiplicity 0) ∧
    (∀ x : S, 2 ∣ ((X : S[X]) ^ 2).rootMultiplicity x) ∧
    (∀ x : S, 3 ∣ ((X : S[X]) ^ 3).rootMultiplicity x) := by
  classical
  constructor
  · intro h
    have mono (j : ℕ) (x : S) : j ∣ ((X : S[X]) ^ j).rootMultiplicity x := by
      simpa using h (X ^ j) X j x (by simp)
    exact ⟨fun a ha ↦ h _ X 2 0 (by simp [ha, pow_two]), mono 2, mono 3⟩
  · rintro ⟨hquad, hsquare, hcube⟩
    exact (all_powers_iff_reduced_and_ker f).mpr
      ⟨reduced_of_square_and_cube hsquare hcube, ker_le_of_quadratics f hquad⟩

/-- The same criterion is forced even if only monic inputs, genuinely positive powers,
and nonzero observed polynomials are tested. -/
theorem monic_positive_nonzero_iff {R A S : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing S] (f : R →+* S) :
    (∀ (p : R[X]) (Q : A[X]) (j : ℕ) (x : S), p.Monic → 0 < j → p.map f ≠ 0 →
      p.map (algebraMap R A) = Q ^ j → j ∣ (p.map f).rootMultiplicity x) ↔
      IsReduced S ∧ RingHom.ker (algebraMap R A) ≤ RingHom.ker f := by
  classical
  constructor
  · intro h
    have test (p : R[X]) (Q : A[X]) (j : ℕ) (x : S) (hm : p.Monic) (hj : 0 < j)
        (he : p.map (algebraMap R A) = Q ^ j) : j ∣ (p.map f).rootMultiplicity x := by
      by_cases hz : p.map f = 0
      · simp [hz]
      · exact h p Q j x hm hj hz he
    apply (all_powers_iff_reduced_and_ker f).mp
    apply (all_powers_iff_three_tests f).mpr
    refine ⟨fun a ha ↦ test _ X 2 0 (monic_X.mul (monic_X_sub_C a)) (by decide)
      (by simp [ha, pow_two]), ?_, ?_⟩
    · intro x
      simpa only [Polynomial.map_pow, Polynomial.map_X] using
        test (X ^ 2) X 2 x (monic_X.pow 2) (by decide) (by simp)
    · intro x
      simpa only [Polynomial.map_pow, Polynomial.map_X] using
        test (X ^ 3) X 3 x (monic_X.pow 3) (by decide) (by simp)
  · intro h p Q j x _ _ _ he
    exact (all_powers_iff_reduced_and_ker f).mpr h p Q j x he

/-- A concrete failure at a square-zero mark on the nine-position dial. -/
example : ((X : (ZMod 9)[X]) ^ 2).rootMultiplicity 3 = 1 :=
  sq_at_square_zero (by decide) (by decide)

/-- Cubes detect the mark 2 modulo 4, where the square test alone misses it. -/
example : ((X : (ZMod 4)[X]) ^ 3).rootMultiplicity 2 = 2 :=
  cube_at_square_zero (by decide) (by decide)

private lemma monomial_passes {S : Type*} [CommRing S] [Nontrivial S] (n : ℕ) (x : S)
    (h : x ^ n ≠ 0 ∨ ∀ d : Fin n, x ^ (n - d.val) * (n.choose d.val : S) = 0) :
    n ∣ ((X : S[X]) ^ n).rootMultiplicity x := by
  rcases h with hunit | hlower
  · rw [rootMultiplicity_eq_zero (show ¬ ((X : S[X]) ^ n).IsRoot x by
      simpa [Polynomial.IsRoot] using hunit)]
    exact dvd_zero _
  · have heq : ((X : S[X]) ^ n).rootMultiplicity x = n := by
      rw [rootMultiplicity_eq_natTrailingDegree, X_pow_comp]
      apply trailing_eq_of_first
      · simp [coeff_X_add_C_pow]
      · intro d hd
        exact (coeff_X_add_C_pow x n d).trans (hlower ⟨d, hd⟩)
    rw [heq]

/-- Every mark passes the square test modulo four. -/
example (x : ZMod 4) : 2 ∣ ((X : (ZMod 4)[X]) ^ 2).rootMultiplicity x := by
  let : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  exact monomial_passes 2 x ((show ∀ a : ZMod 4, a ^ 2 ≠ 0 ∨
    ∀ d : Fin 2, a ^ (2 - d.val) * (Nat.choose 2 d.val : ZMod 4) = 0 by decide) x)

/-- Every mark passes the cube test modulo nine. -/
example (x : ZMod 9) : 3 ∣ ((X : (ZMod 9)[X]) ^ 3).rootMultiplicity x := by
  let : Nontrivial (ZMod 9) := ⟨⟨0, 1, by decide⟩⟩
  exact monomial_passes 3 x ((show ∀ a : ZMod 9, a ^ 3 ≠ 0 ∨
    ∀ d : Fin 3, a ^ (3 - d.val) * (Nat.choose 3 d.val : ZMod 9) = 0 by decide) x)

/-- Six positions give a reduced ring with zero divisors. Every genuine polynomial power
still passes the multiplicity test there. -/
example (Q : (ZMod 6)[X]) (j : ℕ) (x : ZMod 6) : j ∣ (Q ^ j).rootMultiplicity x := by
  let : IsReduced (ZMod 6) := (isReduced_iff_pow_one_lt 2 one_lt_two).mpr (by decide)
  simpa using dvd_over_reduced (R := ZMod 6) (A := ZMod 6) (RingHom.id (ZMod 6))
    (show RingHom.ker (algebraMap (ZMod 6) (ZMod 6)) ≤ RingHom.ker (RingHom.id _) from le_rfl)
    (Q ^ j) Q j x (by simp)

end HearthlineSpecialization
