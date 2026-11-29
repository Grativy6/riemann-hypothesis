import FirstVariation
import New.Congruences.Selmer.Untied

noncomputable section

namespace New.Selmer.CriticalDepth

open Finset Filter Module Matrix.Module
open New.Selmer.LengthAudit

variable {E R : Type} [Field E] [EmbeddedNumberField E] [CommRing R]

/-- The tame conjugation law before replacing Frobenius by a commuting element.
The q-th affine power retains its geometric sum. -/
theorem exact_translation {n B : Type} [Fintype n] [DecidableEq n] [AddCommGroup B] [Module R B]
    {ρ : Gal(Ω/E) →* Matrix n n R} {c : Gal(Ω/E) → n → B}
    (hc : ∀ g h, c (g*h)=c g + ρ g • c h) {v : FinPlace E} {P : ClosurePlace}
    (hP : IsPlaceOver P v) {m : ℕ} (prime_to : P.valuation (m:ℕ)=1)
    (near : ∀ᶠ g : Gal(Ω/E) in nhds 1, g ∈ inertiaGroup Gal(Ω/E) P → affineAction hc g=1)
    (ann : ∀ g ∈ inertiaGroup Gal(Ω/E) P, affineAction hc g ^ m=1)
    {φ γ : Gal(Ω/E)} {q : ℕ} (frob : IsFrob P q φ) (inertia : γ ∈ inertiaGroup Gal(Ω/E) P)
    {α : R} (scalar : ρ γ=α • 1) :
    c φ + ρ φ • c γ = α^q • c φ + (∑ j ∈ range q, α^j) • c γ := by
  let f := affineAction hc
  have conjugate := (hP.tame_inertia f near prime_to ann ⟨γ,inertia⟩).2 q φ frob
  change f (φ*γ*φ⁻¹) = f γ ^ q at conjugate
  rw [map_mul,map_mul,map_inv] at conjugate
  have prod : f φ * f γ = f γ ^ q * f φ := (mul_inv_eq_iff_eq_mul).1 conjugate
  simpa only [f,Equiv.Perm.mul_apply,affineAction_apply,smul_zero,add_zero,
    affineAction_pow_apply hc scalar] using DFunLike.congr_fun prod 0

private theorem sum_square_zero {B : Type} [CommRing B] {u : B} (nilp : (u-1)^2=0) (n : ℕ) :
    ∑ j ∈ range n, u^j = n + (↑(∑ j ∈ range n, j) : B)*(u-1) := by
  simp only [pow_of_square_zero nilp,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,
    ← sum_mul,Nat.cast_sum]

/-- When q is one modulo 289, the linear inertia power returns to its original value.
Its translation coefficient is q in the next quotient. Both statements use 17n=0 for
the square-zero increment n. -/
theorem powers_at_norm {B : Type} [CommRing B] {u : B} (nilp : (u-1)^2=0)
    (dead : 17*(u-1)=0) (k : ℕ) :
    u^(1+289*k)=u ∧ (∑ j ∈ range (1+289*k),u^j)=(1+289*k : ℕ) := by
  constructor
  · rw [pow_of_square_zero nilp]
    push_cast
    linear_combination (17*(k:B))*dead
  · rw [sum_square_zero nilp]
    have dvd : 17 ∣ ∑ j ∈ range (1+289*k), j := by
      have twice : 17 ∣ (∑ j ∈ range (1+289*k),j)*2 := by
        rw [sum_range_id_mul_two]
        have : 17 ∣ (1+289*k)-1 := ⟨17*k,by omega⟩
        exact dvd_mul_of_dvd_right this _
      exact ((by decide : Nat.Prime 17).dvd_mul.1 twice).resolve_right (by decide)
    obtain ⟨b,hb⟩ := dvd
    rw [hb,Nat.cast_mul]
    push_cast
    linear_combination (b:B)*dead

/-- The first-order relation at all relevant precisions, including the layer in which
the norm itself differs from one. The quotient is killed by 17³. -/
theorem norm_term {B : Type} [CommRing B] (dead : (4913:B)=0)
    (χ : Gal(Ω/E) →* B) (locχ : IsLocallyConstant χ)
    {c : Gal(Ω/E) → Unit → B} (hc : ∀ g h, c (g*h)=c g+scalarLine χ g • c h)
    (lc : IsLocallyConstant c) {v : FinPlace E} {P : ClosurePlace} (hP : IsPlaceOver P v)
    (away : P.valuation (4913:ℕ)=1)
    (increments : ∀ g ∈ inertiaGroup Gal(Ω/E) P, (χ g-1)^2=0 ∧ 17*(χ g-1)=0)
    (k : ℕ) {φ γ : Gal(Ω/E)} (fr : IsFrob P (1+289*k) φ) (hg : γ ∈ inertiaGroup Gal(Ω/E) P)
    (i : Unit) :
    (χ φ - (1+289*k:ℕ))*c γ i = (χ γ-1)*c φ i := by
  have scalar (g) : scalarLine χ g=χ g • 1 := by
    change algebraMap B (Matrix Unit Unit B) (χ g) = χ g • 1
    exact Algebra.algebraMap_eq_smul_one _
  have c1 : c 1=0 := by simpa using hc 1 1
  have near : ∀ᶠ g : Gal(Ω/E) in nhds 1, g ∈ inertiaGroup Gal(Ω/E) P → affineAction hc g=1 := by
    filter_upwards [lc.eventually_eq 1,locχ.eventually_eq 1] with g eq val _
    apply Equiv.ext
    intro x
    simp [affineAction_apply,scalarLine_apply,eq,val,c1]
  have ann (g : Gal(Ω/E)) (mem : g ∈ inertiaGroup Gal(Ω/E) P) : affineAction hc g ^ 4913=1 := by
    apply affineAction_pow_eq_one hc (scalar g)
    rw [sum_square_zero (increments g mem).1]
    have counts : (∑ j ∈ range 4913, j)=4913*2456 := by rw [sum_range_id]
    rw [counts,Nat.cast_mul]
    push_cast
    simp [dead]
  have he := congrFun (exact_translation hc hP away near ann fr hg (scalar γ)) i
  obtain ⟨one,geom⟩ := powers_at_norm (increments γ hg).1 (increments γ hg).2 k
  simp only [scalarLine_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,one,geom] at he
  linear_combination he

end New.Selmer.CriticalDepth
