import ResidueLayer

noncomputable section

namespace New.Selmer.LengthAudit

open Finset Filter Matrix.Module
open scoped Classical

section Affine
variable {B E : Type} [CommRing B] [Field E] [EmbeddedNumberField E]

theorem pow_of_square_zero {a : B} (nilp : (a-1)^2=0) (n : ℕ) : a^n = 1+n*(a-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,Nat.cast_succ]
    linear_combination (n : B)*nilp

private theorem sum_at_odd_annihilator (m : ℕ) (odd : Odd m) (dead : (m : B)=0)
    {a : B} (nilp : (a-1)^2=0) : ∑ j ∈ Finset.range m, a^j = 0 := by
  obtain ⟨k,hk⟩ := odd
  have count : (∑ j ∈ range m, j) = m*k := by
    rw [Finset.sum_range_id,hk]
    simp only [Nat.add_sub_cancel]
    rw [show (2*k+1)*(2*k)=((2*k+1)*k)*2 by ring,Nat.mul_div_cancel _ (by decide : 0<2)]
  have countB : (∑ j ∈ range m, (j : B))=0 := by rw [← Nat.cast_sum,count,Nat.cast_mul,dead,zero_mul]
  simp only [pow_of_square_zero nilp,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,← sum_mul,countB,dead,zero_mul,add_zero]

private theorem cocycle_pow_sum (χ : Gal(Ω/E) →* B) {c : Gal(Ω/E) → Unit → B}
    (hc : ∀ g h, c (g*h) = c g + scalarLine χ g • c h) (g : Gal(Ω/E)) (j : ℕ) (i : Unit) :
    c (g^j) i = (∑ n ∈ range j, (χ g)^n) * c g i := by
  have h1 : c 1 = 0 := by simpa using hc 1 1
  induction j with
  | zero => simp [h1]
  | succ j ih =>
    rw [pow_succ,hc,scalarLine_apply,Pi.add_apply,Pi.smul_apply,ih,map_pow,Finset.sum_range_succ,add_mul]
    rfl

/-- At an odd annihilating modulus, square-zero scalar increments give affine inertia of
exponent dividing that modulus. Frobenius of norm one modulo it commutes with inertia.
Evaluating the two affine products at zero retains both terms of the local relation. -/
theorem tame_first_order_of_odd (m : ℕ) (odd : Odd m) (dead : (m : B)=0) (χ : Gal(Ω/E) →* B) (lcχ : IsLocallyConstant χ)
    {c : Gal(Ω/E) → Unit → B} (hc : ∀ g h, c (g*h) = c g + scalarLine χ g • c h)
    (lc : IsLocallyConstant c) {v : FinPlace E} {P : ClosurePlace} (hP : IsPlaceOver P v)
    (away : P.valuation m = 1) (nilp : ∀ s ∈ inertiaGroup Gal(Ω/E) P, (χ s-1)^2=0)
    (qone : v.q ≡ 1 [MOD m]) {φ : Gal(Ω/E)} (fr : IsFrob P v.q φ)
    (s : inertiaGroup Gal(Ω/E) P) (i : Unit) :
    (χ φ - 1)*c s i = (χ s - 1)*c φ i := by
  let f := affineAction hc
  have h1 : c 1 = 0 := by simpa using hc 1 1
  have near : ∀ᶠ g : Gal(Ω/E) in nhds 1, g ∈ inertiaGroup Gal(Ω/E) P → f g = 1 := by
    filter_upwards [lc.eventually_eq 1,lcχ.eventually_eq 1] with g cg wg _
    apply Equiv.ext
    intro x
    simp [f,affineAction_apply,scalarLine_apply,cg,wg,h1]
  have kills (g : Gal(Ω/E)) (hg : g ∈ inertiaGroup Gal(Ω/E) P) : f g ^ m = 1 := by
    rw [← map_pow]
    apply Equiv.ext
    intro x
    funext j
    change affineAction hc (g ^ m) x j = x j
    rw [affineAction_apply,Pi.add_apply,cocycle_pow_sum χ hc,sum_at_odd_annihilator m odd dead (nilp g hg),zero_mul,zero_add,
      scalarLine_apply,Pi.smul_apply,map_pow,pow_of_square_zero (nilp g hg)]
    simp [dead]
  have commute := (hP.tame_inertia f near away kills s).2 v.q φ fr
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_exists_eq_add v.one_lt_q.le).1 qone.symm
  rw [hj,pow_add,pow_one,pow_mul,kills _ s.property,one_pow,mul_one] at commute
  have prod : f (φ*s) = f (s*φ) := by
    rw [map_mul,map_mul]
    rw [map_mul,map_mul,map_inv] at commute
    exact (mul_inv_eq_iff_eq_mul).1 commute
  have val (g : Gal(Ω/E)) : f g 0 = c g := by
    change affineAction hc g 0 = c g
    simp [affineAction_apply]
  have same := congrFun ((val _).symm.trans ((congrArg (fun z : Equiv.Perm (Unit → B) ↦ z 0) prod).trans (val _))) i
  simp only [hc,scalarLine_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at same
  linear_combination same
end Affine

end New.Selmer.LengthAudit
