import PointLayer

noncomputable section

namespace New.Selmer.CriticalDepth

open Filter IsDiscreteValuationRing Matrix.Module
open New.Selmer.LengthAudit

variable {E B : Type} [Field E] [EmbeddedNumberField E] [CommRing B]

/-- In the project's reciprocity convention a uniformizer represents inverse arithmetic
Frobenius. Moving that inverse across the cocycle gives q times its character. -/
theorem inverse_frobenius_term (dead : (4913:B)=0) (χ : Gal(Ω/E) →* B) (locχ : IsLocallyConstant χ)
    {c : Gal(Ω/E) → Unit → B} (hc : ∀ g h, c (g*h)=c g+scalarLine χ g • c h)
    (lc : IsLocallyConstant c) {v : FinPlace E} {P : ClosurePlace} (hP : IsPlaceOver P v)
    (away : P.valuation (4913:ℕ)=1)
    (increments : ∀ g ∈ inertiaGroup Gal(Ω/E) P, (χ g-1)^2=0 ∧ 17*(χ g-1)=0)
    (k : ℕ) {φ γ : Gal(Ω/E)} (fr : IsFrob P (1+289*k) φ⁻¹) (hg : γ ∈ inertiaGroup Gal(Ω/E) P)
    (i : Unit) :
    ((1+289*k:ℕ)*χ φ-1)*c γ i=(χ γ-1)*c φ i := by
  have arith := norm_term dead χ locχ hc lc hP away increments k fr hg i
  have units : χ φ*χ (φ⁻¹)=1 := by rw [←map_mul,mul_inv_cancel,map_one]
  have c1 : c 1=0 := by simpa using hc 1 1
  have opposite : c φ i+χ φ*c (φ⁻¹) i=0 := by
    simpa only [mul_inv_cancel,c1,Pi.zero_apply,scalarLine_apply,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul] using (congrFun (hc φ (φ⁻¹)) i).symm
  linear_combination -(χ φ)*arith + (c γ i)*units - (χ γ-1)*opposite

/-- The sign is positive on Artin uniformizer readings. Here S is the ordinary
quotient 289 / π^h. The chart with its negative third column therefore takes −S. -/
theorem read_uniformizer_term {A : Type} [CommRing A] [DVR A] {π : A} (hπ : Irreducible π)
    (h k : ℕ) (F I S : A) (cap : (289:A)=π^h*S)
    (φ γ t v : QuotSpan (π^(h+1))) (dead : 17*(φ-1)=0)
    (fr : φ-1=Ideal.Quotient.mk _ (π^h*F)) (ir : γ-1=Ideal.Quotient.mk _ (π^h*I))
    (eq : ((1+289*k:ℕ)*φ-1)*t=(γ-1)*v) :
    (F+k*S) • firstReading hπ h t=I • firstReading hπ h v := by
  let e := Ideal.Quotient.mk (Ideal.span {π^(h+1)})
  have expand : ((1+289*k:ℕ):QuotSpan (π^(h+1)))*φ-1=(φ-1)+289*k := by
    push_cast
    linear_combination (17*(k:QuotSpan (π^(h+1))))*dead
  have cor : ((1+289*k:ℕ):QuotSpan (π^(h+1)))*φ-1=e (π^h*(F+k*S)) := by
    rw [expand,mul_add,map_add]
    change φ-1+(289 : QuotSpan (π^(h+1)))*(k : QuotSpan (π^(h+1)))=Ideal.Quotient.mk _ (π^h*F)+Ideal.Quotient.mk _ (π^h*(k*S))
    rw [←fr,show π^h*((k:A)*S)=(289:A)*k by rw [cap];ring,map_mul,map_ofNat,map_natCast]
  have killed : π^h • ((F+k*S) • t-I • v)=0 := by
    rw [smul_sub,←mul_smul,←mul_smul,sub_eq_zero]
    change e (π^h*(F+k*S))*t=e (π^h*I)*v
    rw [←cor,←ir]
    exact eq
  simpa only [map_sub,map_smul,sub_eq_zero] using (kill_iff_first_zero hπ h _).1 killed

end New.Selmer.CriticalDepth
