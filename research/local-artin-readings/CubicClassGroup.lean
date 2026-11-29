import CubicClassBase

noncomputable section

namespace New.Selmer.ClassTransfer

open NumberField Module Ideal
open scoped NumberField nonZeroDivisors Real Classical

private theorem integer_equation : integralRoot^3-5*integralRoot-5=0 := by
  apply Subtype.ext
  exact cubic_equation

private def residueEquiv (I : Ideal (𝓞 K)) (p : ℕ) (prime : p.Prime) (n : absNorm I=p) :
    (𝓞 K ⧸ I) ≃+* ZMod p := by
  have card : Nat.card (𝓞 K ⧸ I)=p := (I.absNorm_eq_natCard).symm.trans n
  let : Finite (𝓞 K ⧸ I) := Nat.finite_of_card_ne_zero (card ▸ prime.ne_zero)
  let : Fintype (𝓞 K ⧸ I) := Fintype.ofFinite _
  exact (ZMod.ringEquivOfPrime _ prime (by rwa [←Nat.card_eq_fintype_card])).symm

private theorem in_small_residue (I : Ideal (𝓞 K)) (p : ℕ) (hp : p.Prime) (h : absNorm I=p) :
    let f := (residueEquiv I p hp h).toRingHom.comp (Ideal.Quotient.mk I)
    (f integralRoot)^3-5*(f integralRoot)-5=0 := by
  let f := (residueEquiv I p hp h).toRingHom.comp (Ideal.Quotient.mk I)
  change (f integralRoot)^3-5*(f integralRoot)-5=0
  simpa only [map_sub,map_mul,map_pow,map_ofNat,map_zero] using congrArg f integer_equation

theorem no_norm_two (I : Ideal (𝓞 K)) : absNorm I≠2 := by
  intro h
  have none : ∀ a : ZMod 2, a^3-5*a-5≠0 := by decide
  exact none _ (in_small_residue I 2 (by decide) h)

theorem norm_three_principal (I : Ideal (𝓞 K)) (h : absNorm I=3) :
    I=Ideal.span {integralRoot+2} := by
  let e := residueEquiv I 3 (by decide) h
  let f := e.toRingHom.comp (Ideal.Quotient.mk I)
  have single : ∀ a : ZMod 3, a^3-5*a-5=0 → a+2=0 := by decide
  have root_mod : f integralRoot+2=0 := single _ (in_small_residue I 3 (by decide) h)
  have mem : integralRoot+2 ∈ I := by
    apply (Ideal.Quotient.eq_zero_iff_mem).1
    apply e.injective
    change f (integralRoot+2)=e 0
    simpa [map_ofNat] using root_mod
  obtain ⟨J,prod⟩ := (Ideal.dvd_iff_le).2 ((Ideal.span_singleton_le_iff_mem I).2 mem)
  have size := congrArg Ideal.absNorm prod
  rw [norm_ideal_three,map_mul,h] at size
  have top : J=⊤ := Ideal.absNorm_eq_one_iff.1 (by omega)
  simpa [top] using prod.symm

/-- Every ideal class in the cubic root field has an integral representative of norm at most
three. Norm two is impossible, and the unique possible ideal of norm three is (r+2). -/
theorem class_number_cubic : NumberField.classNumber K=1 := by
  apply NumberField.classNumber_eq_one_iff.2
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le
  intro I bound
  have small : absNorm (I:Ideal (𝓞 K))<4 := by exact_mod_cast (lt_of_le_of_lt bound minkowski_lt_four)
  have pos := Ideal.absNorm_pos_of_nonZeroDivisors I
  have neq := no_norm_two (I:Ideal (𝓞 K))
  have cases : absNorm (I:Ideal (𝓞 K))=1 ∨ absNorm (I:Ideal (𝓞 K))=3 := by omega
  rcases cases with h|h
  · rw [Ideal.absNorm_eq_one_iff.1 h]
    exact ⟨1, by simp⟩
  · exact ⟨integralRoot+2,norm_three_principal _ h⟩

end New.Selmer.ClassTransfer
