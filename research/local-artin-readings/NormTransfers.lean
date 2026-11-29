import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

namespace New.Selmer.ClassTransfer

/-- Two quadratic relative norms and one cubic relative norm suffice for the
prime-to-three part. The rotation is the product of the two involutions. -/
theorem cube_of_three_norms {G C : Type*} [Group G] [CommGroup C] [MulDistribMulAction G C]
    (s t : G) (a : C) (hs : a*(s • a)=1) (ht : a*(t • a)=1)
    (hr : a*((s*t) • a)*((s*t)^2 • a)=1) : a^3=1 := by
  have fs : s • a=a⁻¹ := eq_inv_of_mul_eq_one_left (by rwa [mul_comm])
  have ft : t • a=a⁻¹ := eq_inv_of_mul_eq_one_left (by rwa [mul_comm])
  have rotation : (s*t) • a=a := by rw [mul_smul,ft,smul_inv',fs,inv_inv]
  simpa [rotation,pow_two,mul_smul,pow_succ] using hr

theorem no_seventeen_class {C : Type*} [Group C] (a : C) (cube : a^3=1) (n : ℕ)
    (torsion : a^(17^n)=1) : a=1 := by
  apply orderOf_eq_one_iff.1
  have h := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one cube) (orderOf_dvd_of_pow_eq_one torsion)
  have coprime : Nat.Coprime 3 (17^n) := (by decide : Nat.Coprime 3 17).pow_right n
  exact Nat.dvd_one.1 (coprime.gcd_eq_one ▸ h)

end New.Selmer.ClassTransfer
