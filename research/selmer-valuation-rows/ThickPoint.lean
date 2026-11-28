import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Lib.General.Algebra.FittingIdealsAndLengths
import Mathlib.Tactic

noncomputable section
open New Ideal

namespace Hearthline.ThickPoint

abbrev DualInt := TrivSqZeroExt ℤ ℤ
abbrev ThickInt := TrivSqZeroExt DualInt DualInt
abbrev Poly := MvPolynomial (Fin 2) ℤ

def ε : DualInt := TrivSqZeroExt.inr 1
def x : ThickInt := TrivSqZeroExt.inl ε
def y : ThickInt := TrivSqZeroExt.inr 1
def mixedCoeff : ThickInt →+ ℤ where
  toFun u := u.snd.snd
  map_zero' := rfl
  map_add' _ _ := rfl

theorem thick_identities : x*x = 0 ∧ y*y = 0 ∧ mixedCoeff (x*y) = 1 := ⟨rfl, rfl, rfl⟩

/-- The mixed term survives reduction modulo 17 in a characteristic-zero coefficient ring. -/
theorem mixed_ne_mod_seventeen :
    Ideal.Quotient.mk (Ideal.span {(17 : ThickInt)}) (x*y) ≠ 0 := by
  intro vanish
  obtain ⟨v, hv⟩ := (Ideal.Quotient.eq_zero_iff_dvd 17 _).1 vanish
  have eq := congrArg mixedCoeff hv
  rw [show (17 : ThickInt)*v = (17:ℕ) • v by simp [nsmul_eq_mul],
      map_nsmul, thick_identities.2.2] at eq
  rw [nsmul_eq_mul] at eq
  omega

theorem incomparable : ¬(x ∣ y ∨ y ∣ x) := by
  rintro (⟨a, ha⟩ | ⟨a, ha⟩)
  · have eq : x*y = 0 := by rw [ha, ← mul_assoc, thick_identities.1, zero_mul]
    exact mixed_ne_mod_seventeen (by rw [eq, map_zero])
  · have eq : x*y = 0 := by rw [ha, mul_right_comm, thick_identities.2.1, zero_mul]
    exact mixed_ne_mod_seventeen (by rw [eq, map_zero])

abbrev Residues := QuotSpan (17 : ThickInt)

def from17 : ZMod 17 →+ Residues :=
  ZMod.lift 17 ⟨Int.castAddHom Residues, by
    change (17 : Residues) = 0
    exact (Ideal.Quotient.eq_zero_iff_dvd (17 : ThickInt) 17).2 dvd_rfl⟩

@[simp] theorem from17_one : from17 1 = 1 := by
  simpa [from17] using ZMod.lift_coe (n := 17)
    (f := ⟨Int.castAddHom Residues, show Int.castAddHom Residues (17:ℕ) = 0 from
      (Ideal.Quotient.eq_zero_iff_dvd (17 : ThickInt) 17).2 dvd_rfl⟩) (1:ℤ)

def point : Poly →+* ThickInt :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) ![x,y]

@[simp] theorem point_x : point (MvPolynomial.X (0 : Fin 2)) = x := by simp [point]
@[simp] theorem point_y : point (MvPolynomial.X (1 : Fin 2)) = y := by simp [point]

end Hearthline.ThickPoint
