import FrobeniusRows
import New.Congruences.Selmer.Line
import Lib.General.NumberTheory.CoefficientInclusion
import New.Congruences.Selmer.RootsOfUnity
import Lib.General.NumberTheory.GaussValuation

noncomputable section

namespace New.Selmer.LengthAudit

open Finset IsDiscreteValuationRing IsLocalRing
open FrobeniusRows
open scoped ENNReal

private local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
private local instance : ThePrime 17 := ⟨⟩

/-- The constant records the untwisted length. The homogeneous quadratic is the
Frobenius determinant reduced modulo 17. -/
def readout {R : Type*} [CommRing R] (x y : R) : R := (17 : R)^4+quadratic x y

private theorem factor_of_primitive {A : Type*} [CommRing A] [IsDomain A]
    {u : A} {h : ℕ} (hu : IsPrimitiveRoot u (17^(h+1))) : u-1 ∣ (17 : A) := by
  let w := u^(17^h)
  have hw : w^17=1 := by simpa [w,← pow_mul,← pow_succ] using hu.pow_eq_one
  have pos : 0 < 17^h := pow_pos (by decide : 0 < (17 : ℕ)) _
  have low : 17^h < 17^(h+1) := by rw [pow_succ]; omega
  have hn : w ≠ 1 := hu.pow_ne_one_of_pos_of_lt pos.ne' low
  have zero : (∑ j ∈ range 17, w^j)=0 :=
    (mul_eq_zero.1 (show (∑ j ∈ range 17, w^j)*(w-1)=0 by rw [geom_sum_mul,hw,sub_self])).resolve_right (sub_ne_zero.2 hn)
  let e := Ideal.Quotient.mk (Ideal.span {u-1})
  have eu : e u=1 := sub_eq_zero.1 (by
    rw [← map_one e,← map_sub];exact (Ideal.Quotient.eq_zero_iff_dvd _ _).2 dvd_rfl)
  have ew : e w=1 := by simp [w,eu]
  have he := congrArg e zero
  apply (Ideal.Quotient.eq_zero_iff_dvd _ _).1
  change e 17=0
  rw [map_ofNat]
  simpa [ew] using he

theorem readout_addVal {A : Type*} [CommRing A] [DVR A] [CharP (ResidueField A) 17]
    {u : A} (one : residue A u = 1) (divides : u-1 ∣ (17:A)) (i j : ℕ)
    (active : ¬17∣i ∨ ¬17∣j) :
    addVal A (readout (u^i-1) (u^j-1)) = 2 * addVal A (u-1) := by
  let I := ∑ k ∈ range i, u^k
  let J := ∑ k ∈ range j, u^k
  have fi : u^i-1 = I*(u-1) := (geom_sum_mul u i).symm
  have fj : u^j-1 = J*(u-1) := (geom_sum_mul u j).symm
  have ri : residue A I = (i : ResidueField A) := by simp [I,one]
  have rj : residue A J = (j : ResidueField A) := by simp [J,one]
  obtain ⟨t,ht⟩ := divides
  let C := quadratic I J+(17:A)^2*t^2
  have factor : readout (u^i-1) (u^j-1) = (u-1)^2*C := by
    rw [fi,fj]
    unfold C readout quadratic
    linear_combination (17^2*((17:A)+(u-1)*t))*ht
  let f := ZMod.castHom (dvd_refl 17) (ResidueField A)
  have nz : quadratic (i : ZMod 17) (j : ZMod 17) ≠ 0 := by
    intro he
    obtain ⟨hi,hj⟩ := (anisotropic _ _).1 he
    exact active.elim (fun h ↦ h ((ZMod.natCast_eq_zero_iff _ _).1 hi))
      (fun h ↦ h ((ZMod.natCast_eq_zero_iff _ _).1 hj))
  have residueC : residue A C = f (quadratic (i : ZMod 17) (j : ZMod 17)) := by
    have hp : (17 : ResidueField A)=0 := (CharP.cast_eq_zero_iff _ 17 17).2 dvd_rfl
    simp only [C,quadratic,map_add,map_mul,map_pow,map_ofNat,map_natCast,ri,rj,hp,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero]
  have unitC : IsUnit C := (residue_ne_zero_iff_isUnit _).1 (residueC ▸
    (show f (quadratic (i : ZMod 17) (j : ZMod 17)) ≠ 0 from fun h ↦ nz (f.injective (by simpa using h))))
  rw [factor,addVal_mul,addVal_eq_zero_iff.2 unitC,add_zero,addVal_pow,nsmul_eq_mul]
  norm_num

private theorem coefficientChar {p : ℕ} [ThePrime p] (A : CoeffRing p) : CharP (ResidueField A.val) p := by
  apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2
  rw [← map_natCast (residue A.val), residue_eq_zero_iff]
  apply (mem_maximalIdeal _).2
  intro unit
  have h : A.normLength (addVal A.val ((p : A.val)^1)) = (1 : ℕ) := by simp
  simp [addVal_eq_zero_iff.2 unit] at h

/-- At any honest active pair of powers of a primitive 17-power root, the degree-two
polynomial reads twice the depth of that root, even when both roots have the same order. -/
theorem readout_at_primitive (O : CoeffRing 17) {h : ℕ} {u : O.val}
    (hu : IsPrimitiveRoot u (17^(h+1))) (i j : ℕ) (active : ¬17∣i ∨ ¬17∣j) :
    O.normLength (addVal O.val (readout (u^i-1) (u^j-1))) =
      2 * (Nat.totient (17^(h+1)) : ℝ≥0∞)⁻¹ := by
  let : CharP (ResidueField O.val) 17 := coefficientChar O
  have root : residue O.val u ^ (17^(h+1)) = 1 := by rw [← map_pow,hu.pow_eq_one,map_one]
  have one : residue O.val u = 1 := sub_eq_zero.1 (eq_zero_of_pow_eq_zero (n := 17^(h+1)) (by
    rw [sub_pow_char_pow,root,one_pow,sub_self]))
  have prim : IsPrimitiveRoot (O.toIntQpBar u) (17^(h+1)) :=
    hu.map_of_injective (show Function.Injective O.toIntQpBar from fun x y eq ↦
      Subtype.ext (congrArg (fun z : intQpBar 17 ↦ (z : PadicAlgCl 17)) eq))
  rw [readout_addVal one (factor_of_primitive hu) i j active]
  rw [show (2 : ℕ∞) = (2 : ℕ) by norm_num,CoeffRing.normLength_natCast_mul,CoeffRing.normLength_addVal]
  have hval := ellVal_sub_one_of_isPrimitiveRoot prim
  change 2*ellVal ((O.toIntQpBar u-1).val) = _
  rw [hval]

end New.Selmer.LengthAudit
