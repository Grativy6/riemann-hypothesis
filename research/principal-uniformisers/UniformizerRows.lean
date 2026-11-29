import ClearedIdeles
import TwoFreeReadings

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Principal

open NumberField Function Multiplicative New.Selmer.CriticalDepth.Seven
open scoped Classical NumberField

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : IsTotallyComplex F := isTotallyComplex_of_algebra E F

variable {A : Type*} [CommRing A]

private def difference (s : Site) (i : Fin 3) (t : Site) (j : Fin 3) : ZMod 289 :=
  (digits s t i j : ZMod 289) - (digits s t i 2 : ZMod 289)

private theorem matrix_arithmetic (s : Site) (i : Fin 3) :
    -(difference s i .first 0 + difference s i .second 0 * 257 + difference s i .second 1 * 95) =
      ((matrixRow s i).1 : ZMod 289) ∧
    -(difference s i .first 1 + difference s i .second 0 * 51 + difference s i .second 1 * 254) =
      ((matrixRow s i).2 : ZMod 289) := by cases s <;> fin_cases i <;> decide

private theorem site_on_cleared (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0)
    (s : Site) (i : Fin 3) (t : Site) (a b : A) :
    (siteReading k ξ t a b (cleared s i)).toAdd =
      k (difference s i t 0) * (a+b) + k (difference s i t 1) * (ξ*a+ξ^2*b) := by
  rw [site_value]
  simp only [entry_cleared,map_natCast]
  have eq := orbit_zero ξ a b cubic (fun j ↦ ((digits s t i j):A))
  simpa [orbit,indexAt,difference] using eq

theorem cleared_reading (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0)
    (s : Site) (i : Fin 3) (t : Site → Bool → A)
    (graph : Z t .second=257*Z t .first+51*W ξ t .first ∧ W ξ t .second=95*Z t .first+254*W ξ t .first) :
    -(productReading (localReadings k ξ t) (cleared s i)).toAdd =
      ((matrixRow s i).1 : A)*Z t .first + ((matrixRow s i).2 : A)*W ξ t .first := by
  simp only [product_local,pairReading,MonoidHom.mul_apply,toAdd_mul,site_on_cleared k ξ cubic]
  change -(k _ * Z t .first + k _ * W ξ t .first + (k _ * Z t .second + k _ * W ξ t .second)) = _
  rw [graph.1,graph.2]
  obtain ⟨h0,h1⟩ := matrix_arithmetic s i
  have left := congrArg k h0
  have right := congrArg k h1
  simp only [map_neg,map_add,map_mul,map_ofNat,map_natCast] at left right
  linear_combination (Z t .first)*left+(W ξ t .first)*right

private theorem exponent (k : ZMod 289 →+* A) (a : Multiplicative A) : a ^ (17^2)=1 := by
  apply Multiplicative.toAdd.injective
  change (289:ℕ) • a.toAdd = 0
  have h : (289:A)=0 := by simpa only [map_ofNat,map_zero] using congrArg k (show (289:ZMod 289)=0 by decide)
  simp [nsmul_eq_mul,h]

/-- A fitting character itself supplies the diagonal compatibility condition. -/
theorem fit_forces_graph [TopologicalSpace (Multiplicative A)] [DiscreteTopology (Multiplicative A)]
    (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0) (t : Site → Bool → A)
    (μ : character.ker →* Multiplicative A) (h : Fits k ξ t μ) :
    Z t .second=257*Z t .first+51*W ξ t .first ∧ W ξ t .second=95*Z t .first+254*W ξ t .first := by
  apply (ray_iff_transfer k ξ cubic t).1
  apply (pair_ray_iff 2 (exponent k) _).1
  intro a ha
  have principal : artinMap character.ker (principalIdele a)=1 :=
    artinMap_principalIdele_eq_one_of_isTotallyPositive (Cohomology.isTotallyPositive_of_isTotallyComplex a.val)
  exact (h.2 ⟨_,ha⟩ 1 (by simpa using principal)).symm.trans (map_one μ)

/-- The global Artin value of the marked pair is forced by principality.
The minus sign comes from dividing the principal idele by the marked idele. -/
theorem global_uniformizer [TopologicalSpace (Multiplicative A)] [DiscreteTopology (Multiplicative A)]
    (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0) (t : Site → Bool → A)
    (μ : character.ker →* Multiplicative A) (h : Fits k ξ t μ) (s : Site) (i : Fin 3)
    (g : character.ker) (atMarked : artinMap character.ker (markedIdele s i)=g) :
    (μ g).toAdd = ((matrixRow s i).1 : A)*Z t .first + ((matrixRow s i).2 : A)*W ξ t .first := by
  have principal : artinMap character.ker (principalIdele (alpha s i))=1 :=
    artinMap_principalIdele_eq_one_of_isTotallyPositive (Cohomology.isTotallyPositive_of_isTotallyComplex _)
  have allowed : cleared s i ∈ idelesUnitOff S17 :=
    idelesUnitOff_mono (Set.empty_subset S17) (cleared_everywhere s i)
  have atInverse : artinMap character.ker (cleared s i) = (g⁻¹ : character.ker) := by
    rw [cleared,map_div,principal,atMarked,one_div]
    rfl
  have read := congrArg Multiplicative.toAdd (h.2 ⟨_,allowed⟩ g⁻¹ atInverse)
  rw [map_inv,toAdd_inv] at read
  exact (neg_eq_iff_eq_neg.1 read).trans (cleared_reading k ξ cubic s i t (fit_forces_graph k ξ cubic t μ h))

end New.Selmer.ClassTransfer.Sextic.Ray.Principal
