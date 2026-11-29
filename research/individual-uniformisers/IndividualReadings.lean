import RotatedGenerators
import QuadraticSums
import IndividualAlgebra
import AlgebraicAgreement

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Principal

open Function NumberField Multiplicative New.Selmer.CriticalDepth.Seven
open scoped Classical NumberField

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : IsTotallyComplex F := isTotallyComplex_of_algebra E F

variable {A : Type*} [CommRing A]

def pairValue (s : Site) (i : Fin 3) (z w : A) :=
  ((matrixRow s i).1:A)*z + ((matrixRow s i).2:A)*w

private theorem mod289 (k : ZMod 289 →+* A) : (289:A)=0 := by
  simpa only [map_ofNat,map_zero] using congrArg k (show (289:ZMod 289)=0 by decide)

theorem row_sum_zero (k : ZMod 289 →+* A) (s : Site) (z w : A) :
    pairValue s 0 z w + pairValue s 1 z w + pairValue s 2 z w = 0 := by
  cases s
  · change (185*z+57*w)+(206*z+239*w)+(187*z+282*w)=0
    linear_combination (2*z+2*w)*mod289 k
  · change (173*z+53*w)+(81*z+105*w)+(35*z+131*w)=0
    linear_combination (z+w)*mod289 k

def negativePart (ξ z w : A) := 96*(ξ^2-ξ)*(w-ξ*z)

private theorem unmix (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0)
    {a b z w : A} (hz : a+b=z) (hw : ξ*a+ξ^2*b=w) :
    a=z-negativePart ξ z w ∧ b=negativePart ξ z w := by
  have inv : (96*(ξ^2-ξ))*(ξ^2-ξ)=1 := by
    linear_combination (96*ξ^2-288*ξ+288)*cubic - mod289 k
  have diff : w-ξ*z=(ξ^2-ξ)*b := by linear_combination -hw+ξ*hz
  have val : negativePart ξ z w=b := by rw [negativePart,diff,←mul_assoc,inv,one_mul]
  exact ⟨by rw [val,←hz,add_sub_cancel_right],val.symm⟩

/-- The formula at one labelled place. The two starting coordinates are
separated from the first two pair readings before the cyclic weight is applied. -/
def individual (ξ : A) (s : Site) (b : Bool) (j : Fin 3) (z w : A) : A :=
  let c := pairValue s 0 z w
  let d := pairValue s 1 z w
  let m := negativePart ξ c d
  weight ξ b j * (if b then c-m else m)

section Continuous
variable [TopologicalSpace (Multiplicative A)] [DiscreteTopology (Multiplicative A)]

theorem actual_rotations (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0)
    (t : Site → Bool → A) (μ : character.ker →* Multiplicative A) (h : Fits k ξ t μ) (s : Site) :
    ∀ j, singleUniformizer μ h.1 s true j=weight ξ true j * singleUniformizer μ h.1 s true 0 ∧
      singleUniformizer μ h.1 s false j=weight ξ false j * singleUniformizer μ h.1 s false 0 := by
  let c := fun j ↦ pairValue s j (Z t .first) (W ξ t .first)
  refine individual_rotations k ξ cubic _ _ c (row_sum_zero k s _ _) ?_
    (positive_orbit_sum k ξ cubic t μ h s)
  intro j l
  exact (rotated_pair_sums k ξ cubic t μ h s j l).trans
    (congrArg (weight ξ false l * ·) (marked_sum k ξ cubic t μ h s j))

/-- The actual Artin reading at each one of the twelve individual uniformisers. -/
theorem individual_uniformizer (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0)
    (t : Site → Bool → A) (μ : character.ker →* Multiplicative A) (h : Fits k ξ t μ)
    (s : Site) (b : Bool) (j : Fin 3) :
    singleUniformizer μ h.1 s b j=individual ξ s b j (Z t .first) (W ξ t .first) := by
  let p := singleUniformizer μ h.1 s true 0
  let m := singleUniformizer μ h.1 s false 0
  let c := fun i ↦ pairValue s i (Z t .first) (W ξ t .first)
  have zero : p+m=c 0 := marked_sum k ξ cubic t μ h s 0
  have one : ξ*p+ξ^2*m=c 1 := by
    have h1 := marked_sum k ξ cubic t μ h s 1
    obtain ⟨hp,hm⟩ := actual_rotations k ξ cubic t μ h s 1
    rw [hp,hm] at h1
    exact h1
  obtain ⟨hp,hm⟩ := unmix k ξ cubic zero one
  have rot := actual_rotations k ξ cubic t μ h s j
  cases b
  · exact rot.2.trans (congrArg (weight ξ false j * ·) hm)
  · exact rot.1.trans (congrArg (weight ξ true j * ·) hp)

/-- This fixes the actual value of every representative of the specified abelian
Artin class. -/
theorem individual_artin (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0)
    (t : Site → Bool → A) (μ : character.ker →* Multiplicative A) (h : Fits k ξ t μ)
    (s : Site) (b : Bool) (j : Fin 3) (g : character.ker)
    (matched : artinMap character.ker (rationalAt (s,b,j))=g) :
    (μ g).toAdd=individual ξ s b j (Z t .first) (W ξ t .first) :=
  (congrArg Multiplicative.toAdd (read_at μ h.1 _ g matched).symm).trans
    (individual_uniformizer k ξ cubic t μ h s b j)

end Continuous

/-- The raw local restriction in the preceding chapters, stated without a
continuity condition on the global character. -/
def Matches (k : ZMod 289 →+* A) (ξ : A) (t : Site → Bool → A) (μ : character.ker →* Multiplicative A) :=
  ∀ (v : idelesUnitOff S17) (g : character.ker), artinMap character.ker v.val=g →
    μ g=productReading (localReadings k ξ t) v.val

/-- An abstract character matching the specified local homomorphisms is continuous
for the discrete target. Its uniqueness follows from cubing in the named sextic. -/
theorem fits_of_matches [TopologicalSpace (Multiplicative A)] [DiscreteTopology (Multiplicative A)]
    (k : ZMod 289 →+* A) (ξ : A) (t : Site → Bool → A) (μ : character.ker →* Multiplicative A)
    (m : Matches k ξ t μ) : Fits k ξ t μ := by
  have exp (v : Multiplicative A) : v^(17^2)=1 := by
    apply Multiplicative.toAdd.injective
    change (289:ℕ) • v.toAdd = 0
    simp [nsmul_eq_mul,mod289 k]
  obtain ⟨ν,⟨continuous,law⟩,-⟩ := (pair_ray_iff 2 exp (localReadings k ξ t)).1 (by
    intro a ha
    have dead : artinMap character.ker (principalIdele a)=1 :=
      artinMap_principalIdele_eq_one_of_isTotallyPositive (Cohomology.isTotallyPositive_of_isTotallyComplex _)
    exact (m ⟨_,ha⟩ 1 (by simpa using dead)).symm.trans (map_one μ))
  let f := (productReading (localReadings k ξ t)).comp (idelesUnitOff S17).subtype
  have eq := agreement_unique 2 exp (S:=S17) (f:=f) (μ:=μ) (ν:=ν) m law
  exact ⟨eq ▸ continuous,m⟩

/-- No continuity or topology on the coefficient ring needs to be supplied
to read an individual Artin representative from the local restriction. -/
theorem individual_of_matches (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0)
    (t : Site → Bool → A) (μ : character.ker →* Multiplicative A) (m : Matches k ξ t μ)
    (s : Site) (b : Bool) (j : Fin 3) (g : character.ker)
    (matched : artinMap character.ker (rationalAt (s,b,j))=g) :
    (μ g).toAdd=individual ξ s b j (Z t .first) (W ξ t .first) := by
  let : TopologicalSpace (Multiplicative A) := ⊥
  let : DiscreteTopology (Multiplicative A) := ⟨rfl⟩
  exact individual_artin k ξ cubic t μ (fits_of_matches k ξ t μ m) s b j g matched

theorem individual_arithmetic (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0)
    (t : Site → Bool → A) (μ : character.ker →* Multiplicative A) (m : Matches k ξ t μ)
    (s : Site) (b : Bool) (j : Fin 3) :
    ∃ g : character.ker, IsFrob (placeOver (namedPlace (s,b,j))) s.q g ∧
      artinMap character.ker (rationalAt (s,b,j))=(g⁻¹:character.ker) ∧
      (μ g).toAdd= -individual ξ s b j (Z t .first) (W ξ t .first) := by
  obtain ⟨g,hg,matched⟩ := chosen_frobenius s b j
  have value := individual_of_matches k ξ cubic t μ m s b j g⁻¹ matched
  rw [map_inv,toAdd_inv] at value
  exact ⟨g,hg,matched,neg_eq_iff_eq_neg.1 value⟩

end New.Selmer.ClassTransfer.Sextic.Ray.Principal
