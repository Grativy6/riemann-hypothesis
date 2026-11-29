import RotatingIdeles
import StrictSeventeen

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Action

open Function NumberField Multiplicative New.Selmer.CriticalDepth New.Selmer.CriticalDepth.Seven
open Principal
open scoped Classical NumberField

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide

variable {A : Type*} [CommRing A]

private def times (d : A) : Multiplicative A →* Multiplicative A where
  toFun x := ofAdd (d*x.toAdd)
  map_one' := by change d*0=0;exact mul_zero _
  map_mul' x y := by change d*(x.toAdd+y.toAdd)=d*x.toAdd+d*y.toAdd;exact mul_add ..

private theorem exponent (k : ZMod 289 →+* A) (c : Multiplicative A) : c^(17^2)=1 := by
  have kill : (289:A)=0 := by
    simpa only [map_ofNat,map_zero] using congrArg k (show (289:ZMod 289)=0 by decide)
  apply Multiplicative.toAdd.injective
  change (289:ℕ) • c.toAdd=0
  simp [nsmul_eq_mul,kill]

/-- An actual global ray character reads conjugation by the inverse scalar of
the measured root rotation. This follows for every element of the sextic kernel
from local agreement and uniqueness, without supplying a continuity hypothesis. -/
theorem character_forward (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0)
    (t : Site → Bool → A) (μ : character.ker →* Multiplicative A) (m : Matches k ξ t μ)
    (g : Gal(Ω/E)) (h : character.ker) :
    (μ (NormalizedReturn.conjugate character g h)).toAdd=weight ξ false (step g)*(μ h).toAdd := by
  let d := weight ξ false (step g)
  let f := (times d).comp ((productReading (localReadings k ξ t)).comp (idelesUnitOff S17).subtype)
  let left := μ.comp (MulAut.conjNormal g).toMonoidHom
  let right := (times d).comp μ
  have one : Agrees S17 f left := by
    intro v a matched
    change μ (NormalizedReturn.conjugate character g a) = ofAdd (d*(productReading (localReadings k ξ t) v.val).toAdd)
    rw [m ⟨_,forward_allowed (onField g) v.property⟩ _ (conjugate_artin g a v.val matched)]
    apply Multiplicative.toAdd.injective
    exact forward_pair k ξ cubic t g v.val
  have two : Agrees S17 f right := fun v a matched ↦ congrArg (times d) (m v a matched)
  have eq : left=right := agreement_unique 2 (exponent k) one two
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun eq h)

/-- Exact criterion for an arbitrary choice of signs, also when the coefficient
ring has zero divisors: the scalar discrepancy must annihilate the image. -/
theorem normalized_iff_discrepancy (k : ZMod 289 →+* A) (r : SourceRing →+* A)
    (γ : Gal(Ω/E)) (marker : character γ=xi) (ξ : A) (cubic : ξ^2+ξ+1=0)
    (t : Site → Bool → A) (μ : character.ker →* Multiplicative A) (m : Matches k ξ t μ) :
    (∃! z : Gal(Ω/E) → A, (∀ g h, z (g*h)=z g+r (character g)*z h) ∧
      z γ=0 ∧ ∀ h : character.ker, z h.val=(μ h).toAdd) ↔
    ∀ h : character.ker, (weight ξ false (step γ)-r xi)*(μ h).toAdd=0 := by
  rw [← NormalizedReturn.sextic_iff k r γ marker μ]
  simp only [character_forward k ξ cubic t μ m,marker,sub_mul,sub_eq_zero]

/-- Orient the local weight relative to the original coefficient action and
the image of root zero under the chosen generator. -/
def aligned (r : SourceRing →+* A) (γ : Gal(Ω/E)) : A :=
  if step γ=1 then (r xi)^2 else r xi

theorem aligned_weight (r : SourceRing →+* A) (γ : Gal(Ω/E)) (marker : character γ=xi) :
    (aligned r γ)^2+aligned r γ+1=0 ∧ weight (aligned r γ) false (step γ)=r xi := by
  have cubic : (r xi)^2+r xi+1=0 := by simpa using congrArg r xi_poly
  have cube : (r xi)^3=1 := by linear_combination (r xi-1)*cubic
  have fourth : (r xi)^4=r xi := by rw [show 4=3+1 by decide,pow_succ,cube,one_mul]
  have nz : step γ≠0 := step_ne_zero γ (marker ▸ xi_primitive.ne_one (by decide))
  generalize h : step γ=d at *
  have D : d=1 ∨ d=2 := by omega
  rcases D with rfl|rfl
  · simp [aligned,h,weight,← pow_mul,fourth]
    linear_combination cubic
  · simp [aligned,h,weight,cubic]

end New.Selmer.ClassTransfer.Sextic.Ray.Action
