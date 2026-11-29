import ReflectedCharacter
import TiedStability

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Selection

open NumberField Multiplicative
open New.Selmer.CriticalDepth.Seven Principal New.Selmer.ClassTransfer.Sextic.Ray.Action
open scoped Classical NumberField

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : Algebra E Ω := (Ω.fieldEmb E).toAlgebra

def alpha {A : Type*} [CommRing A] (ξ : A) := 75+15*ξ
def beta {A : Type*} [CommRing A] (ξ : A) := 68+247*ξ

abbrev w₀ := namedPlace marked
abbrev v₀ := sitePlace marked
abbrev P₀ := closureAt marked

def matchedFrob : character.ker := (chosen_frobenius .first true 0).choose

theorem matched_spec : IsFrob P₀ 2869771 matchedFrob ∧
    artinMap character.ker (rationalAt marked)=(matchedFrob⁻¹:character.ker) :=
  (chosen_frobenius .first true 0).choose_spec

def difference {f : Gal(Ω/E)} (hf : IsFrob P₀ v₀.q f) : inertiaGroup character.ker P₀ :=
  ⟨matchedFrob⁻¹*liftF marked hf,
    (matched_spec.1.mul_iff (q':=1) (τ:=matchedFrob⁻¹*liftF marked hf)).1
      (by rw [mul_one,mul_inv_cancel_left];exact liftF_isFrob marked hf)⟩

def offset {f : Gal(Ω/E)} (hf : IsFrob P₀ v₀.q f) := digit marked (difference hf)

variable {A : Type*} [CommRing A]

private theorem kernel_frob (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0) (t : Site → Bool → A)
    (μ : character.ker →* Multiplicative A) (m : Matches k ξ t μ)
    {f : Gal(Ω/E)} (hf : IsFrob P₀ v₀.q f) :
    (μ (liftF marked hf)).toAdd =
      -(alpha ξ*t .first true+beta ξ*t .first false)+t .first true*k (offset hf) := by
  have start := individual_of_matches k ξ cubic t μ m .first true 0 matchedFrob⁻¹ matched_spec.2
  rw [map_inv,toAdd_inv] at start
  change -(μ matchedFrob).toAdd =
    individual ξ .first true 0 (t .first true+t .first false) (ξ*t .first true+ξ^2*t .first false) at start
  rw [first_uniformiser k ξ cubic] at start
  have shift := digit_reads k ξ t μ m marked (difference hf)
  change (μ (matchedFrob⁻¹*liftF marked hf)).toAdd = (1*t .first true)*k (offset hf) at shift
  rw [map_mul,map_inv,toAdd_mul,toAdd_inv,one_mul] at shift
  unfold alpha beta
  linear_combination shift-start

/-- All four readings in the maintained local tie. The same tame multiplier and
the same lift offset appear on both sides. The conjugate inverse contributes
one minus sign to each of its readings. -/
theorem four_readings (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0)
    (t : Site → Bool → A) (μ : character.ker →* Multiplicative A) (m : Matches k ξ t μ)
    (z : Gal(Ω/E) → A) (restricts : ∀ h : character.ker, z h.val=(μ h).toAdd)
    {f : Gal(Ω/E)} (hf : IsFrob P₀ v₀.q f) :
    let x := t .first true
    let y := t .first false
    let d := k (tameDigit marked)
    let n := k (offset hf)
    let e := reflectionWeight ξ
    z (idOrConjInv true (lies marked).tameGenerator)=d*x ∧
    z (idOrConjInv true f) = -((alpha ξ-n)*x+beta ξ*y) ∧
    z (idOrConjInv false (lies marked).tameGenerator)= -(e*(d*y)) ∧
    z (idOrConjInv false f) = e*(beta (ξ^2)*x+(alpha (ξ^2)-n)*y) := by
  let ν := μ.comp mirrorKernel
  let t' := reflectedParameters ξ t
  have reflected : Matches k (ξ^2) t' ν := reflected_matches k ξ cubic t μ m
  have inverse (u : character.ker) : z (conjGal u.val)⁻¹= -(ν u).toAdd := by
    change z ((mirrorKernel u)⁻¹:character.ker).val = _
    rw [restricts,map_inv,toAdd_inv]
    rfl
  have one := digit_reads k ξ t μ m marked (tame marked)
  have two := kernel_frob k ξ cubic t μ m hf
  have three := digit_reads k (ξ^2) t' ν reflected marked (tame marked)
  have four := kernel_frob k (ξ^2) (square_root ξ cubic) t' ν reflected hf
  change (μ (tame marked).val).toAdd = (1*t .first true)*k (tameDigit marked) at one
  change (ν (tame marked).val).toAdd = (1*(reflectionWeight ξ*t .first false))*k (tameDigit marked) at three
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · change z (tame marked).val.val=_
    rw [restricts,one];ring
  · change z (liftF marked hf).val=_
    rw [restricts,two];ring
  · change z (conjGal (tame marked).val.val)⁻¹=_
    rw [inverse,three];ring
  · change z (conjGal (liftF marked hf).val)⁻¹=_
    rw [inverse,four]
    change -(-(alpha (ξ^2)*(reflectionWeight ξ*t .first false)+beta (ξ^2)*(reflectionWeight ξ*t .first true))+
      (reflectionWeight ξ*t .first false)*k (offset hf))=_
    ring

/-- The two sides of a finite-slope tie are exactly these two homogeneous
equations in the first-prime unit coordinates. -/
theorem pair_iff (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0) (t : Site → Bool → A)
    (μ : character.ker →* Multiplicative A) (m : Matches k ξ t μ) (z : Gal(Ω/E) → A)
    (restricts : ∀ h : character.ker, z h.val=(μ h).toAdd) {f : Gal(Ω/E)} (hf : IsFrob P₀ v₀.q f) (s : A) :
    (∀ b, z (idOrConjInv b (lies marked).tameGenerator)=s*z (idOrConjInv b f)) ↔
    let x := t .first true
    let y := t .first false
    let u := k (tameDigit marked)-s*k (offset hf)
    (u+s*alpha ξ)*x+s*beta ξ*y=0 ∧ s*beta (ξ^2)*x+(u+s*alpha (ξ^2))*y=0 := by
  obtain ⟨u,f1,v,f2⟩ := four_readings k ξ cubic t μ m z restricts hf
  dsimp only
  constructor
  · intro h
    have a := h true
    have b := h false
    rw [u,f1] at a
    rw [v,f2] at b
    refine ⟨by linear_combination a,?_⟩
    apply (reflection_weight_unit ξ cubic).mul_right_injective
    dsimp only
    linear_combination -b
  · rintro ⟨a,b⟩ side
    cases side
    · rw [v,f2];linear_combination -(reflectionWeight ξ)*b
    · rw [u,f1];linear_combination a

end New.Selmer.ClassTransfer.Sextic.Ray.Selection
