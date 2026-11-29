import TwoSurvivingSlopes
import NumericIndividual

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Selection.Both

open Function NumberField Multiplicative New.Selmer.CriticalDepth New.Selmer.CriticalDepth.Seven
open Principal New.Selmer.ClassTransfer.Sextic.Ray.Action
open scoped Classical NumberField New.Selmer.DatumAudit.Cubic

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : Algebra E Ω := (Ω.fieldEmb E).toAlgebra

abbrev slot (s : Site) : Position := (s,true,0)

def matched (s : Site) : character.ker := (chosen_frobenius s true 0).choose

theorem match_at (s : Site) : IsFrob (closureAt (slot s)) s.q (matched s) ∧
    artinMap character.ker (rationalAt (slot s))=((matched s)⁻¹:character.ker) :=
  (chosen_frobenius s true 0).choose_spec

def liftDiff (s : Site) {f : Gal(Ω/E)}
    (hf : IsFrob (closureAt (slot s)) (sitePlace (slot s)).q f) :
    inertiaGroup character.ker (closureAt (slot s)) :=
  ⟨(matched s)⁻¹*liftF (slot s) hf,
   ((match_at s).1.mul_iff (q':=1) (τ:=(matched s)⁻¹*liftF (slot s) hf)).1
     (by rw [mul_one,mul_inv_cancel_left];exact liftF_isFrob (slot s) hf)⟩

def shift (s : Site) {f : Gal(Ω/E)}
    (hf : IsFrob (closureAt (slot s)) (sitePlace (slot s)).q f) :=
  digit (slot s) (liftDiff s hf)

variable {A : Type*} [CommRing A]

private theorem mod_bound (k : ZMod 289 →+* A) : (289:A)=0 := by
  simpa only [map_ofNat,map_zero] using congrArg k (show (289:ZMod 289)=0 by decide)

private theorem negative_of_parts (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0) (x y : A) :
    negativePart ξ (x+y) (ξ*x+ξ^2*y)=y := by
  have inverse : 96*(ξ^2-ξ)*(ξ^2-ξ)=1 := by
    linear_combination (96*ξ^2-288*ξ+288)*cubic-mod_bound k
  calc _ = (96*(ξ^2-ξ)*(ξ^2-ξ))*y := by unfold negativePart;ring
       _ = _ := by rw [inverse,one_mul]

private theorem pos_of_parts (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0)
    (s : Site) (z w x y : A) (h0 : pairValue s 0 z w=x+y) (h1 : pairValue s 1 z w=ξ*x+ξ^2*y) :
    individual ξ s true 0 z w=x := by
  simp only [individual,h0,h1,negative_of_parts k ξ cubic x y]
  change 1*(x+y-y)=x
  ring

private theorem kernel_frob (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0)
    (t : Site → Bool → A) (μ : character.ker →* Multiplicative A) (m : Matches k ξ t μ)
    (s : Site) {f : Gal(Ω/E)} (hf : IsFrob (closureAt (slot s)) (sitePlace (slot s)).q f) :
    (μ (liftF (slot s) hf)).toAdd =
      -individual ξ s true 0 (Z t .first) (W ξ t .first)+t s true*k (shift s hf) := by
  have base := individual_of_matches k ξ cubic t μ m s true 0 (matched s)⁻¹ (match_at s).2
  rw [map_inv,toAdd_inv] at base
  have diff := digit_reads k ξ t μ m (slot s) (liftDiff s hf)
  change (μ ((matched s)⁻¹*liftF (slot s) hf)).toAdd=(1*t s true)*k (shift s hf) at diff
  rw [map_mul,map_inv,toAdd_mul,toAdd_inv,one_mul] at diff
  linear_combination diff-base

/-- Both genuine conjugate tests, expressed in the two same integral sum coordinates at either
prime. The generator digit is a unit and the offset is that of the actual arithmetic lift. -/
theorem scaled_sum_equations (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0)
    (t : Site → Bool → A) (μ : character.ker →* Multiplicative A) (m : Matches k ξ t μ)
    (z : Gal(Ω/E) → A) (restricts : ∀ h : character.ker, z h.val=(μ h).toAdd)
    (s : Site) {f : Gal(Ω/E)} (hf : IsFrob (closureAt (slot s)) (sitePlace (slot s)).q f)
    (lead u : A) :
    (∀ b, lead*z (idOrConjInv b (lies (slot s)).tameGenerator)=u*z (idOrConjInv b f)) ↔
      let d := k (tameDigit (slot s))
      let n := k (shift s hf)
      (lead*d)*Z t s=u*(n*Z t s-pairValue s 0 (Z t .first) (W ξ t .first)) ∧
      (lead*d)*W ξ t s=u*(n*W ξ t s-pairValue s 1 (Z t .first) (W ξ t .first)) := by
  let e := reflectionWeight ξ
  let c := pairValue s 0 (Z t .first) (W ξ t .first)
  let v := pairValue s 1 (Z t .first) (W ξ t .first)
  obtain ⟨⟨X,Y⟩, parts⟩ := (coordinates_bijective k ξ cubic).2 (c,v)
  obtain ⟨h0,h1⟩ := Prod.mk.inj parts
  change X+Y=c at h0
  change ξ*X+ξ^2*Y=v at h1
  let ν := μ.comp mirrorKernel
  let t' := reflectedParameters ξ t
  have ref := reflected_matches k ξ cubic t μ m
  have fourth : (ξ^2)^2=ξ := by linear_combination (ξ^2-ξ)*cubic
  have zref : Z t' .first=e*Z t .first := by unfold Z t' reflectedParameters e;simp;ring
  have wref : W (ξ^2) t' .first=e*W ξ t .first := by
    unfold W t' reflectedParameters e;rw [fourth];simp;ring
  have lin (i : Fin 3) : pairValue s i (Z t' .first) (W (ξ^2) t' .first) =
      e*pairValue s i (Z t .first) (W ξ t .first) := by rw [zref,wref];unfold pairValue;ring
  have pos := pos_of_parts k ξ cubic s _ _ X Y h0.symm h1.symm
  have neg := pos_of_parts k (ξ^2) (square_root ξ cubic) s (Z t' .first) (W (ξ^2) t' .first)
    (e*Y) (e*X) (by rw [lin];change e*c=_;rw [←h0];ring)
    (by rw [lin,fourth];change e*v=_;rw [←h1];ring)
  have normal (g : character.ker) : z (conjGal g.val)⁻¹= -(ν g).toAdd := by
    change z ((mirrorKernel g)⁻¹:character.ker).val=_
    rw [restricts,map_inv,toAdd_inv]
    rfl
  let d := k (tameDigit (slot s))
  let n := k (shift s hf)
  have directT : z (idOrConjInv true (lies (slot s)).tameGenerator)=t s true*d := by
    have h := base_tame_reading k ξ t μ m z restricts (slot s)
    change z (lies (slot s)).tameGenerator=(1*t s true)*d at h
    exact h.trans (by rw [one_mul])
  have directF : z (idOrConjInv true f)= -X+t s true*n := by
    change z (liftF (slot s) hf).val=_
    rw [restricts,kernel_frob k ξ cubic t μ m s hf,pos]
  have reflT : z (idOrConjInv false (lies (slot s)).tameGenerator)= -(e*(t s false*d)) := by
    change z (conjGal (tame (slot s)).val.val)⁻¹=_
    rw [normal]
    have h := digit_reads k (ξ^2) t' ν ref (slot s) (tame (slot s))
    change (ν (tame (slot s)).val).toAdd=(1*(e*t s false))*d at h
    rw [h];ring
  have reflF : z (idOrConjInv false f)= -(e*(-Y+t s false*n)) := by
    change z (conjGal (liftF (slot s) hf).val)⁻¹=_
    rw [normal,kernel_frob k (ξ^2) (square_root ξ cubic) t' ν ref s hf,neg]
    change -(-(e*Y)+(e*t s false)*n)=_
    ring
  change _ ↔ (lead*d)*Z t s=u*(n*Z t s-c) ∧ (lead*d)*W ξ t s=u*(n*W ξ t s-v)
  rw [←h0,←h1]
  let x := t s true
  let y := t s false
  change _ ↔ (lead*d)*(x+y)=u*(n*(x+y)-(X+Y)) ∧
    (lead*d)*(ξ*x+ξ^2*y)=u*(n*(ξ*x+ξ^2*y)-(ξ*X+ξ^2*Y))
  constructor
  · intro both
    have a := both true
    have b := both false
    rw [directT,directF] at a
    rw [reflT,reflF] at b
    change lead*(x*d)=u*(-X+x*n) at a
    have b' : lead*(y*d) = u*(-Y+y*n) := by
      apply (reflection_weight_unit ξ cubic).mul_right_injective
      change e*(lead*(y*d))=e*(u*(-Y+y*n))
      linear_combination -b
    constructor
    · linear_combination a+b'
    · linear_combination ξ*a+ξ^2*b'
  · rintro ⟨a,b⟩
    have eq : ((lead*d)*x,(lead*d)*y)=(u*(n*x-X),u*(n*y-Y)) := by
      apply (coordinates_bijective k ξ cubic).1
      apply Prod.ext
      · dsimp only;linear_combination a
      · dsimp only;linear_combination b
    obtain ⟨xx,yy⟩ := Prod.mk.inj eq
    intro bit
    cases bit
    · rw [reflT,reflF]
      change lead*(-(e*(y*d)))=u*(-(e*(-Y+y*n)))
      linear_combination -e*yy
    · rw [directT,directF]
      change lead*(x*d)=u*(-X+x*n)
      linear_combination xx

theorem sum_equations (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0)
    (t : Site → Bool → A) (μ : character.ker →* Multiplicative A) (m : Matches k ξ t μ)
    (z : Gal(Ω/E) → A) (restricts : ∀ h : character.ker, z h.val=(μ h).toAdd)
    (s : Site) {f : Gal(Ω/E)} (hf : IsFrob (closureAt (slot s)) (sitePlace (slot s)).q f)
    (u : A) :
    (∀ b, z (idOrConjInv b (lies (slot s)).tameGenerator)=u*z (idOrConjInv b f)) ↔
      let d := k (tameDigit (slot s))
      let n := k (shift s hf)
      d*Z t s=u*(n*Z t s-pairValue s 0 (Z t .first) (W ξ t .first)) ∧
      d*W ξ t s=u*(n*W ξ t s-pairValue s 1 (Z t .first) (W ξ t .first)) := by
  simpa only [one_mul] using scaled_sum_equations k ξ cubic t μ m z restricts s hf 1 u

end New.Selmer.ClassTransfer.Sextic.Ray.Selection.Both
