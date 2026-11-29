import FullRay

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete

open Function NumberField Multiplicative Matrix.Module New.Selmer.CriticalDepth New.Selmer.CriticalDepth.Seven
open Principal New.Selmer.ClassTransfer.Sextic.Ray.Action Both Module
open scoped Classical NumberField New.Selmer.DatumAudit.Cubic

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : Algebra E Ω := (Ω.fieldEmb E).toAlgebra

variable {O : CoeffRing 17} {S : Finset (FinPlace E)} {γ₀ : Gal(Ω/E)}
  (T : SelmerDatum 17 S γ₀ O.val Unit) (e : SourceRing →+* O.val)
  (rho : T.ρ=DatumAudit.lineRep (e.toMonoidHom.comp character))
  (marker : character T.γ=xi) {v5 : FinPlace E} (five : v5 ∈ placesDividing E 5)
  (shape : S=insert v5 (placesDividing E 17).toFinite.toFinset) (strict : ∀ w, T.Z w=⊥)

def same_class (c : Gal(Ω/E) → Unit → Level O) (g : Gal(Ω/E)) := c g ()

theorem as_line (c : Gal(Ω/E) → Unit → Level O) : (fun g (_ : Unit) ↦ same_class c g)=c :=
  funext₂ fun g i ↦ by cases i;rfl

def tameRead (s : Site) : ModuleAt T →ₗ[O.val] (Bool × Unit → Level O) :=
  (evalConjPair (lies (slot s)).tameGenerator).comp (ModuleAt T).subtype

include rho marker five shape strict in
theorem no_invisible (s : Site) {z : Gal(Ω/E) → Level O}
    (mem : (fun g (_ : Unit) ↦ z g) ∈ ModuleAt T)
    (quiet : ∀ b, z (idOrConjInv b (lies (slot s)).tameGenerator)=0) : z=0 := by
  let k := modMap O
  let r := (reduce O).comp e
  let ξ := aligned r T.γ
  have cubic := (aligned_weight r T.γ marker).1
  obtain ⟨_,_,t,μ,_,_,m,law⟩ := every_class_realizes T e rho marker five shape strict mem
  obtain ⟨a,b⟩ := tame_sides k ξ cubic t μ m z law.2.2 s
  have du := (tame_digit_unit (slot s)).map k
  have eunit := reflection_weight_unit ξ cubic
  rw [quiet true] at a
  rw [quiet false] at b
  have x := du.mul_left_injective (a.symm.trans (zero_mul _).symm)
  have y0 : reflectionWeight ξ*(t s false*k (tameDigit (slot s)))=0 := neg_eq_zero.1 b.symm
  have y1 := eunit.mul_right_injective (y0.trans (mul_zero _).symm)
  have y := du.mul_left_injective (y1.trans (zero_mul _).symm)
  apply zero_of_site k r T.γ marker t μ m z law s
  intro bit
  cases bit <;> assumption

include rho marker five shape strict in
theorem tame_bijective (s : Site) : Bijective (tameRead T s) := by
  constructor
  · apply LinearMap.ker_eq_bot.1
    apply eq_bot_iff.2
    intro c hc
    have mem : (fun g (_ : Unit) ↦ same_class c.val g) ∈ ModuleAt T := (as_line c.val).symm ▸ c.property
    have z0 := no_invisible T e rho marker five shape strict s mem (fun b ↦ congrFun (LinearMap.mem_ker.1 hc) (b,()))
    apply (Submodule.mem_bot O.val).2
    apply Subtype.ext
    funext g i
    cases i
    exact congrFun z0 g
  · intro y
    obtain ⟨_,_,w,_,_,mem,values⟩ := prescribed_pair T e rho marker five shape s (fun b ↦ y (b,()))
    refine ⟨⟨fun g (_ : Unit) ↦ w g,mem⟩,funext ?_⟩
    rintro ⟨b,⟨⟩⟩
    exact (values b).symm

include rho marker five shape strict in
/-- Either prime's two actual tame readings are coordinates on the *entire* module. -/
noncomputable def readoutEquiv (s : Site) : ModuleAt T ≃ₗ[O.val] (Bool × Unit → Level O) :=
  LinearEquiv.ofBijective _ (tame_bijective T e rho marker five shape strict s)

include rho marker five shape strict in
theorem full_length : length O.val (ModuleAt T)=4*IsDiscreteValuationRing.addVal O.val (17:O.val) := by
  rw [(readoutEquiv T e rho marker five shape strict .first).length_eq]
  have len : length O.val (Level O)=IsDiscreteValuationRing.addVal O.val ((17:O.val)^2) :=
    Ring.ord_eq_addVal _
  rw [length_pi_of_fintype]
  simp [len,nsmul_eq_mul]
  ring

end New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete
