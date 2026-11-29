import NormalizedReturn
import SymbolTransport

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Action

open Function NumberField Multiplicative New.Selmer.CriticalDepth.Seven
open scoped Classical NumberField

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide

/-- The actual quadratic-base element restricted to the sextic, viewed over the rationals. -/
def onField (g : Gal(Ω/E)) : G := (g.restrictNormal F).restrictScalars ℚ

/-- Measure the signed third-turn by the image of the labelled root zero. -/
def step (g : Gal(Ω/E)) : Fin 3 := permEquiv (onField g) 0

private theorem cycle_test : ∀ p : Equiv.Perm (Fin 3), p^3=1 → p=assignment true (p 0) := by decide

theorem permutation (g : Gal(Ω/E)) : permEquiv (onField g)=assignment true (step g) := by
  apply cycle_test
  have card : Nat.card H=3 := (IsGalois.card_aut_eq_finrank E F).trans degree_over_quadratic
  have cube : (g.restrictNormal F)^3=1 := by rw [← card];exact pow_card_eq_one'
  let f : H →* Equiv.Perm (Fin 3) := permEquiv.toMonoidHom.comp (AlgEquiv.restrictScalarsHom ℚ)
  change (f (g.restrictNormal F))^3=1
  rw [← map_pow,cube,map_one]

theorem step_ne_zero (g : Gal(Ω/E)) (nontrivial : character g≠1) : step g≠0 := by
  intro zero
  apply nontrivial
  apply (kernel_iff_fixes_roots g).2
  intro a
  let x : F := ⟨a.val,IntermediateField.subset_adjoin E _ a.property⟩
  have eq : onField g=1 := by
    apply permEquiv.injective
    rw [permutation,zero,map_one]
    decide
  have fixed : (g.restrictNormal F) x=x := DFunLike.congr_fun eq x
  exact ((g.restrictNormal_commutes F x).symm).trans (congrArg (algebraMap F Ω) fixed)

def forward (σ : G) : (𝔸f F)ˣ →* (𝔸f F)ˣ := Units.map (adeleMap σ.toRingHom).toMonoidHom

theorem forward_allowed (σ : G) {x : (𝔸f F)ˣ} (allowed : x ∈ idelesUnitOff S17) :
    forward σ x ∈ idelesUnitOff S17 := by
  apply mem_idelesUnitOff.2
  intro w outside
  let u := w.comap σ.toRingHom
  have away : u ∉ S17 := by
    intro above
    apply outside
    change (17:𝓞 F) ∈ u.asIdeal at above
    change (17:𝓞 F) ∈ w.asIdeal
    have mapped := (FinPlace.mem_comap σ.toRingHom (w:=w) (x:=(17:𝓞 F))).1 above
    simpa only [map_ofNat] using mapped
  change Valued.v (adeleMap σ.toRingHom x.val w)=1
  rw [adeleMap_apply σ.toRingHom (u:=u) rfl,v_locMap_eq_of_surjective _ rfl σ.surjective]
  exact (mem_idelesUnitOff.1 allowed) u away

/-- Transport over the same field automorphism acts on the global Artin class
by conjugation by the same Galois element. -/
theorem conjugate_artin (g : Gal(Ω/E)) (h : character.ker) (x : (𝔸f F)ˣ)
    (marked : artinMap character.ker x=h) :
    artinMap character.ker (forward (onField g) x)=NormalizedReturn.conjugate character g h := by
  apply transport_class (onField g).toRingEquiv marked g.symm.toRingHom
  · intro a
    apply g.injective
    change g (g.symm ((algebraMap F Ω) a))=g ((algebraMap F Ω) ((g.restrictNormal F).symm a))
    rw [AlgEquiv.apply_symm_apply]
    have eq := g.restrictNormal_commutes F ((g.restrictNormal F).symm a)
    rw [AlgEquiv.apply_symm_apply] at eq
    exact eq
  · intro z
    change g.symm ((g*h.val*g⁻¹) z)=h.val (g.symm z)
    simp [AlgEquiv.mul_apply]

end New.Selmer.ClassTransfer.Sextic.Ray.Action
