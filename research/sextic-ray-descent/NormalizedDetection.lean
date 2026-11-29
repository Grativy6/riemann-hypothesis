import SeventeenDescent
import NamedDatum

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic

open NumberField Matrix.Module Subgroup OddPart
open New.Selmer.CriticalDepth New.Selmer.CriticalDepth.Seven
open scoped Classical NumberField

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide

private theorem quotient_coordinates (γ g : Gal(Ω/E)) (nontriv : character γ≠1) :
    character g=1 ∨ character g=character γ ∨ character g=character γ^2 := by
  by_cases trivial : character g=1
  · exact Or.inl trivial
  right
  have poly (x : SourceRing) (cube : x^3=1) (nz : x≠1) : x^2+x+1=0 := by
    apply (mul_eq_zero.1 (show (x-1)*(x^2+x+1)=0 by linear_combination cube)).resolve_left (sub_ne_zero.2 nz)
  have a := poly (character g) (value_cube g) trivial
  have b := poly (character γ) (value_cube γ) nontriv
  have product : (character g-character γ)*(character g-character γ^2)=0 := by
    linear_combination a-character g*b+value_cube γ
  simpa only [mul_eq_zero,sub_eq_zero] using product

/-- Restriction to the kernel and the value at one element of nontrivial cubic
character determine a normalized cocycle. The three coset representatives are explicit. -/
theorem cocycle_zero_of_restriction {O B : Type} [CommRing O] [AddCommGroup B] [Module O B]
    (ρ : Gal(Ω/E) →* Matrix Unit Unit O) {z : Gal(Ω/E) → Unit → B} (γ : Gal(Ω/E))
    (nontriv : character γ≠1) (coc : ∀ g h, z (g*h)=z g+ρ g • z h)
    (normalized : z γ=0) (restricted : ∀ k : character.ker, z k.val=0) : z=0 := by
  funext g
  obtain ⟨y,hy,dead⟩ : ∃ y : Gal(Ω/E), character g=character y ∧ z y=0 := by
    rcases quotient_coordinates γ g nontriv with a | a | a
    · exact ⟨1,a.trans (map_one _).symm,by simpa using restricted 1⟩
    · exact ⟨γ,a,normalized⟩
    · exact ⟨γ^2,a.trans (map_pow _ _ _).symm,by simp [pow_two,coc,normalized]⟩
  have inKer : g/y ∈ character.ker := by
    change character (g*y⁻¹)=1
    rw [map_mul,hy,←map_mul,mul_inv_cancel,map_one]
  calc z g = z ((g/y)*y) := by rw [div_mul_cancel]
       _ = 0 := by rw [coc,dead,smul_zero,add_zero,restricted ⟨_,inKer⟩]

/-- In the actual scalar Selmer module at finite level, each normalized cocycle
is determined by its restriction to the inertia groups above the allowed places.
The class-group calculation removes every unramified 17-primary character. -/
theorem selmer_inertia_detects {O : Type} [CommRing O] (e : SourceRing →+* O)
    (n : ℕ) (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix Unit Unit O))
    (γ : Gal(Ω/E)) (nontriv : character γ≠1) (normalize : Finsupp.single γ 1 ∈ L)
    {z : Gal(Ω/E) → Unit → QuotSpan ((17:O)^n)}
    (hz : z ∈ selmerModule (DatumAudit.lineRep (e.toMonoidHom.comp character)) S L _)
    (measure : ∀ v : FinPlace F, v.below E ∈ S → ∀ g ∈ inertiaGroup character.ker (placeOver v),
      z g.val=0) : z=0 := by
  obtain ⟨coc,unr,relations,lc⟩ := mem_selmerModule_iff.1 hz
  have normal : z γ=0 := by simpa using mem_obeying.1 relations (Finsupp.single γ 1) normalize
  apply cocycle_zero_of_restriction _ γ nontriv coc normal
  let x (g : character.ker) := z g.val
  let above := {v : FinPlace F | v.below E ∈ S}
  have hom : IsUnramifiedTorsionHom above (17^n) x := {
    isLocallyConstant := lc.comp_continuous continuous_subtypeVal
    map_mul := fun g h ↦ by
      have one : DatumAudit.lineRep (e.toMonoidHom.comp character) g.val=1 := by
        rw [DatumAudit.lineRep_scalar]
        simp [show character g.val=1 from g.property]
      change z (g.val*h.val)=z g.val+z h.val
      rw [coc,one,one_smul]
    nsmul_eq_zero := fun g ↦ by
      funext i
      exact nsmul_quot_eq_zero (by simp) (z g.val i)
    unramified := fun v hv g hg ↦ unr g.val
      ⟨v.below E,hv,placeOver v,v.isPlaceOver_placeOver.isPlaceOver_below,hg⟩ }
  exact fun g ↦ congrFun (inertia_detects above n hom measure) g

end New.Selmer.ClassTransfer.Sextic
