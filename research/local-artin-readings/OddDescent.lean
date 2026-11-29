import New.Congruences.Selmer.StickelbergerSystems
import Lib.ClassField.Global.AlbertBrauerHasseNoether

noncomputable section

namespace New

open scoped NumberField Classical
open Valued QZChar Subgroup

set_option maxHeartbeats 700000 in
/-- An odd-exponent anticyclotomic character descends from the norm-one torus when
its local components kill the indicated ray subgroup. For exponent 2d+1, raising
to d+1 undoes the squaring introduced by the norm-one map. -/
theorem isFromU1_of_local_character {E C : Type} [Field E] [EmbeddedNumberField E]
    [NumberField.IsCMField E] [CommGroup C] (θ : Gal(Ω/E) →* C)
    (lc : IsLocallyConstant θ) (d : ℕ) (expn : ∀ g, θ g^(2*d+1)=1)
    (anti : ∀ g, θ (conjGal g)=(θ g)⁻¹) (S I : Set (FinPlace E))
    (atS : ∀ v ∈ S.conjClosure, ∀ g ∈ decompGroup Gal(Ω/E) (placeOver v), θ g=1)
    (offI : ∀ v ∉ I ∪ S.conjClosure, ∀ g ∈ inertiaGroup Gal(Ω/E) (placeOver v), θ g=1)
    (ray : ∀ v ∈ I \ S.conjClosure, ∀ u : (LocField v)ˣ, Valued.v u.val=1 →
      Valued.v (u.val-1)<1 → ∃ b, b^(2*d+1)=u) : IsFromU1 S I θ := by
  let G := Gal(Ω/E)
  have closed : IsClosed (θ.ker : Set G) := (lc.isClopen_fiber 1).1
  let lift : TopologicalAbelianization G →* C :=
    QuotientGroup.lift _ θ (closure_minimal
      (Group.Abelianization.commutator_le_ker θ) closed)
  let η := (powMonoidHom (d+1) : C →* C).comp (lift.comp (artinMap G))
  refine ⟨lc,η,?_,?_,?_⟩
  · intro x
    have pr : artinMap G (principalIdele x)=1 :=
      artinMap_principalIdele_eq_one_of_isTotallyPositive
        (Cohomology.isTotallyPositive_of_isTotallyComplex x.val)
    change (lift (artinMap G (principalIdele x)))^(d+1)=1
    rw [pr,map_one,one_pow]
  · intro a hu hi
    suffices zero : lift (artinMap G a)=1 by
      change (lift (artinMap G a))^(d+1)=1
      rw [zero,one_pow]
    change Additive.ofMul (lift (artinMap G a))=0
    apply QZ.eq_zero_of_forall_hom_eq_zero
    intro u
    let f := u.toMultiplicativeRight
    let χ : QZChar G := ⟨fun g ↦ (f (θ g)).toAdd,
      (lc.comp (fun c ↦ (f c).toAdd)).continuous, by simp⟩
    have read (z : TopologicalAbelianization G) : f (lift z)=abelianLift χ z := by
      obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective z
      rfl
    change f (lift (artinMap G a))=1
    rw [read,abelianLift_artinMap_eq_finprod]
    apply finprod_eq_one_of_forall_eq_one
    intro v
    by_cases vs : v ∈ S.conjClosure
    · apply (v.isPlaceOver_placeOver.artinAt_trivial_iff_decompGroup_le χ).2 _ (ideleAt v a)
      intro g hg
      change f (θ g)=1
      rw [atS v vs g hg,map_one]
    · have unit : Valued.v (ideleAt v a).val=1 := mem_idelesUnitOff.1 hu v vs
      by_cases vi : v ∈ I
      · obtain ⟨b,hb⟩ := ray v ⟨vi,vs⟩ (ideleAt v a) unit (hi v ⟨vi,vs⟩)
        obtain ⟨g, -, rep⟩ : ∃ g ∈ decompGroup G (placeOver v),
            toHom χ g = abelianLift χ (artinAt G v b) :=
          (v.isPlaceOver_placeOver.range_abelianLift_comp_artinAt χ).le ⟨b,rfl⟩
        rw [←hb,map_pow,map_pow]
        change (abelianLift χ (artinAt G v b))^(2*d+1)=1
        rw [←rep]
        change (f (θ g))^(2*d+1)=1
        rw [←map_pow,expn,map_one]
      · apply (v.isPlaceOver_placeOver.artinAt_units_trivial_iff_inertiaGroup_le χ).2 _ _ unit
        intro g hg
        change f (θ g)=1
        rw [offI v (fun h ↦ h.elim vi vs) g hg,map_one]
  · intro x g hx
    change θ g=(lift (artinMap G (x/star x)))^(d+1)
    rw [map_div,hx,artinMap_star g hx,map_div]
    change θ g=(θ g/θ (conjGal g))^(d+1)
    rw [anti,div_inv_eq_mul,←pow_two,←pow_mul,
      show 2*(d+1)=(2*d+1)+1 by omega,pow_succ,expn,one_mul]

end New
