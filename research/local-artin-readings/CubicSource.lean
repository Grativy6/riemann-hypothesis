import CubicConjugation
import FiveUnits
import OddDescent

noncomputable section

namespace New.Selmer.CriticalDepth.Seven

open Polynomial IsLocalRing
open scoped Classical
private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : Algebra E Ω := (Ω.fieldEmb E).toAlgebra
private local instance : Fact (((form E).map (algebraMap E Ω)).Splits) := ⟨IsAlgClosed.splits _⟩

private abbrev U := rootsOfUnity 3 SourceRing
private def rootChar : Gal(Ω/E) →* U := characterEquiv.toMonoidHom.comp (Gal.restrict (form E) Ω)
private def value : U →* SourceRing := (Units.coeHom SourceRing).comp (rootsOfUnity 3 SourceRing).subtype
private theorem val_inj : Function.Injective value := fun _ _ h ↦ Subtype.ext (Units.ext h)
private theorem val_eq (g : Gal(Ω/E)) : value (rootChar g)=character g := rfl
private theorem root_cube (g : Gal(Ω/E)) : rootChar g^3=1 := by
  apply val_inj
  rw [map_pow,map_one,val_eq,value_cube]

/-- The actual character on the three roots of T³−5T−5 has the project's norm-one-torus
idele witness, with strict places over 17 and the singleton modulus above five. -/
theorem character_from_U1 {v : FinPlace E} (hv : v ∈ placesDividing E 5) :
    IsFromU1 (placesDividing E 17) {v} character := by
  have lc : IsLocallyConstant rootChar :=
    IsLocallyConstant.desc rootChar value locally_constant val_inj
  have source : IsFromU1 (placesDividing E 17) {v} rootChar := by
    apply isFromU1_of_local_character rootChar lc 1 root_cube
    · intro g
      have hi : rootChar ((conjGal g)⁻¹)=rootChar g := val_inj (conjugate_inverse g)
      simpa using (congrArg Inv.inv (by simpa only [map_inv] using hi :
        (rootChar (conjGal g))⁻¹=rootChar g))
    · intro w hw g hg
      have above : w ∈ placesDividing E 17 := hw.elim id (fun h ↦ star_mem_placesDividing.1 h)
      apply val_inj
      rw [map_one,val_eq]
      exact trivial_at_seventeen w.isPlaceOver_placeOver above g hg
    · intro w hw g hg
      have away : w ∉ placesDividing E 5 := fun h ↦ hw (Or.inl ((Set.mem_singleton_iff).2 (unique_five h hv)))
      apply val_inj
      rw [map_one,val_eq]
      exact unramified_away_five _ (w.isPlaceOver_placeOver.valuation_natCast_eq_one_iff.2 away) g hg
    · rintro w ⟨hw,-⟩ u hu close
      obtain rfl : w=v := hw
      exact cube_at_five hv u hu close
  exact source.map value

/-- Both normalizing factors are units. Their product is the integer three. -/
theorem normalizing_units : IsUnit (xi-1) ∧ IsUnit (xi^2-1) := by
  have three : IsUnit (3:SourceRing) := by
    apply (residue_ne_zero_iff_isUnit _).1
    rw [map_ofNat]
    exact fun h ↦ (by decide : ¬17∣3) ((CharP.cast_eq_zero_iff _ 17 3).1 h)
  have product : (xi-1)*(xi^2-1)=(3:SourceRing) := by
    linear_combination xi_primitive.pow_eq_one-xi_poly
  exact IsUnit.mul_iff.1 (product.symm ▸ three)

/-- On a single inertia element above five the character attains the specified
primitive root, in the same datum that has the idelic witness. -/
theorem normalized_source :
    ∃ v ∈ placesDividing E 5, ∃ γ ∈ inertiaGroup Gal(Ω/E) (placeOver v),
      character γ=xi ∧ IsFromU1 (placesDividing E 17) {v} character ∧
      IsUnit (character γ-1) ∧ IsUnit ((character γ)^2-1) := by
  obtain ⟨v,hv,g,hg,nontrivial⟩ := ramified_at_five
  have root : (character g)^2+character g+1=0 := by
    apply (mul_eq_zero.1 (show (character g-1)*((character g)^2+character g+1)=0 by
      linear_combination value_cube g)).resolve_left (sub_ne_zero.2 nontrivial)
  have either : character g=xi ∨ character g=xi^2 := by
    have product : (character g-xi)*(character g-xi^2)=0 := by
      linear_combination root-(character g)*xi_poly+xi_primitive.pow_eq_one
    simpa only [mul_eq_zero,sub_eq_zero] using product
  obtain ⟨γ,hγ,hit⟩ : ∃ γ ∈ inertiaGroup Gal(Ω/E) (placeOver v), character γ=xi := by
    obtain yes|yes := either
    · exact ⟨g,hg,yes⟩
    · refine ⟨g^2,Subgroup.pow_mem _ hg 2,?_⟩
      rw [map_pow,yes]
      linear_combination xi*xi_primitive.pow_eq_one
  exact ⟨v,hv,γ,hγ,hit,character_from_U1 hv,hit ▸ normalizing_units.1,hit ▸ normalizing_units.2⟩

end New.Selmer.CriticalDepth.Seven
