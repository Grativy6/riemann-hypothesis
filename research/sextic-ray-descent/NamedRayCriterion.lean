import CubeExtension

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic

open Function Subgroup NumberField
open scoped NumberField Classical
open New.Selmer.CriticalDepth.Seven

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance totallyComplex : IsTotallyComplex F := isTotallyComplex_of_algebra E F

/-- Cubing every finite idele clears its ideal class in the actual splitting field. -/
theorem idele_cube (S : Set (FinPlace F)) (x : (𝔸f F)ˣ) :
    x^3 ∈ principalIdele.range ⊔ idelesUnitOff S := by
  have atEmpty : x^3 ∈ principalIdele.range ⊔ idelesUnitOff (∅ : Set (FinPlace F)) := by
    rw [←ker_finIdeleClassGroup,MonoidHom.mem_ker,map_pow]
    exact class_cube _
  exact (sup_le_sup_left (idelesUnitOff_mono (Set.empty_subset S)) _) atEmpty

/-- For the three-root kernel, a locally constant 17-primary reading on ideles
which are units outside S comes from exactly one continuous Galois character
precisely when it kills the diagonal S-units. -/
theorem ray_character_iff {C : Type*} [CommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    (n : ℕ) (exponent : ∀ c : C, c^(17^n)=1) (S : Set (FinPlace F))
    (f : idelesUnitOff S →* C) (lc : IsLocallyConstant f) :
    (∀ a : Fˣ, ∀ h : principalIdele a ∈ idelesUnitOff S, f ⟨principalIdele a,h⟩=1) ↔
    ∃! μ : character.ker →* C, Continuous μ ∧
      ∀ (v : idelesUnitOff S) (g : character.ker), artinMap character.ker v.val=g → μ g=f v := by
  let V := idelesUnitOff S
  have principal (a : Fˣ) : artinMap character.ker (principalIdele a)=1 :=
    artinMap_principalIdele_eq_one_of_isTotallyPositive (Cohomology.isTotallyPositive_of_isTotallyComplex a.val)
  constructor
  · intro diagonal
    obtain ⟨θ,⟨kill,extendV⟩,-⟩ := extend_across_cubes principalIdele.range V (idele_cube S)
      (cubing_bijective n exponent) f (fun v ⟨a,ha⟩ ↦ by
        have hv : principalIdele a ∈ V := ha ▸ v.property
        exact (congrArg f (Subtype.ext ha.symm : v=⟨principalIdele a,hv⟩)).trans (diagonal a hv))
    have hsub : f.ker.map V.subtype ≤ θ.ker := by
      rintro _ ⟨v,hv,rfl⟩
      exact (extendV v).trans hv
    have opened : IsOpen (f.ker.map V.subtype : Set (𝔸f F)ˣ) :=
      (isOpen_idelesUnitOff S).isOpenMap_subtypeVal _ (lc.isClopen_fiber 1).2
    have hθ : Continuous θ := .of_isOpen_ker θ (Subgroup.isOpen_mono hsub opened)
    obtain ⟨μ,cont,law⟩ := exists_comp_artinMap character.ker θ hθ (fun a ↦ kill _ ⟨a,rfl⟩)
    refine ⟨μ,⟨cont,fun v g h ↦ (law v.val g h).trans (extendV v)⟩,?_⟩
    rintro ν ⟨-,agree⟩
    ext g
    apply (cubing_bijective n exponent).1
    change (ν g)^3=(μ g)^3
    obtain ⟨x,hx⟩ := artinMap_surjective character.ker (g : TopologicalAbelianization character.ker)
    obtain ⟨_,⟨a,rfl⟩,v,hv,eq⟩ := Subgroup.mem_sup.1 (idele_cube S x)
    have atCube : artinMap character.ker v=(g^3 : character.ker) := by
      have eq' := congrArg (artinMap character.ker) eq
      rw [map_mul,principal,one_mul,map_pow,hx] at eq'
      simpa using eq'
    rw [←map_pow,←map_pow,agree ⟨v,hv⟩ (g^3) atCube,law v (g^3) atCube,extendV ⟨v,hv⟩]
  · rintro ⟨μ,⟨-,law⟩,-⟩ a h
    exact (law ⟨_,h⟩ 1 (by simpa using principal a)).symm.trans (map_one μ)

end New.Selmer.ClassTransfer.Sextic
