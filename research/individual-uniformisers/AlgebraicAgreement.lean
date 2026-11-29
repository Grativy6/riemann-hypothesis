import GlobalReading

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Principal

open Function NumberField Multiplicative New.Selmer.CriticalDepth.Seven
open scoped NumberField Classical

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : IsTotallyComplex F := isTotallyComplex_of_algebra E F

/-- Specify what an abstract character reads on the allowed unit ideles, including
every representative of their Artin classes. This condition makes sense without a topology on C. -/
def Agrees {C : Type*} [CommGroup C] (S : Set (FinPlace F)) (f : idelesUnitOff S →* C)
    (μ : character.ker →* C) : Prop :=
  ∀ (v : idelesUnitOff S) (g : character.ker), artinMap character.ker v.val=g → μ g=f v

/-- The identity idele already requires all representatives of the trivial
abelian class to read one. Thus the character factors algebraically through the
topological abelianization, without a separate continuity premise. -/
theorem agreement_kills_closure {C : Type*} [CommGroup C] {S : Set (FinPlace F)}
    {f : idelesUnitOff S →* C} {μ : character.ker →* C} (h : Agrees S f μ) :
    (commutator character.ker).topologicalClosure ≤ μ.ker := by
  intro g hg
  have dead : (g : TopologicalAbelianization character.ker)=1 := (QuotientGroup.eq_one_iff _).2 hg
  exact (h 1 g ((map_one _).trans dead.symm)).trans (map_one f)

/-- Cubing and cancellation also give uniqueness among all algebraic
characters fitting the unit readings. -/
theorem agreement_unique {C : Type*} [CommGroup C] (n : ℕ) (killed : ∀ c : C,c^(17^n)=1)
    {S : Set (FinPlace F)} {f : idelesUnitOff S →* C} {μ ν : character.ker →* C}
    (m : Agrees S f μ) (h : Agrees S f ν) : μ=ν := by
  ext g
  apply (cubing_bijective n killed).1
  change (μ g)^3=(ν g)^3
  obtain ⟨x,hx⟩ := artinMap_surjective character.ker (g : TopologicalAbelianization character.ker)
  obtain ⟨_,⟨a,rfl⟩,v,hv,eq⟩ := Subgroup.mem_sup.1 (idele_cube S x)
  have principal : artinMap character.ker (principalIdele a)=1 :=
    artinMap_principalIdele_eq_one_of_isTotallyPositive (Cohomology.isTotallyPositive_of_isTotallyComplex _)
  have atCube : artinMap character.ker v=(g^3:character.ker) := by
    have q := congrArg (artinMap character.ker) eq
    rw [map_mul,principal,one_mul,map_pow,hx] at q
    simpa using q
  rw [←map_pow,←map_pow,m ⟨v,hv⟩ _ atCube,h ⟨v,hv⟩ _ atCube]

/-- If the specified bounded-exponent readings are locally constant, every
algebraic character that fits them is automatically continuous for the discrete target. -/
theorem continuous_of_agreement {C : Type*} [CommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    (n : ℕ) (killed : ∀ c : C,c^(17^n)=1) {S : Set (FinPlace F)} (f : idelesUnitOff S →* C)
    (lc : IsLocallyConstant f) {μ : character.ker →* C} (h : Agrees S f μ) : Continuous μ := by
  have diagonal (a : Fˣ) (ha : principalIdele a ∈ idelesUnitOff S) : f ⟨principalIdele a,ha⟩=1 := by
    have dead : artinMap character.ker (principalIdele a)=1 :=
      artinMap_principalIdele_eq_one_of_isTotallyPositive (Cohomology.isTotallyPositive_of_isTotallyComplex _)
    exact (h ⟨_,ha⟩ 1 (by simpa using dead)).symm.trans (map_one μ)
  obtain ⟨ν,⟨cont,law⟩,-⟩ := (ray_character_iff n killed S f lc).1 diagonal
  exact agreement_unique n killed h law ▸ cont

end New.Selmer.ClassTransfer.Sextic.Ray.Principal
