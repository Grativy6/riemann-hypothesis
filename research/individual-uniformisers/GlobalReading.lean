import FrobeniusSign

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Principal

open NumberField Multiplicative New.Selmer.CriticalDepth.Seven
open scoped Classical NumberField

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : IsTotallyComplex F := isTotallyComplex_of_algebra E F
variable {A : Type*} [CommRing A] [TopologicalSpace (Multiplicative A)] [DiscreteTopology (Multiplicative A)]

/-- Evaluate the given continuous abelian character on the global Artin symbol. -/
def globalRead (μ : character.ker →* Multiplicative A) (continuous : Continuous μ) :
    (𝔸f F)ˣ →* Multiplicative A :=
  (QuotientGroup.lift (commutator character.ker).topologicalClosure μ
    (closure_minimal (Group.Abelianization.commutator_le_ker μ)
      (show IsClosed (μ.ker : Set character.ker) from isClosed_singleton.preimage continuous))).comp
    (artinMap character.ker)

theorem read_at (μ : character.ker →* Multiplicative A) (continuous : Continuous μ)
    (x : (𝔸f F)ˣ) (g : character.ker) (atX : artinMap character.ker x=g) :
    globalRead μ continuous x=μ g := by
  unfold globalRead
  rw [MonoidHom.comp_apply,atX]
  rfl

theorem read_principal (μ : character.ker →* Multiplicative A) (continuous : Continuous μ) (a : Fˣ) :
    globalRead μ continuous (principalIdele a)=1 := by
  have dead : artinMap character.ker (principalIdele a)=1 :=
    artinMap_principalIdele_eq_one_of_isTotallyPositive (Cohomology.isTotallyPositive_of_isTotallyComplex a.val)
  exact (read_at μ continuous _ 1 (by simpa using dead)).trans (map_one μ)

theorem read_allowed (k : ZMod 289 →+* A) (ξ : A) (t : Site → Bool → A)
    (μ : character.ker →* Multiplicative A) (h : Fits k ξ t μ) (x : idelesUnitOff S17) :
    globalRead μ h.1 x.val = productReading (localReadings k ξ t) x.val := by
  obtain ⟨g,hg⟩ : ∃ g : character.ker, (g : TopologicalAbelianization character.ker) =
      artinMap character.ker x.val := QuotientGroup.mk_surjective _
  exact (read_at μ h.1 _ g hg.symm).trans (h.2 x g hg.symm)

def singleUniformizer (μ : character.ker →* Multiplicative A) (hc : Continuous μ)
    (s : Site) (b : Bool) (i : Fin 3) := (globalRead μ hc (rationalAt (s,b,i))).toAdd

theorem marked_sum (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0) (t : Site → Bool → A)
    (μ : character.ker →* Multiplicative A) (h : Fits k ξ t μ) (s : Site) (i : Fin 3) :
    singleUniformizer μ h.1 s true i + singleUniformizer μ h.1 s false i =
      ((matrixRow s i).1:A)*Z t .first+((matrixRow s i).2:A)*W ξ t .first := by
  obtain ⟨g,eq⟩ : ∃ g : character.ker, (g : TopologicalAbelianization character.ker) =
      artinMap character.ker (markedIdele s i) := QuotientGroup.mk_surjective _
  have row := global_uniformizer k ξ cubic t μ h s i g eq.symm
  rw [← read_at μ h.1 _ g eq.symm,markedIdele,map_mul,toAdd_mul] at row
  exact row

end New.Selmer.ClassTransfer.Sextic.Ray.Principal
