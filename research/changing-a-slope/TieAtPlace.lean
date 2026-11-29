import SharedTies
import New.Congruences.Selmer.Count

noncomputable section
namespace Hearthline.SelmerTies

open Function LinearMap Submodule Module New New.Selmer NumberField
open scoped Classical NumberField

/-- In a position-indexed record an update replaces the old test at that position.
The unaffected entries include every other retained position. -/
theorem all_update_iff {ι D : Type*} [DecidableEq ι] (J : Finset ι) (data : ι → D)
    (p : ι) (new : D) (test : ι → D → Prop) :
    (∀ j ∈ insert p J, test j (update data p new j)) ↔
      (∀ j ∈ J.erase p, test j (data j)) ∧ test p new := by
  constructor
  · intro h
    refine ⟨fun j hj ↦ ?_, by simpa using h p (Finset.mem_insert_self p J)⟩
    obtain ⟨ne,old⟩ := Finset.mem_erase.1 hj
    simpa [ne] using h j (Finset.mem_insert_of_mem old)
  · rintro ⟨old,newTest⟩ j hj
    by_cases h : j=p
    · subst j
      simpa using newTest
    · simpa [h] using old j (Finset.mem_erase.2 ⟨h,(Finset.mem_insert.1 hj).resolve_left h⟩)

variable {ℓ : ℕ} [ThePrime ℓ] {E ι O n : Type} [Field E] [EmbeddedNumberField E]
  [IsCMField E] [CommRing O] [PadicIntegerRing O ℓ] [Fintype n] [DecidableEq n]
  {S : Finset (FinPlace E)} {g₀ : Gal(Ω/E)}
  (T : SelmerDatum ℓ S g₀ O n) {q : ℕ}
  {data : FinPlace E → AuxPrimeData E q × (ι → O)}

theorem tied_iff (R J : Finset (FinPlace E)) (i : ι) (a : O) (c : Gal(Ω/E) → n → QuotSpan a) :
    c ∈ T.tiedSelmer R J data i a ↔
      c ∈ selmerModule T.ρ (unionWithConj T.places R) T.classRelations (QuotSpan a) ∧
      ∀ w ∈ J, ∀ b : Bool, c (idOrConjInv b (data w).1.tameGenerator) =
        (data w).2 i • c (idOrConjInv b (data w).1.frob) := by
  rw [←SelmerDatum.mem_obeying_tieRelations_iff]
  simp only [SelmerDatum.tiedSelmer,mem_selmerModule_iff,mem_obeying,Set.forall_mem_union]
  tauto

theorem update_as_tie (R J : Finset (FinPlace E)) (P : FinPlace E) (l : AuxPrimeData E q)
    (s : ι → O) (i : ι) (a : O) :
    T.tiedSelmer R (insert P J) (update data P (l,s)) i a =
      tie (T.tiedSelmer R (J.erase P) data i a) (evalConjPair l.tameGenerator) (evalConjPair l.frob) (s i) := by
  ext c
  rw [mem_tie,tied_iff,tied_iff]
  let test (_ : FinPlace E) (d : AuxPrimeData E q × (ι → O)) :=
    ∀ b : Bool, c (idOrConjInv b d.1.tameGenerator)=d.2 i • c (idOrConjInv b d.1.frob)
  have split := all_update_iff J data P (l,s) test
  dsimp only [test] at split
  rw [split]
  simp [funext_iff,Prod.forall,evalConjPair_apply,and_assoc]

/-- Exact budget at the actual tied modules. The image and the remaining kernel have lengths
summing to the fixed ambient length, also when a length is infinite. -/
theorem actual_budget (R J : Finset (FinPlace E)) (P : FinPlace E) (l : AuxPrimeData E q)
    (s : ι → O) (i : ι) (a : O) :
    let W := T.tiedSelmer R (J.erase P) data i a
    length O ↥(W.map (evalConjPair l.tameGenerator - s i • evalConjPair l.frob))+
      length O ↥(T.tiedSelmer R (insert P J) (update data P (l,s)) i a)=length O W := by
  dsimp only
  rw [update_as_tie]
  exact one_tie_length _ _ _ _

/-- Two different slope assignments over the same local data have a common-solution quotient
identified with the Frobenius-image torsion annihilated by their difference. -/
noncomputable def actualOverlap (R J : Finset (FinPlace E)) (P : FinPlace E)
    (l : AuxPrimeData E q) (s t : ι → O) (i : ι) (a : O) :
    let W := T.tiedSelmer R (J.erase P) data i a
    let Eγ := evalConjPair (n:=n) (B:=QuotSpan a) (O:=O) l.tameGenerator
    let Eφ := evalConjPair (n:=n) (B:=QuotSpan a) (O:=O) l.frob
    let I := T.tiedSelmer R (insert P J) (update data P (l,s)) i a ⊓
      T.tiedSelmer R (insert P J) (update data P (l,t)) i a
    (I ⧸ (common W Eγ Eφ).submoduleOf I) ≃ₗ[O] killedReading W Eγ Eφ (s i) (t i) := by
  dsimp only
  rw [update_as_tie,update_as_tie]
  exact overlapEquiv _ _ _ _ _

end Hearthline.SelmerTies
