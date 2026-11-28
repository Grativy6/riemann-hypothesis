import New.Congruences.Selmer.AuxiliaryPrimes
import New.Congruences.Selmer.RootsOfUnity
import TestSystem
import New.Congruences.Selmer.GeneralTheorem
import Lib.General.NumberTheory.ImaginaryQuadraticField

noncomputable section

namespace New.Selmer.SupportAudit.Seventeen

open Finset Filter
open scoped Classical

scoped instance prime17 : ThePrime 17 where
  out := by decide

variable {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]

structure PairData (S : Finset (FinPlace E)) (height : ℕ := 1) where
  first : FinPlace E
  second : FinPlace E
  distinct : first ≠ second
  auxiliary : IsAuxiliary S {first, second}
  leftData : AuxPrimeData E (17 ^ (height + 1))
  rightData : AuxPrimeData E (17 ^ (height + 1))
  leftAt : IsAuxPrimeDataAt (placesDividing E 17) first leftData
  rightAt : IsAuxPrimeDataAt (placesDividing E 17) second rightData

namespace PairData

variable {S : Finset (FinPlace E)} {height : ℕ} (B : PairData S height)

abbrev places : Finset (FinPlace E) := {B.first, B.second}

def left : B.places := ⟨B.first, by simp [places]⟩
def right : B.places := ⟨B.second, by simp [places]⟩

def data (v : B.places) : AuxPrimeData E (17 ^ (height + 1)) :=
  if v.val = B.first then B.leftData else B.rightData

lemma data_at (v : B.places) : IsAuxPrimeDataAt (placesDividing E 17) v.val (B.data v) := by
  by_cases h : v.val = B.first
  · simpa [data, h] using B.leftAt
  · have he : v.val = B.second := mem_singleton.1 ((mem_insert.1 v.property).resolve_left h)
    simpa [data, he, Ne.symm B.distinct] using B.rightAt

abbrev chars (v : B.places) := (B.data v).character

lemma value_at_left (z : B.places → intQpBar 17)
    (hz : ∀ v, (z v : PadicAlgCl 17) ^ 17 ^ (height + 1) = 1) :
    pointChar B.chars (fun v ↦ (z v : PadicAlgCl 17)) hz B.leftData.tameGenerator = z B.left := by
  have other (u : B.places) (hu : u ≠ B.left) : B.chars u B.leftData.tameGenerator = 1 := by
    refine (B.data_at u).toIsFromU1.eq_one_of_mem_inertiaAbove _ ⟨B.first, ?_, B.leftData.place,
      B.leftAt.isPlaceOver, B.leftAt.tame_gen.1⟩
    have hne : B.first ≠ u.val := Subtype.coe_ne_coe.2 (Ne.symm hu)
    have hstar : star B.first ≠ u.val :=
      (ne_of_mem_of_not_mem u.property (B.auxiliary B.first B.left.property).2.2.1).symm
    simp [Set.conjClosure, hne, hstar]
  rw [pointChar_apply, Fintype.prod_eq_single B.left fun u hu ↦ by simp [other u hu]]
  have hone : B.chars B.left B.leftData.tameGenerator = Multiplicative.ofAdd 1 := by
    simpa [chars, data, left] using B.leftAt.tame_gen.2.1
  rw [hone, toAdd_ofAdd, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod 1 (hz B.left), pow_one]

lemma fromU1 (z : B.places → intQpBar 17) (hz : ∀ v, (z v : PadicAlgCl 17) ^ 17 ^ (height + 1) = 1) :
    IsFromU1 (placesDividing E 17) (↑B.places : Set (FinPlace E))
      (pointChar B.chars (fun v ↦ (z v : PadicAlgCl 17)) hz) := by
  exact isFromU1_pointChar hz fun v _ ↦ (B.data_at v).toIsFromU1.mono (Set.singleton_subset_iff.2 v.property)

end PairData
end New.Selmer.SupportAudit.Seventeen
