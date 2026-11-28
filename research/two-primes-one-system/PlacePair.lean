import New.Congruences.Selmer.AuxiliaryPrimes
import New.Congruences.Selmer.RootsOfUnity
import New.Congruences.Selmer.StickelbergerLine
import Lib.General.NumberTheory.ImaginaryQuadraticField

noncomputable section

namespace New.Selmer.SupportAudit.Seventeen

open Finset Filter
open scoped Classical

scoped instance prime17 : ThePrime 17 where
  out := by decide

variable {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]

private theorem fresh (S : Finset (FinPlace E)) (N : ℕ) :
    ∃ P : FinPlace E, P ∉ S ∧ star P ∉ S ∧ P.q.Prime ∧
      ∃ d : AuxPrimeData E (17 ^ N), IsAuxPrimeDataAt (placesDividing E 17) P d := by
  obtain ⟨P, hP, hnorm, d, -, -, hall⟩ :=
    exists_isAuxPrimeDataAt (E := E) (ℓ := 17) N ∅ (R := (↑S : Set (FinPlace E))) S.finite_toSet (z := 1) (W := Set.univ)
      (one_mem _) univ_mem
  have hav : P ∉ S ∧ star P ∉ S := by simpa [Set.conjClosure] using hP
  exact ⟨P, hav.1, hav.2, hnorm, d, hall _ (by simp)⟩

structure Anchor (E : Type) [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E] where
  place : FinPlace E
  g : Gal(Ω/E)
  character : Gal(Ω/E) →* (PadicAlgCl 17)ˣ
  continuous : Continuous character
  detects : character g ≠ 1
  inertial : g ∈ inertiaAbove (({place} : Set (FinPlace E)) \ placesDividing E 17)
  missed : ¬ placesDividing E 17 ⊆ ({place} : Set (FinPlace E))

theorem exists_anchor : Nonempty (Anchor E) := by
  obtain ⟨v, -, -, -, d, hd⟩ := fresh (∅ : Finset (FinPlace E)) 1
  obtain ⟨z, hz⟩ := exists_isPrimitiveRoot_pow (ℓ := 17) 1
  have hf : IsPrimitiveRoot (z : PadicAlgCl 17) (17 ^ 1) := IsPrimitiveRoot.coe_submonoidClass_iff.2 hz
  let u : (PadicAlgCl 17)ˣ := Units.mk0 _ (hf.ne_zero (by decide))
  have hu : u ^ (17 ^ 1) = 1 := Units.ext hf.pow_eq_one
  let toRoot := (AddChar.zmodChar (17 ^ 1) hu).toMonoidHom
  let θ := toRoot.comp d.character
  have hval : θ d.tameGenerator = u := by
    simp [θ, toRoot, hd.tame_gen.2.1, AddChar.zmodChar_apply, ZMod.val_one_eq_one_mod]
  refine ⟨⟨v, d.tameGenerator, θ, (hd.toIsFromU1.map toRoot).isLocallyConstant.continuous, ?_, ?_, ?_⟩⟩
  · rw [hval]
    exact fun h ↦ hf.ne_one (by decide) (congrArg Units.val h)
  · exact ⟨v, ⟨rfl, hd.notMem⟩, d.place, hd.isPlaceOver, hd.tame_gen.1⟩
  · obtain ⟨w, hw⟩ := FinPlace.exists_natCast_mem E 17
    intro h
    have he : w = v := h hw
    subst w
    exact hd.notMem hw

structure PairData (S : Finset (FinPlace E)) (height : ℕ := 1) where
  first : FinPlace E
  second : FinPlace E
  distinct : first ≠ second
  auxiliary : IsAuxiliary S {first, second}
  leftData : AuxPrimeData E (17 ^ (height + 1))
  rightData : AuxPrimeData E (17 ^ (height + 1))
  leftAt : IsAuxPrimeDataAt (placesDividing E 17) first leftData
  rightAt : IsAuxPrimeDataAt (placesDividing E 17) second rightData

theorem exists_pair (S : Finset (FinPlace E)) (height : ℕ := 1) : Nonempty (PairData S height) := by
  obtain ⟨p, hp, hps, hpq, a, ha⟩ := fresh S (height + 1)
  obtain ⟨q, hq, hqs, hqq, b, hb⟩ := fresh (insert p S) (height + 1)
  simp only [mem_insert, not_or] at hq hqs
  have hstar : star p ≠ q := by
    intro h
    exact hqs.1 (by rw [← h, star_star])
  refine ⟨⟨p, q, Ne.symm hq.1, ?_, a, b, ha, hb⟩⟩
  intro z hz
  obtain h | h := mem_insert.1 hz
  · subst z
    exact ⟨hp, hpq, by simp [ha.star_ne, hstar], hps⟩
  · obtain rfl : z = q := mem_singleton.1 h
    exact ⟨hq.2, hqq, by simp [hqs.1, hb.star_ne], hqs.2⟩

end New.Selmer.SupportAudit.Seventeen
