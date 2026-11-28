import CubicDatum
import Lib.General.NumberTheory.LargeResidueField

noncomputable section

namespace New.Selmer.DatumAudit

open Finset Filter IsDiscreteValuationRing
open scoped Classical NNReal ENNReal

private theorem fresh_cubic {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
    (T : Set (FinPlace E)) (hT : T.Finite) :
    ∃ P : FinPlace E, P ∉ (placesDividing E 3).conjClosure ∧
      ∃ d : AuxPrimeData E (3^1), IsAuxPrimeDataAt T P d := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : ThePrime 3 := ⟨⟩
  obtain ⟨P,hP,-,d,-,-,hall⟩ := exists_isAuxPrimeDataAt (ℓ := 3) 1 hT.toFinset
    (R := placesDividing E 3) (placesDividing E 3).toFinite (z := 1) (W := Set.univ) (one_mem _) univ_mem
  exact ⟨P,hP,d,hall T (by simp)⟩

namespace Cubic

variable {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]

/-- Cubic characters of the required kind exist in every sufficiently large coefficient ring. -/
theorem eventually_source : ∀ᶠ O : CoeffRing 17 in atTop, Nonempty (Source E O) := by
  obtain ⟨P,hP,d,hd⟩ := fresh_cubic (placesDividing E 17) (placesDividing E 17).toFinite
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl 17) 3
  let zint : intQpBar 17 := ⟨z,(hz.isOfFinOrder (by decide)).norm_eq_one.le⟩
  filter_upwards [CoeffRing.eventually_exists_toIntQpBar_eq (fun _ : Unit ↦ zint)] with O hO
  obtain ⟨f,hf⟩ := hO
  let u : O.val := f ()
  have he : (u : PadicAlgCl 17) = z := congrArg Subtype.val (hf ())
  have hu : u^3 = 1 := Subtype.ext (by simpa [he] using hz.pow_eq_one)
  have hne : u ≠ 1 := fun h ↦ hz.ne_one (by decide) (he.symm.trans (congrArg Subtype.val h))
  let coeff := (AddChar.zmodChar (3^1) hu).toMonoidHom
  let θ := coeff.comp d.character
  have value : θ d.tameGenerator = u := by
    simp [θ, coeff, AddChar.zmodChar_apply, hd.tame_gen.2.1, ZMod.val_one_eq_one_mod]
  refine ⟨⟨P, θ, hd.toIsFromU1.map coeff, ?_, hP, d.tameGenerator,
    ⟨P, rfl, d.place, hd.isPlaceOver, hd.tame_gen.1⟩, value ▸ hne⟩⟩
  intro g
  change (u ^ (d.character g).toAdd.val) ^ 3 = 1
  rw [pow_right_comm, hu, one_pow]

namespace Seven

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private abbrev K := QuadField 7
private local instance : Algebra K Ω := (Ω.fieldEmb K).toAlgebra

theorem exists_cyc_two (O : CoeffRing 17) :
    ∃ g : Gal(Ω/K), (cyclotomicCharIn O.val Ω 17 (conjGal g) : O.val) = 2 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨v,hv⟩ := FinPlace.exists_natCast_mem K 2
  have hq : v.q = 2 := (QuadField.q_eq_iff_chiK_ne_neg_one v hv).2 (by
    norm_num [Nat.cast_ofNat, QuadField.chiK_two])
  obtain ⟨g,hg⟩ := (FinPlace.isPlaceOver_placeOver v).exists_isFrob Gal(Ω/K)
  have hu : (placeOver v).valuation (17 : ℕ) = 1 :=
    v.isPlaceOver_placeOver.valuation_natCast_eq_one_iff.2
      (fun h ↦ (by decide : ¬ 2 ∣ 17) ((v.natCast_mem_iff_dvd hv).1 h))
  refine ⟨g, ?_⟩
  change algebraMap ℤ_[17] O.val ((cyclotomicChar Ω 17 (conjGal g)).val) = (2 : O.val)
  rw [cyclotomicChar_conjGal, hg.cyclotomicChar_eq 17 hu, hq, map_natCast]
  exact Nat.cast_ofNat

/-- A genuine, nonempty rank-one Selmer datum in the specified imaginary quadratic field.
Its beta is zero, its normalising scalar has order three, and level two meets both original
torsion-level conditions. -/
theorem exists_rank_one_datum :
    ∃ (O : CoeffRing 17) (S : Finset (FinPlace K)) (g : Gal(Ω/K)) (T : SelmerDatum 17 S g O.val Unit),
      T.β = 0 ∧ T.ζ ^ 3 = 1 ∧ T.ζ ≠ 1 ∧ g ∈ inertiaAbove (↑S \ placesDividing K 17) ∧
      IsTorsionLevel (fun _ : Unit ↦ T) 2 := by
  obtain ⟨O, hcard, ⟨H⟩⟩ :=
    ((frequently_lt_card_residueField 17 4).and_eventually (eventually_source (E := K))).exists
  let T := H.datum (exists_cyc_two O)
  have hβ : T.β = 0 := H.beta_zero _
  refine ⟨O,H.places,H.g₀,T,hβ,H.cube _,H.detects,T.γ_mem_inertiaAbove,?_,?_⟩
  · intro _
    simp [hβ]
  · intro _
    simpa [addVal_pow, nsmul_eq_mul, ← mul_assoc, show (2 : ℕ∞)*2 = 4 by norm_num] using hcard

end Seven
end Cubic
end New.Selmer.DatumAudit
