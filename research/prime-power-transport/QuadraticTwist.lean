import New.Congruences.Selmer.GeneralTheorem
import New.Congruences.Selmer.AuxiliaryPrimes
import New.Congruences.Selmer.StickelbergerLine
import Lib.General.NumberTheory.GaussValuation
import Lib.General.NumberTheory.PadicLimitsValuation

noncomputable section

namespace New.Selmer.PowerTransport

open Finset Filter
open scoped NNReal ENNReal Classical

variable {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]

private theorem exists_quadratic_auxiliary (T : Set (FinPlace E)) (hT : T.Finite) :
    ∃ P : FinPlace E, P ∉ (placesDividing E 2).conjClosure ∧
      ∃ data : AuxPrimeData E (2 ^ 1), IsAuxPrimeDataAt T P data := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : ThePrime 2 := ⟨⟩
  obtain ⟨P, hP, -, data, -, -, hall⟩ :=
    exists_isAuxPrimeDataAt (ℓ := 2) 1 hT.toFinset (R := placesDividing E 2)
      (placesDividing E 2).toFinite (z := 1) (W := Set.univ) (one_mem _) univ_mem
  exact ⟨P, hP, data, hall T (by simp)⟩

/-- At any odd residue prime a quadratic character can be ramified while every tame depth at its
conjugate pair is zero. The auxiliary prime and character are supplied by the project's
arithmetic existence theorem. The index sets for arithmetic tests are empty here. -/
theorem exists_zero_cost_nonempty
    {ℓ : ℕ} [ThePrime ℓ] (hodd : ℓ ≠ 2) {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} {n : Empty → Type}
    [∀ i : Empty, Fintype (n i)] [∀ i : Empty, DecidableEq (n i)] {O : CoeffRing ℓ}
    (T : ∀ i : Empty, SelmerDatum ℓ S₀ g₀ O.val (n i))
    (Y : Empty → StickelbergerSystem ℓ S₀ g₀) :
    ∃ (P : FinPlace E) (ψ : Gal(Ω/E) →* PadicAlgCl ℓ),
      star P ≠ P ∧ ψ ^ 2 = 1 ∧ IsSmallTwist T Y 0 {P} ψ := by
  obtain ⟨P, hP, data, hdata⟩ := exists_quadratic_auxiliary (placesDividing E ℓ) (placesDividing E ℓ).toFinite
  have hunit (w : FinPlace E) (hw : w = P ∨ w = star P) : w ∉ placesDividing E 2 := by
    rcases hw with rfl | rfl <;> simp_all [Set.conjClosure]
  let sign : Multiplicative (ZMod (2 ^ 1)) →* PadicAlgCl ℓ :=
    (AddChar.zmodChar (2 ^ 1) (by norm_num : (-1 : PadicAlgCl ℓ) ^ (2 ^ 1) = 1)).toMonoidHom
  let ψ := sign.comp data.character
  have hfrom : IsFromU1 (placesDividing E ℓ) {P} ψ := hdata.toIsFromU1.map sign
  have hψ (g : Gal(Ω/E)) : ψ g = (-1 : PadicAlgCl ℓ) ^ (data.character g).toAdd.val := by
    simp [ψ, sign, AddChar.zmodChar_apply]
  have hψ2 : ψ ^ 2 = 1 := by
    ext g
    change (ψ g) ^ 2 = 1
    rw [hψ, pow_right_comm]
    norm_num
  have hneg : ψ data.tameGenerator = -1 := by
    rw [hψ, hdata.tame_gen.2.1]
    norm_num [ZMod.val_one_eq_one_mod]
  have h_inertia (w : FinPlace E) (hw : w = P ∨ w = star P) :
      ∃ g ∈ inertiaAbove {w}, ψ g = -1 := by
    rcases hw with rfl | rfl
    · exact ⟨_, ⟨_, rfl, data.place, hdata.isPlaceOver, hdata.tame_gen.1⟩, hneg⟩
    · exact ⟨idOrConjInv false data.tameGenerator,
        ⟨_, rfl, conjPlace data.place, hdata.isPlaceOver.conjPlace_star,
          inv_mem hdata.tame_gen.1.conjPlace_conjGal⟩, (hfrom.apply_idOrConjInv false _).trans hneg⟩
  have hread (w : FinPlace E) (hw : w = P ∨ w = star P)
      {A : ClosurePlace} (hA : IsPlaceOver A w) {γ : inertiaGroup Gal(Ω/E) A}
      (hγ : IsTameGenerator γ) : ψ γ = -1 := by
    obtain ⟨g, hg, hvalue⟩ := h_inertia w hw
    obtain ⟨a, ha⟩ := exists_map_eq_map_pow_of_isTameGenerator hfrom.isLocallyConstant hψ2 hA
      (by simpa using hA.valuation_natCast_eq_one_iff.2 (hunit w hw)) hγ hg
    have hne : ψ γ ≠ 1 := by
      intro hone
      rw [hvalue, hone, one_pow] at ha
      norm_num at ha
    exact (sq_eq_one_iff.1 (DFunLike.congr_fun hψ2 (γ : Gal(Ω/E)))).resolve_left hne
  have hnot : ¬ ℓ ∣ 2 := by
    intro hd
    rcases (Nat.dvd_prime Nat.prime_two).1 hd with h | h
    · exact (Fact.out : ℓ.Prime).ne_one h
    · exact hodd h
  have hzero : ellVal (-1 - 1 : PadicAlgCl ℓ) = 0 := by
    rw [show (-1 - 1 : PadicAlgCl ℓ) = -(2 : PadicAlgCl ℓ) by ring,
      ellVal_congr_norm (norm_neg (2 : PadicAlgCl ℓ))]
    have h := ellVal_natCast (ℓ := ℓ) (n := 2) (by decide)
    simpa [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hnot] using h
  refine ⟨P, ψ, hdata.star_ne, hψ2, ?_⟩
  refine { isFromU1 := by simpa using hfrom, ramified := ?_,
           length_le := fun i ↦ i.elim, ellVal_value_le := fun k ↦ k.elim,
           sum_le_of_isTameGenerator := ?_ }
  · intro v hv
    have hvP : v = P := by simpa using hv
    obtain ⟨g, hg, hvalue⟩ := h_inertia v (.inl hvP)
    exact ⟨g, hg, by rw [hvalue]; norm_num⟩
  · intro A hA γ hγ
    apply le_of_eq
    apply sum_eq_zero
    intro w hw
    have hor : w = P ∨ w = star P := by simpa using hw
    rw [hread w hor (hA w) (hγ w), hzero]

end New.Selmer.PowerTransport
