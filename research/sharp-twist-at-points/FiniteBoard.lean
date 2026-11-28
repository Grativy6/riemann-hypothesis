import SharpAtPoints
import Mathlib.NumberTheory.Padics.RingHoms

noncomputable section
open New IsDiscreteValuationRing IsLocalRing Polynomial
open Hearthline.SharpAtPoints
open scoped Classical

namespace Hearthline.FiniteBoard

/-- Over a DVR with residue field of q elements, any q prescribed points admit a
single global upper bound that attains the true truncated valuation at every one of them. -/
theorem shared_up_to_residue_size {R : Type} [CommRing R] [DVR R] [Fintype (ResidueField R)]
    {a : R} (ha : a ≠ 0) (han : ¬IsUnit a) (S : Finset R)
    (cap : S.card ≤ Fintype.card (ResidueField R)) : ∃ P : R[X], sharpOn a (S : Set R) P := by
  classical
  by_cases deep : ∀ x ∈ S, a ∣ x
  · exact ⟨_,square_choice han (fun x hx ↦ Or.inr (deep x hx))⟩
  · push Not at deep
    obtain ⟨x,hx,shallow⟩ := deep
    let T := S.filter fun v ↦ a ∣ v
    have proper : T ⊂ S := Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset ..,fun eq ↦
      shallow (Finset.mem_filter.1 (eq ▸ hx : x ∈ T)).2⟩
    let scale (v : R) := if h : a ∣ v then Classical.choose h else 0
    have scale_mul (y : R) : scale (a*y) = y := by
      change (if h : a ∣ a*y then Classical.choose h else 0) = y
      rw [dite_eq_left (dvd_mul_right a y)]
      exact mul_left_cancel₀ ha (Classical.choose_spec (dvd_mul_right a y)).symm
    let seen := T.image fun v ↦ residue R (scale v)
    have room : seen.card < Fintype.card (ResidueField R) :=
      (Finset.card_image_le.trans_lt (Finset.card_lt_card proper)).trans_le cap
    obtain ⟨u,hu⟩ : ∃ u : ResidueField R, u ∉ seen := by
      by_contra! full
      exact room.not_ge (by simpa using Finset.card_le_card (show Finset.univ ⊆ seen from fun v _ ↦ full v))
    obtain ⟨c,hc⟩ := residue_surjective (R := R) u
    refine ⟨_,shifted_linear c (fun y hy ↦ (residue_ne_zero_iff_isUnit _).1 ?_)⟩
    intro zero
    have same : residue R y = u := (sub_eq_zero.1 (by simpa using zero : residue R y - residue R c = 0)).trans hc
    have mem : a*y ∈ T := Finset.mem_filter.2 ⟨hy,dvd_mul_right a y⟩
    exact hu (Finset.mem_image.2 ⟨a*y,mem,by rw [scale_mul,same]⟩)

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
abbrev D := ℤ_[17]
local instance : DVR D := { (inferInstance : IsDomain D), (inferInstance : IsDiscreteValuationRing D) with }
local instance : Fintype (ResidueField D) :=
  Fintype.ofEquiv (ZMod 17) (PadicInt.residueField (p := 17)).symm.toEquiv

abbrev level : D := (17:D)^2

private theorem irreducible_seventeen : Irreducible (17:D) := by
  simpa using (PadicInt.prime_p (p := 17)).irreducible

theorem v17 : addVal D (17:D) = 1 := addVal_uniformizer irreducible_seventeen
theorem v289 : addVal D level = 2 := by simpa [level] using irreducible_seventeen.addVal_pow 2
theorem level_ne : level ≠ 0 := pow_ne_zero _ (by norm_num)
theorem level_nonunit : ¬IsUnit level := by
  intro h
  have eq := addVal_eq_zero_iff.2 h
  rw [v289] at eq
  norm_num at eq
theorem shallow17 : ¬level ∣ (17:D) := by
  intro h
  have le := addVal_le_iff_dvd.2 h
  rw [v17,v289] at le
  norm_num at le

def board : Finset D := insert 17 ((Finset.range 17).image fun k : ℕ ↦ level*(k:D))

theorem card_board : board.card = 18 := by
  have injective : Function.Injective (fun k : ℕ ↦ level*(k:D)) := fun i j h ↦
    Nat.cast_injective (mul_left_cancel₀ level_ne h)
  have outside : (17:D) ∉ (Finset.range 17).image (fun k : ℕ ↦ level*(k:D)) := by
    rintro h
    obtain ⟨k,_,eq⟩ := Finset.mem_image.1 h
    exact shallow17 ⟨(k:D),eq.symm⟩
  simp [board,outside,Finset.card_image_of_injective _ injective]

/-- On every one of these eighteen points, a single polynomial cannot attain the
true reading. Sharpness at zero already implies the global-bound property. -/
theorem no_polynomial_on_board :
    ¬ ∃ P : D[X], ∀ x ∈ board, addVal D (P.eval x) = reading level x := by
  rintro ⟨P,sharp⟩
  have zero : (0:D) ∈ board := by
    unfold board
    exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(0:ℕ),Finset.mem_range.2 (by decide),by simp⟩)
  have bound : bounds level P := (bounds_iff _ _).2 <| addVal_le_iff_dvd.1 <| by
    have eq := (sharp 0 zero).symm
    simpa only [reading,addVal_zero,min_eq_left le_top,first_step P,zero_mul,add_zero] using eq.le
  have test := (exists_sharp_iff level_ne level_nonunit (board : Set D)).1 ⟨P,bound,sharp⟩
  rcases test with all | ⟨c,skip⟩
  · rcases all 17 (Finset.mem_insert_self ..) with unit | deep
    · exact irreducible_seventeen.not_isUnit unit
    · exact shallow17 deep
  · let j := (PadicInt.toZMod c).val
    have small : j < 17 := ZMod.val_lt _
    have mem : level*(j:D) ∈ board :=
      Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j,Finset.mem_range.2 small,rfl⟩)
    have nz := ((skip (j:D) mem).map PadicInt.toZMod).ne_zero
    exact nz (by simp only [map_sub,map_natCast,j,ZMod.natCast_zmod_val,sub_self])

theorem seventeen_suffice (S : Finset D) (cap : S.card ≤ 17) : ∃ P : D[X], sharpOn level (S : Set D) P :=
  shared_up_to_residue_size level_ne level_nonunit S (by
    rw [Fintype.card_congr (PadicInt.residueField (p := 17)).toEquiv,ZMod.card]
    exact cap)

end Hearthline.FiniteBoard
