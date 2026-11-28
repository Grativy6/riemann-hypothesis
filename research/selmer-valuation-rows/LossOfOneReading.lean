import ArithmeticGap
import SelmerObservation
import Mathlib.GroupTheory.QuotientGroup.Basic

noncomputable section
open New New.Selmer Hearthline.ThickPoint Hearthline.ValuationRows Hearthline.ArithmeticGap
open Matrix.Module

namespace Hearthline.LossOfOneReading

def constantPart : ThickInt →+* ℤ where
  toFun z := z.fst.fst
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem product_with_mixed (v : ThickInt) : (x*y)*v = (constantPart v : ThickInt)*(x*y) := by
  rw [show x*y = (TrivSqZeroExt.inr ε : ThickInt) from rfl]
  apply TrivSqZeroExt.ext
  · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inr, zero_mul, mul_zero]
  · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
      TrivSqZeroExt.fst_intCast, TrivSqZeroExt.snd_intCast, op_smul_eq_smul, smul_eq_mul,
      zero_mul, mul_zero, zero_add, add_zero]
    apply TrivSqZeroExt.ext <;>
      simp only [ε, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr,
        TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_intCast, TrivSqZeroExt.snd_intCast,
        op_smul_eq_smul, smul_eq_mul, zero_mul, mul_zero, mul_one, add_zero]
    rfl

theorem mixed_coordinate (v : ThickInt) : mixedCoeff ((x*y)*v) = constantPart v := by
  rw [product_with_mixed, ← zsmul_eq_mul, map_zsmul, thick_identities.2.2]
  simp

def trace : Residues →+* ZMod 17 :=
  Ideal.Quotient.lift _ ((Int.castRingHom (ZMod 17)).comp constantPart) <| by
    intro v hv
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.1 hv
    rw [map_mul, show ((Int.castRingHom (ZMod 17)).comp constantPart) 17 = 0 from rfl, zero_mul]

theorem mixed_kill_iff (b : Residues) : (x*y) • b = 0 ↔ trace b = 0 := by
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective b
  change (Ideal.Quotient.mk (Ideal.span {(17 : ThickInt)}) (x*y)) * Ideal.Quotient.mk _ v = 0 ↔
    ((constantPart v : ℤ) : ZMod 17) = 0
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨mixedCoeff w, ?_⟩
    have eq := congrArg mixedCoeff hw
    rw [mixed_coordinate, show (17:ThickInt)*w = (17:ℕ) • w by simp [nsmul_eq_mul],
      map_nsmul, nsmul_eq_mul] at eq
    exact eq
  · rintro ⟨k, hk⟩
    rw [product_with_mixed, hk, Int.cast_mul]
    exact ⟨(k : ThickInt)*(x*y), mul_assoc ..⟩

abbrev large (σ : G) := selmerModule (fun _ : G ↦ (1 : Matrix Unit Unit ThickInt)) places
  (mapRel point '' original σ) Residues

abbrev small (σ : G) := selmerModule (fun _ : G ↦ (1 : Matrix Unit Unit ThickInt)) places
  (mapRel point '' augmented σ) Residues

/-- Exactly the constant residue of the actual Galois reading distinguishes membership. -/
theorem small_iff {σ : G} {z : G → Unit → Residues} (hz : z ∈ large σ) :
    z ∈ small σ ↔ trace (z σ ()) = 0 := by
  change z ∈ selmerModule _ _ _ _ ↔ _
  rw [show mapRel point '' augmented σ = middle σ x y by rw [augmented, map_middle, point_x, point_y]]
  have parent := mem_selmerModule_iff.1 hz
  have ends_ok : z ∈ obeying (ends σ x y) Residues :=
    square_rows_trivial σ x y thick_identities.1 thick_identities.2.1 z
  constructor
  · intro h
    exact (mixed_kill_iff _).1 (((middle_test _ _ _ _).1 (mem_selmerModule_iff.1 h).2.2.1).1)
  · intro h
    exact mem_selmerModule_iff.2 ⟨parent.1,parent.2.1,
      (middle_test _ _ _ _).2 ⟨(mixed_kill_iff _).2 h, ends_ok⟩,parent.2.2.2⟩

def readTrace (σ : G) : large σ →+ ZMod 17 where
  toFun z := trace (z.val σ ())
  map_zero' := map_zero _
  map_add' z w := map_add trace (z.val σ ()) (w.val σ ())

/-- In the actual arithmetic example the quotient by the added row is precisely one copy
of Z/17 as an additive group. -/
theorem exact_loss_at (σ : G) {c : G → Unit → Residues} (hc : c ∈ large σ) (hit : c σ () = 1) :
    Nonempty ((large σ ⧸ ((small σ).submoduleOf (large σ)).toAddSubgroup) ≃+ ZMod 17) := by
  have onto : Function.Surjective (readTrace σ) := by
    intro y
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective y
    refine ⟨k • (⟨c,hc⟩ : large σ), ?_⟩
    rw [map_zsmul, show readTrace σ ⟨c,hc⟩ = 1 from (congrArg trace hit).trans (map_one trace)]
    simp
  have eq : ((small σ).submoduleOf (large σ)).toAddSubgroup = (readTrace σ).ker := by
    ext z
    exact small_iff z.property
  rw [eq]
  exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective _ onto⟩

theorem exact_arithmetic_loss :
    ∃ σ : G, Nonempty ((large σ ⧸ ((small σ).submoduleOf (large σ)).toAddSubgroup) ≃+ ZMod 17) := by
  obtain ⟨σ,c,hit,hc,_⟩ := arithmetic_witness
  exact ⟨σ, exact_loss_at σ hc hit⟩

end Hearthline.LossOfOneReading
