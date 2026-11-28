import RootPoints
import Lib.General.NumberTheory.GaussValuation

noncomputable section
open scoped ENNReal
open New New.Selmer IsDiscreteValuationRing Module
open Hearthline.CyclicDatum Hearthline.MarkedTwist Hearthline.ScalarLength Hearthline.SharpAtPoints
open Hearthline.RootPoints Hearthline.FiniteBoard

namespace Hearthline.CyclotomicReading

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
local instance : ThePrime 17 := {}

private theorem nonunit (O : CoeffRing 17) : ¬IsUnit (17:↑O) := by
  intro h
  have hzero : addVal (↑O) (17 : ↑O) = 0 := addVal_eq_zero_iff.2 h
  have eq : O.normLength 0 = 1 := calc
    _ = O.normLength (addVal (↑O) (17 : ↑O)) := congrArg O.normLength hzero.symm
    _ = ellVal (17 : PadicAlgCl 17) := O.normLength_addVal (17 : ↑O)
    _ = 1 := by simpa using (ellVal_ell (ℓ := 17))
  exact zero_ne_one ((map_zero O.normLength).symm.trans eq)

/-- A primitive 289th root in an actual finite 17-adic coefficient extension.
The normalized project length and the valuation of X+289 both read 1/272. -/
theorem primitive_witness (d : Datum) :
    ∃ (O : CoeffRing 17) (ζ : ↑O), IsPrimitiveRoot ζ 289 ∧ ζ-1 ≠ 0 ∧
      O.normLength (length (↑O) (selmerAtPoint 17 2 (fun _ : Unit ↦ d.char)
        (fun _ : G ↦ (1 : Matrix Unit Unit D)) places (relations D d) (algebraMap D (↑O))
        (fun _ ↦ ζ-1))) = (272:ℝ≥0∞)⁻¹ ∧
      O.normLength (addVal (↑O) ((ζ-1)+289)) = (272:ℝ≥0∞)⁻¹ := by
  obtain ⟨O,ζ,hζ⟩ := (CoeffRing.eventually_exists_isPrimitiveRoot (ℓ := 17) 289).exists
  have root : (1+(ζ-1))^(17^2) = 1 := by
    rw [show 1+(ζ-1)=ζ by ring]
    exact hζ.pow_eq_one
  have nz : ζ-1 ≠ 0 := sub_ne_zero.2 (hζ.ne_one (by decide))
  have shallow : ¬ (289 : ↑O) ∣ ζ-1 := by
    intro h
    exact nz (no_deep_prime_power_root (nonunit O) 2 ((show (17 : ↑O) ∣ (289:↑O) from ⟨17,by norm_num⟩).trans h) root)
  have mapped : IsPrimitiveRoot (O.toIntQpBar ζ) (17^(1+1)) := by
    apply hζ.map_of_injective
    intro x y h
    exact Subtype.ext (congrArg (fun w : intQpBar 17 ↦ w.val) h)
  have φ : Nat.totient (17^(1+1)) = 272 := by
    rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 17)]
    norm_num
  have v : O.normLength (addVal (↑O) (ζ-1)) = (272:ℝ≥0∞)⁻¹ := by
    have read := ellVal_sub_one_of_isPrimitiveRoot (ℓ := 17) (h := 1) mapped
    rw [φ] at read
    rw [O.normLength_addVal]
    exact_mod_cast read
  have same := (sharp_on_roots (nonunit O)).2 (ζ-1) ⟨2,root⟩
  simp only [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,at_shallow shallow] at same
  refine ⟨O,ζ,hζ,nz,?_,?_⟩
  · rw [selmer_length d _ _ 2 (by decide)]
    have eq : (17:↑O)^2 = 289 := by norm_num
    rw [eq]
    exact (congrArg O.normLength (at_shallow shallow)).trans v
  · exact (congrArg O.normLength same).trans v

end Hearthline.CyclotomicReading
