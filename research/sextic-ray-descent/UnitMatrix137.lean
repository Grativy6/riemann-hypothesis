import FiveTests

namespace New.Selmer.ClassTransfer.Sextic.UnitTest

open Matrix
open scoped Matrix

/-- Three simple residue roots of the defining cubic at the auxiliary test prime. -/
def residues : Fin 3 → ZMod 137 := ![78, 88, 108]

theorem residue_roots (i : Fin 3) :
    residues i ^ 3 - 5 * residues i - 5 = 0 ∧ 3 * residues i ^ 2 - 5 ≠ 0 := by
  fin_cases i <;> decide

theorem order_test : (119 : ZMod 137) ^ 17 = 1 ∧ (119 : ZMod 137) ≠ 1 := by decide

/-- Five of the six assignments of the residue roots to the named roots. -/
def orderings : Fin 5 → Fin 3 → Fin 3 :=
  ![![0,1,2], ![0,2,1], ![1,0,2], ![1,2,0], ![2,0,1]]

def valuesAt (p : Fin 3 → ZMod 137) : Fin 5 → ZMod 137 :=
  ![p 0 + 1, p 1 + 1, p 0 + 3, p 1 + 3, p 2 + 3]

def readings : Matrix (Fin 5) (Fin 5) (ZMod 17) :=
  !![5,16,14,5,12; 5,13,14,12,5; 16,5,5,14,12; 16,13,5,12,14; 13,5,12,14,5]

theorem readings_at_roots (i j : Fin 5) :
    valuesAt (residues ∘ orderings i) j ^ 8 = (119 : ZMod 137) ^ (readings i j).val := by
  fin_cases i <;> fin_cases j <;> decide

def inverseTable : Matrix (Fin 5) (Fin 5) (ZMod 17) :=
  !![0,7,9,10,8; 2,15,7,10,0; 1,16,12,14,2; 9,5,4,14,13; 1,13,1,0,13]

theorem left_inverse : inverseTable * readings = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- All five residue tests vanish only for the zero vector of exponents modulo 17. -/
theorem independent (v : Fin 5 → ZMod 17) (zero : readings *ᵥ v = 0) : v = 0 := by
  have measured := congrArg (inverseTable *ᵥ ·) zero
  simpa only [mulVec_mulVec, left_inverse, one_mulVec, mulVec_zero] using measured

end New.Selmer.ClassTransfer.Sextic.UnitTest
