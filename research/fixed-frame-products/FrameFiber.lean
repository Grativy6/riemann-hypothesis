import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Image columns of a two-vector frame with fixed products in a four-dimensional split form. -/

namespace Hearthline.FrameFiber

open Matrix

variable {R : Type*} [CommRing R] [StarRing R]

/-- Coordinates are e, x, z, and the vector dual to e. -/
def gram (N : R) : Matrix (Fin 4) (Fin 4) R :=
  !![0, 0, 0, 1; 0, 1, 0, 0; 0, 0, -N, 0; 1, 0, 0, 0]

/-- The two measured columns are the images of e and z. -/
def frame : Fin 2 → Fin 4 := ![0, 2]

def products (N : R) (M : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 2) (Fin 2) R :=
  (gram N * M).submatrix frame frame

def reading (N : R) : Matrix (Fin 2) (Fin 2) R := !![-1, 0; 0, -N]

def motion (a b : R) : Matrix (Fin 4) (Fin 4) R :=
  !![a, star b, 0, -1; b, 1, 0, 0; 0, 0, 1, 0; -1, 0, 0, 0]

/-- Solving the four output coordinate equations gives this inverse. -/
def reverse (a b : R) : Matrix (Fin 4) (Fin 4) R :=
  !![0, 0, 0, -1; 0, 1, 0, b; 0, 0, 1, 0; -1, star b, 0, star b * b - a]

theorem motion_reverse (a b : R) : motion a b * reverse a b = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [motion, reverse, Matrix.mul_apply, Fin.sum_univ_succ]

theorem reverse_motion (a b : R) : reverse a b * motion a b = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [motion, reverse, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The four terms are the two outer pairings, the positive x term, and the negative z term. -/
theorem paired_entry (N : R) (M : Matrix (Fin 4) (Fin 4) R) (i j : Fin 4) :
    (Mᴴ * gram N * M) i j = star (M 0 i) * M 3 j + star (M 1 i) * M 1 j -
      N * star (M 2 i) * M 2 j + star (M 3 i) * M 0 j := by
  simp [gram, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.conjTranspose_apply]
  ring

theorem motion_preserves (N a b : R) (h : a + star a = star b * b) :
    (motion a b)ᴴ * gram N * motion a b = gram N := by
  ext i j
  rw [paired_entry]
  fin_cases i <;> fin_cases j <;> simp [motion, gram, ← h]

theorem products_motion (N a b : R) : products N (motion a b) = reading N := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [products, gram, reading, frame, motion]

/-- The complete list of possible frame columns, written without choosing a completion to a basis. -/
def Columns (a b : R) (M : Matrix (Fin 4) (Fin 4) R) : Prop :=
  (∀ i, M i 0 = ![a, b, 0, -1] i) ∧ (∀ i, M i 2 = ![0, 0, 1, 0] i)

theorem motion_columns (a b : R) : Columns a b (motion a b) := by
  constructor <;> intro i <;> fin_cases i <;> rfl

/-- For a nonzero weight on z over a domain, the reading determines the whole z column.
The first column has exactly one trace equation left. -/
theorem columns_of_reading [IsDomain R] {N : R} (hN : N ≠ 0) {M : Matrix (Fin 4) (Fin 4) R}
    (hM : Mᴴ * gram N * M = gram N) (hZ : products N M = reading N) :
    ∃ a b, a + star a = star b * b ∧ Columns a b M := by
  have obs (i j : Fin 2) := congrFun (congrFun hZ i) j
  have h30 := obs 0 0
  have h32 := obs 0 1
  have h20 := obs 1 0
  have h22 := obs 1 1
  simp [products, frame, gram, reading, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, hN] at h30 h32 h20 h22
  have eqn (i j : Fin 4) := (paired_entry N M i j).symm.trans (congrFun (congrFun hM i) j)
  have q22 := eqn 2 2
  have q02 := eqn 0 2
  have q00 := eqn 0 0
  simp [gram, h30, h32, h20, h22] at q22 q02 q00
  have m02 : M 0 2 = 0 := by simpa [q22] using q02
  refine ⟨M 0 0, M 1 0, ?_, ?_⟩
  · linear_combination -q00
  · constructor <;> intro i <;> fin_cases i <;> simp [h30, h32, h20, h22, q22, m02]

/-- Over the integers the trace condition forces an even x-coordinate and gives all choices. -/
theorem integer_trace_iff (a b : ℤ) :
    a + star a = star b * b ↔ ∃ k : ℤ, a = 2 * k ^ 2 ∧ b = 2 * k := by
  simp only [star_trivial]
  constructor
  · intro h
    have he : Even (b * b) := ⟨a, h.symm⟩
    obtain ⟨k, hk⟩ := (Int.even_mul.mp he).elim id id
    refine ⟨k, ?_, by omega⟩
    rw [hk] at h
    nlinarith
  · rintro ⟨k, rfl, rfl⟩
    ring

end Hearthline.FrameFiber
