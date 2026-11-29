import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace New.Selmer.CriticalDepth

open Matrix

/-- Columns are the two twist increments and the residual contribution of 17².
The four rows are the two Frobenius readings at each of the two prime norms. -/
def chart {K : Type*} [CommRing K] (z w : K) : Matrix (Fin 4) (Fin 3) K :=
  !![-6*z-6*w, 14*z, -2*z-4*w;
      -2*z+8*w, 14*w, 4*z+2*w;
      12*z, 15*z-2*w, -110*z+10*w;
      60*z-6*w, 77*z-12*w, 70*z-5*w]

def selectRows : Fin 4 → Fin 3 → Fin 4 :=
  ![![0,1,2], ![0,1,3], ![0,2,3], ![1,2,3]]

def minor {K : Type*} [CommRing K] (j : Fin 4) (z w : K) : K :=
  ((chart z w).submatrix (selectRows j) id).det

private theorem minor0 {K : Type*} [CommRing K] (z w : K) :
    minor 0 z w = -1988*z^3 + 22876*z^2*w + 7596*z*w^2 - 800*w^3 := by
  simp [minor,chart,selectRows,Matrix.det_fin_three,Matrix.submatrix]
  ring

private theorem minor1 {K : Type*} [CommRing K] (z w : K) :
    minor 1 z w = 7476*z^3 - 9016*z^2*w - 3752*z*w^2 + 324*w^3 := by
  simp [minor,chart,selectRows,Matrix.det_fin_three,Matrix.submatrix]
  ring

private theorem minor2 {K : Type*} [CommRing K] (z w : K) :
    minor 2 z w = -161328*z^3 - 25038*z^2*w + 11970*z*w^2 - 732*w^3 := by
  simp [minor,chart,selectRows,Matrix.det_fin_three,Matrix.submatrix]
  ring

private theorem minor3 {K : Type*} [CommRing K] (z w : K) :
    minor 3 z w = -18944*z^3 - 23078*z^2*w - 136*z*w^2 + 176*w^3 := by
  simp [minor,chart,selectRows,Matrix.det_fin_three,Matrix.submatrix]
  ring

/-- The measured minors recover both cubes in every characteristic-17 field. -/
theorem recover_cubes {K : Type*} [Field K] [CharP K 17] (z w : K) :
    7*minor 0 z w + 11*minor 1 z w + 5*minor 3 z w = z^3 ∧
    6*minor 1 z w + 2*minor 2 z w + 8*minor 3 z w = w^3 := by
  have hp : (17:K)=0 := (CharP.cast_eq_zero_iff K 17 17).2 dvd_rfl
  rw [minor0,minor1,minor2,minor3]
  constructor
  · linear_combination (-1553*z^3 - 3202*z^2*w + 660*z*w^2 - 68*w^3)*hp
  · linear_combination (-25256*z^3 - 16988*z^2*w + 20*z*w^2 + 111*w^3)*hp

/-- A surviving normalized residual reading cannot satisfy all four local equations at
a layer with a nonzero increment or a nonzero residue-cardinality contribution. -/
theorem no_next_layer {K : Type*} [Field K] [CharP K 17] (z w : K) (direction : Fin 3 → K)
    (active : direction ≠ 0) (equations : (chart z w) *ᵥ direction = 0) : z=0 ∧ w=0 := by
  have gone (j : Fin 4) : minor j z w = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.1
    refine ⟨direction,active,?_⟩
    funext r
    exact congrFun equations (selectRows j r)
  obtain ⟨hz,hw⟩ := recover_cubes z w
  simp only [gone,mul_zero,add_zero] at hz hw
  exact ⟨eq_zero_of_pow_eq_zero hz.symm,eq_zero_of_pow_eq_zero hw.symm⟩

/-- Switching the sign at a conjugate prime acts in the trace coordinates Z,W by this
matrix divided by D=1+2ξ, where ξ²+ξ+1=0. -/
theorem conjugate_sign {K : Type*} [CommRing K] (ξ a b : K) (h : ξ^2+ξ+1=0) :
    (1+2*ξ)*(a-b) = (a+b)+2*(ξ*a+ξ^2*b) ∧
    (1+2*ξ)*(ξ*a-ξ^2*b) = -2*(a+b)-(ξ*a+ξ^2*b) := by
  constructor
  · linear_combination (-2*b)*h
  · linear_combination (2*a-2*b*(ξ-1))*h

theorem signs_and_norms :
    ((67903-387238)*(387238-2414630)*(2414630-67903) : ZMod 2869771) = 5*(2*261465-1) ∧
    ((6468336-7763401)*(7763401-11014149)*(11014149-6468336) : ZMod 12622943)=5*(2*3124421-1) ∧
    2869771 = 1+289*9930 ∧ 12622943 = 1+289*43678 ∧ 9930%17=2 ∧ 43678%17=5 := by decide

/-- The first prime alone misses an affine direction already over the prime field. -/
theorem one_prime_misses :
    (chart (1 : ZMod 17) 0 *ᵥ ![2,1,1]) = ![0,0,14,12] ∧
    (chart (1 : ZMod 17) 0 *ᵥ ![0,13,1]) = ![10,4,0,0] := by decide

/-- At the same actual twist direction each prime by itself misses a line.
The first prime misses (12,1) and the second misses (7,1). -/
theorem distinct_missing_lines :
    (chart (12 : ZMod 17) 1 *ᵥ ![7,2,1]) = ![0,0,3,7] ∧
    (chart (7 : ZMod 17) 1 *ᵥ ![7,2,1]) = ![12,16,0,0] := by decide

theorem common_direction {K : Type*} [Field K] [CharP K 17] (ξ : K) (root : ξ^2+ξ+1=0) :
    (1+2*ξ)*(9+ξ)=7 ∧ (1+2*ξ)*(5+10*ξ)=2 := by
  have hp : (17:K)=0 := (CharP.cast_eq_zero_iff K 17 17).2 dvd_rfl
  constructor
  · linear_combination 2*root + ξ*hp
  · linear_combination 20*root - hp

end New.Selmer.CriticalDepth
