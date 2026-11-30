import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

/-! Determinants of endomorphisms that preserve a scalar Gram matrix. -/

namespace Hearthline.ScalarGram

open Matrix

variable {R ι : Type*} [CommRing R] [StarRing R] [DecidableEq ι] [Fintype ι]

/-- The scalars whose product with a is zero. -/
abbrev ann (a : R) : Ideal R := Ideal.torsionOf R R a

/-- The form-preserving equation, imposed directly on a matrix. -/
def Preserves (a : R) (M : Matrix ι ι R) : Prop :=
  Mᴴ * (a • (1 : Matrix ι ι R)) * M = a • 1

omit [StarRing R] in
private theorem smul_eq_iff_quot (a : R) (P Q : Matrix ι ι R) :
    a • P = a • Q ↔
      (Ideal.Quotient.mk (ann a)).mapMatrix P = (Ideal.Quotient.mk (ann a)).mapMatrix Q := by
  have entry (x y : R) : a * x = a * y ↔
      Ideal.Quotient.mk (ann a) x = Ideal.Quotient.mk (ann a) y := by
    rw [Ideal.Quotient.eq]
    change a * x = a * y ↔ (x - y) * a = 0
    rw [sub_mul, sub_eq_zero, mul_comm x, mul_comm y]
  exact ⟨fun h ↦ Matrix.ext fun i j ↦ (entry _ _).mp (congr_fun₂ h i j),
    fun h ↦ Matrix.ext fun i j ↦ (entry _ _).mpr (congr_fun₂ h i j)⟩

/-- Reduce the entries by the annihilator before taking a determinant. -/
theorem preserves_iff_quot (a : R) (M : Matrix ι ι R) :
    Preserves a M ↔ (Ideal.Quotient.mk (ann a)).mapMatrix (Mᴴ * M) = 1 := by
  simp only [Preserves, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, smul_eq_iff_quot,
    map_one]

/-- The error in the norm of the determinant is annihilated by a. -/
theorem det_error {a : R} {M : Matrix ι ι R} (hM : Preserves a M) :
    star M.det * M.det - 1 ∈ ann a := by
  let f := Ideal.Quotient.mk (ann a)
  have hq : f.mapMatrix (Mᴴ * M) = 1 := (preserves_iff_quot a M).mp hM
  apply Ideal.Quotient.eq.mp
  calc f (star M.det * M.det)
      = (f.mapMatrix (Mᴴ * M)).det := by rw [← f.map_det, det_mul, det_conjTranspose]
    _ = f 1 := by rw [hq, det_one, map_one]

private def marked (i : ι) (u : R) : Matrix ι ι R :=
  diagonal fun j ↦ if j = i then u else 1

omit [StarRing R] in
private theorem det_marked (i : ι) (u : R) : (marked i u).det = u := by
  simp [marked, det_diagonal, Finset.prod_ite_eq']

private theorem marked_preserves (i : ι) {a u : R} (hu : star u * u - 1 ∈ ann a) :
    Preserves a (marked i u) := by
  let f := Ideal.Quotient.mk (ann a)
  have heq : f (star u * u) = f 1 := Ideal.Quotient.eq.mpr hu
  rw [preserves_iff_quot, marked, diagonal_conjTranspose, diagonal_mul_diagonal]
  change (diagonal _).map f = _
  rw [diagonal_map (map_zero f), diagonal_eq_one]
  funext j
  by_cases hij : j = i
  · simpa [hij] using heq
  · simp [hij]

/-- In any positive size, the scalar condition describes every possible determinant exactly. -/
theorem exists_det_iff (i : ι) (a d : R) :
    (∃ M : Matrix ι ι R, Preserves a M ∧ M.det = d) ↔ star d * d - 1 ∈ ann a := by
  constructor
  · rintro ⟨M, hM, rfl⟩
    exact det_error hM
  · intro hd
    exact ⟨marked i d, marked_preserves i hd, det_marked i d⟩

/-- Tests on individual scalar determinants detect invertibility in every positive matrix size. -/
theorem all_isUnit_iff_scalar (i : ι) (a : R) :
    (∀ M : Matrix ι ι R, Preserves a M → IsUnit M) ↔
      ∀ d : R, star d * d - 1 ∈ ann a → IsUnit d := by
  constructor
  · intro h d he
    obtain ⟨M, hM, rfl⟩ := (exists_det_iff i a d).2 he
    exact (isUnit_iff_isUnit_det M).mp (h M hM)
  · intro h M hM
    exact (isUnit_iff_isUnit_det M).mpr (h M.det (det_error hM))

/-- Every preserving matrix is invertible precisely when ann(a) lies in the Jacobson radical.
Self-adjointness guarantees that this ideal is stable under the involution. -/
theorem all_isUnit_iff (i : ι) (a : R) (ha : star a = a) :
    (∀ M : Matrix ι ι R, Preserves a M → IsUnit M) ↔ ann a ≤ Ring.jacobson R := by
  rw [all_isUnit_iff_scalar i]
  constructor
  · intro hd x hx
    apply Ring.mem_jacobson_iff.mpr
    intro y
    let v := x * y
    have hv : v ∈ ann a := (ann a).mul_mem_right y hx
    have hs : star v ∈ ann a := by
      change star v * a = 0
      have h := congrArg star (show v * a = 0 from hv)
      simpa only [star_mul, ha, star_zero, mul_comm a] using h
    have herr : star (v + 1) * (v + 1) - 1 ∈ ann a := by
      have heq : star (v + 1) * (v + 1) - 1 = star v * v + star v + v := by
        rw [star_add, star_one]
        ring
      rw [heq]
      exact (ann a).add_mem ((ann a).add_mem ((ann a).mul_mem_left (star v) hv) hs) hv
    exact hd (v + 1) herr
  · intro h d hd
    exact isUnit_of_mul_isUnit_right <| Ideal.isUnit_of_sub_one_mem_jacobson _ (h hd)

/-- Among invertible preserving matrices, the unitary-determinant condition can be tested on
scalars, in any fixed positive size. -/
theorem all_norm_one_iff (i : ι) (a : R) :
    (∀ M : Matrix ι ι R, Preserves a M → IsUnit M → star M.det * M.det = 1) ↔
      ∀ u : R, IsUnit u → star u * u - 1 ∈ ann a → star u * u = 1 := by
  constructor
  · intro h u hu he
    obtain ⟨M, hM, hd⟩ := (exists_det_iff i a u).2 he
    subst u
    exact h M hM ((isUnit_iff_isUnit_det M).mpr hu)
  · intro h M hM hu
    exact h M.det ((isUnit_iff_isUnit_det M).mp hu) (det_error hM)

end Hearthline.ScalarGram
