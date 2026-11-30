import FrameFiber
import Lib.General.Groups.BesselGroups

/-! The four coordinates and the fixed reading in the community project's own types. -/

namespace Hearthline.FrameFiber.Community

open Matrix
open Hearthline.FrameFiber

abbrev shape : New.Shape where
  ϱ := 1
  κ := Unit
  k₀ := ()

def coordinate : shape.BesselIndex → Fin 4
  | .inl _ => 0
  | .inr (.inl (.inl _)) => 1
  | .inr (.inl (.inr _)) => 2
  | .inr (.inr _) => 3

def numbering : shape.BesselIndex ≃ Fin 4 where
  toFun := coordinate
  invFun := ![Sum.inl 0, shape.indexX₀ (), shape.z, New.eStar 0]
  left_inv := by
    rintro (i | ((i | i) | i))
    · fin_cases i; rfl
    · cases i; rfl
    · cases i; rfl
    · fin_cases i; rfl
  right_inv := by intro i; fin_cases i <;> rfl

variable {R : Type*} [CommRing R]

abbrev relabel (M : Matrix (Fin 4) (Fin 4) R) : Matrix shape.BesselIndex shape.BesselIndex R :=
  M.submatrix numbering numbering

theorem project_gram (N : R) : (shape.middleGram N).splitGram = relabel (gram N) := by
  ext i j
  obtain ⟨i, rfl⟩ := numbering.symm.surjective i
  obtain ⟨j, rfl⟩ := numbering.symm.surjective j
  fin_cases i <;> fin_cases j <;> rfl

theorem numbered_frame : (fun i ↦ numbering (shape.besselFrame i)) = frame := by
  funext i; fin_cases i <;> rfl

variable [StarRing R]

/-- Each explicit matrix is an element of the project's unitary group on this shape. -/
def isometry (N a b : R) (h : a + star a = star b * b) : (shape.middleGram N).G := by
  let g : GL shape.BesselIndex R :=
    ⟨relabel (motion a b), relabel (reverse a b),
      by rw [relabel, relabel, submatrix_mul_equiv, motion_reverse, submatrix_one_equiv],
      by rw [relabel, relabel, submatrix_mul_equiv, reverse_motion, submatrix_one_equiv]⟩
  refine ⟨g, mem_unitaryGroupOf_iff.mpr ?_⟩
  change (relabel (motion a b))ᴴ * _ * relabel (motion a b) = _
  rw [project_gram, relabel, conjTranspose_submatrix, relabel, submatrix_mul_equiv,
    submatrix_mul_equiv, motion_preserves N a b h]

omit [StarRing R] in
theorem products_relabel (N : R) (M : Matrix (Fin 4) (Fin 4) R) :
    (shape.middleGram N).frameGram (relabel M) = products N M := by
  change ((shape.middleGram N).splitGram * relabel M).submatrix _ _ = _
  rw [project_gram, relabel, relabel, submatrix_mul_equiv, submatrix_submatrix]
  change (gram N * M).submatrix (fun i ↦ numbering (shape.besselFrame i))
    (fun i ↦ numbering (shape.besselFrame i)) = products N M
  rw [numbered_frame]
  rfl

theorem project_products (N a b : R) (h : a + star a = star b * b) :
    (shape.middleGram N).frameGram (isometry N a b h).val.val = reading N :=
  (products_relabel N (motion a b)).trans (products_motion N a b)

theorem project_middle (N a b : R) (h : a + star a = star b * b) (u v : R) :
    (New.frameImage (𝔰 := shape) (isometry N a b h).val.val *ᵥ ![u,v]) (shape.indexX₀ ()) =
      b * u := by
  change (∑ j : Fin 2, relabel (motion a b) (shape.indexX₀ ()) (shape.besselFrame j) *
    ![u, v] j) = b * u
  rw [Fin.sum_univ_two]
  change b * u + 0 * v = b * u
  ring

/-- Read the finite-coordinate classification in the project's basis. -/
theorem project_columns [IsDomain R] {N : R} (hn : N ≠ 0) (g : (shape.middleGram N).G)
    (hg : (shape.middleGram N).frameGram g.val.val = reading N) :
    ∃ a b, a + star a = star b * b ∧
      Columns a b (g.val.val.submatrix numbering.symm numbering.symm) := by
  let M := g.val.val.submatrix numbering.symm numbering.symm
  have back : relabel M = g.val.val := by simp [relabel, M]
  apply columns_of_reading hn (M := M)
  · have h := mem_unitaryGroupOf_iff.mp g.property
    change g.val.valᴴ * (shape.middleGram N).splitGram * g.val.val =
      (shape.middleGram N).splitGram at h
    rw [← back, project_gram, relabel, conjTranspose_submatrix, relabel,
      submatrix_mul_equiv, submatrix_mul_equiv] at h
    exact (Matrix.submatrix_injective numbering.surjective numbering.surjective) h
  · rwa [← products_relabel, back]

/-- An integer isometry for every choice of k. All have the same four frame products. -/
def integerIsometry (k : ℤ) : (shape.middleGram (2 : ℤ)).G :=
  isometry 2 (2 * k ^ 2) (2 * k) ((integer_trace_iff _ _).2 ⟨k, rfl, rfl⟩)

theorem integer_length (k u v : ℤ) :
    2 * ((New.frameImage (𝔰 := shape) (integerIsometry k).val.val *ᵥ ![u,v])
      (shape.indexX₀ ())) ^ 2 = 8 * k ^ 2 * u ^ 2 := by
  rw [integerIsometry, project_middle]
  ring

/-- Exactly which coefficient pairs have zero middle length for every isometry with this reading.
For all pairs the length at k=0 is zero, so this also characterizes constancy. -/
theorem constant_length_iff (u v : ℤ) :
    (∀ g : (shape.middleGram (2 : ℤ)).G, (shape.middleGram (2 : ℤ)).frameGram g.val.val = reading 2 →
      2 * ((New.frameImage (𝔰 := shape) g.val.val *ᵥ ![u,v]) (shape.indexX₀ ())) ^ 2 = 0) ↔
      u = 0 := by
  constructor
  · intro h
    have at_one := h (integerIsometry 1) (project_products ..)
    rw [integer_length] at at_one
    simpa using at_one
  · rintro rfl g hg
    obtain ⟨a, b, _, hc⟩ := project_columns (by decide : (2 : ℤ) ≠ 0) g hg
    have hz := hc.2 1
    change g.val.val (shape.indexX₀ ()) shape.z = 0 at hz
    change 2 * (∑ j : Fin 2, g.val.val (shape.indexX₀ ()) (shape.besselFrame j) *
      ![0, v] j) ^ 2 = 0
    rw [Fin.sum_univ_two]
    change 2 * (_ * 0 + g.val.val (shape.indexX₀ ()) shape.z * v) ^ 2 = 0
    simp [hz]

end Hearthline.FrameFiber.Community
