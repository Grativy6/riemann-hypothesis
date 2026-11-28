import New.Congruences.Selmer.OneSystem
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Tactic

noncomputable section
open New New.Selmer Matrix.Module

namespace Hearthline.ValuationRows

variable {R B G : Type*} [CommRing R] [AddCommGroup B] [Module R B]

def row (g : G) (r : R) : G →₀ Matrix Unit Unit R := Finsupp.single g (r • 1)
def ends (g : G) (x y : R) : Set (G →₀ Matrix Unit Unit R) := {row g (x*x),row g (y*y)}
def middle (g : G) (x y : R) : Set (G →₀ Matrix Unit Unit R) := insert (row g (x*y)) (ends g x y)

theorem row_test (g : G) (r : R) (z : G → Unit → B) :
    relEval B (row g r) z = 0 ↔ r • z g () = 0 := by
  simp [row, funext_iff]
  exact ⟨fun h ↦ h (), fun h i ↦ by cases i; exact h⟩

theorem ends_test (g : G) (x y : R) (z : G → Unit → B) :
    z ∈ obeying (ends g x y) B ↔ (x*x) • z g () = 0 ∧ (y*y) • z g () = 0 := by
  simp only [mem_obeying, ends, Set.forall_mem_insert, Set.forall_mem_singleton, row_test]

theorem middle_test (g : G) (x y : R) (z : G → Unit → B) :
    z ∈ obeying (middle g x y) B ↔ (x*y) • z g () = 0 ∧ z ∈ obeying (ends g x y) B := by
  simp only [middle, mem_obeying, Set.forall_mem_insert, row_test]

/-- Comparison of divisibility for this pair is sufficient. The target module B can
be arbitrary. -/
theorem same_equations (g : G) (x y : R) (cmp : x ∣ y ∨ y ∣ x) :
    obeying (middle g x y) B = obeying (ends g x y) B := by
  ext z
  rw [middle_test, and_iff_right_iff_imp]
  intro h
  obtain ⟨hx, hy⟩ := (ends_test _ _ _ _).1 h
  rcases cmp with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · rw [show x*(x*c) = c*(x*x) by ring, mul_smul, hx, smul_zero]
  · rw [show y*c*y = c*(y*y) by ring, mul_smul, hy, smul_zero]

theorem map_row {O : Type*} [CommRing O] (ev : R →+* O) (g : G) (x : R) :
    mapRel ev (row g x) = row g (ev x) := by
  simp only [row, mapRel, Finsupp.mapRange_single]
  congr 1
  ext i j
  cases i; cases j
  simp [Matrix.map_apply, Matrix.smul_apply]

theorem map_ends {O : Type*} [CommRing O] (ev : R →+* O) (g : G) (x y : R) :
    mapRel ev '' ends g x y = ends g (ev x) (ev y) := by
  simp only [ends, Set.image_insert_eq, Set.image_singleton, map_row, map_mul]

theorem map_middle {O : Type*} [CommRing O] (ev : R →+* O) (g : G) (x y : R) :
    mapRel ev '' middle g x y = middle g (ev x) (ev y) := by
  simp only [middle, Set.image_insert_eq, map_row, map_ends, map_mul]

/-- At every prevaluation target, all local constraints in the two Selmer modules
are identical, for any representation and any coefficient module. -/
theorem selmer_same_at_valuation {E O : Type} [Field E] [EmbeddedNumberField E]
    [CommRing O] [PreValuationRing O] (ev : R →+* O) (x y : R) (g : Gal(Ω/E))
    (ρ : Gal(Ω/E) → Matrix Unit Unit O) (S : Set (FinPlace E))
    (B' : Type) [AddCommGroup B'] [Module O B'] :
    selmerModule ρ S (mapRel ev '' middle g x y) B' =
      selmerModule ρ S (mapRel ev '' ends g x y) B' := by
  rw [map_middle, map_ends]
  ext z
  simp only [mem_selmerModule_iff, same_equations (B := B') g (ev x) (ev y)
    (ValuationRing.dvd_total _ _)]

theorem square_rows_trivial {R B G : Type*} [CommRing R] [AddCommGroup B] [Module R B]
    (g : G) (x y : R) (hx : x*x = 0) (hy : y*y = 0) (z : G → Unit → B) :
    z ∈ obeying (ends g x y) B := by
  rw [ends_test, hx, hy]
  exact ⟨zero_smul R _, zero_smul R _⟩

theorem smul_quotient_one {R : Type*} [CommRing R] (a r : R) :
    r • (1 : QuotSpan a) = Ideal.Quotient.mk (Ideal.span {a}) r := by
  change (Ideal.Quotient.mk _ r) * 1 = _
  exact mul_one _

end Hearthline.ValuationRows
