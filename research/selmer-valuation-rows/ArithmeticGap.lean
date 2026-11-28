import ValuationRows
import CyclicCharacter
import ThickPoint
import Mathlib.Tactic

noncomputable section
open New New.Selmer MvPolynomial Matrix.Module
open Hearthline.ThickPoint Hearthline.CyclicProbe Hearthline.ValuationRows

namespace Hearthline.ArithmeticGap

abbrev G := Gal(Ω/ℚ)
abbrev places := placesDividing ℚ 103
abbrev X₀ : Poly := MvPolynomial.X (0 : Fin 2)
abbrev X₁ : Poly := MvPolynomial.X (1 : Fin 2)

-- These are the actual relation sets passed to OneSystem.
abbrev original (σ : G) := ends σ X₀ X₁
abbrev augmented (σ : G) := middle σ X₀ X₁

/-- The two inputs give identical actual Selmer submodules at every valuation target,
for every coefficient module there. Their equality holds for any twist and representation. -/
theorem all_valuation_points (σ : G) (O : Type) [CommRing O] [PreValuationRing O]
    (ev : Poly →+* O) (ρ : G → Matrix Unit Unit O) (B : Type) [AddCommGroup B] [Module O B] :
    selmerModule ρ places (mapRel ev '' augmented σ) B =
      selmerModule ρ places (mapRel ev '' original σ) B :=
  selmer_same_at_valuation ev X₀ X₁ σ ρ places B

/-- The very same equality in the project's parameter-space definition, including arbitrary
polynomial-point coordinates. -/
theorem oneSystem_points (σ : G) {ι : Type} [Fintype ι] {q : ℕ}
    (h : ι → G →* Multiplicative (ZMod q)) (ρ : G → Matrix Unit Unit Poly)
    (O : Type) [CommRing O] [PreValuationRing O] (ev : Poly →+* O) (z : ι → O) :
    selmerAtPoint 17 1 h ρ places (augmented σ) ev z =
      selmerAtPoint 17 1 h ρ places (original σ) ev z :=
  all_valuation_points σ O ev (pointTwist h z ev ρ) _

/-- At a characteristic-zero nonreduced point, an ordinary Galois cocycle survives both
square rows and fails the mixed row. Its value at σ is the actual residue 1. -/
theorem arithmetic_witness :
    ∃ σ : G, ∃ c : G → Unit → Residues, c σ () = 1 ∧
      c ∈ selmerModule (fun _ : G ↦ (1 : Matrix Unit Unit ThickInt)) places
        (mapRel point '' original σ) Residues ∧
      c ∉ selmerModule (fun _ : G ↦ (1 : Matrix Unit Unit ThickInt)) places
        (mapRel point '' augmented σ) Residues := by
  obtain ⟨u, lc, add, unr, σ, at_one⟩ := exists_arithmetic_reading
  let c (g : G) (_ : Unit) : Residues := from17 (u g)
  have hit : c σ () = 1 := by simp [c, at_one]
  refine ⟨σ, c, hit, ?_, ?_⟩
  · rw [show mapRel point '' original σ = ends σ x y by rw [original, map_ends, point_x, point_y]]
    refine mem_selmerModule_iff.2 ⟨?_, ?_, square_rows_trivial σ x y thick_identities.1 thick_identities.2.1 c, ?_⟩
    · intro g h
      funext i
      simp [c, add g h]
    · intro g hg
      funext i
      simp [c, unr g hg]
    · exact lc.comp fun a _ ↦ from17 a
  · intro live
    rw [show mapRel point '' augmented σ = middle σ x y by rw [augmented, map_middle, point_x, point_y]] at live
    have dead := ((middle_test _ _ _ _).1 (mem_selmerModule_iff.1 live).2.2.1).1
    rw [hit] at dead
    exact mixed_ne_mod_seventeen ((smul_quotient_one (17 : ThickInt) (x*y)).symm.trans dead)

/-- All hypotheses on group, permitted places, exponent, and triviality on the open subgroup
in the actual matrix presentation can be met at once. -/
theorem fits_presentation :
    places.Finite ∧ (∀ b : Residues, (17:ℕ) • b = 0) ∧
    (∀ g ∈ (⊤ : OpenSubgroup G), ∀ b : Unit → Residues,
      (1 : Matrix Unit Unit ThickInt) • b = b) := by
  exact ⟨finite_natCast_mem 103, nsmul_quot_eq_zero (ℓ := 17) (M := 1) (by simp),
    fun _ _ b ↦ one_smul _ b⟩

end Hearthline.ArithmeticGap
