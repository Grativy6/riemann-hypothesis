import ArithmeticGap
import SelmerObservation
import Mathlib.NumberTheory.Padics.PadicIntegers

noncomputable section
open New New.Selmer Hearthline.CyclicProbe Hearthline.ValuationRows
open Hearthline.ArithmeticGap Hearthline.SelmerObservation

namespace Hearthline.UnboundedRows

abbrev Coeff := MvPolynomial ℕ ℤ
def rows (σ : G) (I : Set ℕ) := equations σ ((fun i : ℕ ↦ (MvPolynomial.X i : Coeff)) '' I)

abbrev measured {R : Type} [CommRing R] (ev : Coeff →+* R) (σ : G) (I : Set ℕ)
    (B : Type) [AddCommGroup B] [Module R B] :=
  selmerModule (fun _ : G ↦ (1 : Matrix Unit Unit R)) places (mapRel ev '' rows σ I) B

theorem measured_eq {R : Type} [CommRing R] (ev : Coeff →+* R) (σ : G) (I : Set ℕ)
    (B : Type) [AddCommGroup B] [Module R B] :
    measured ev σ I B = family places σ ((fun i : ℕ ↦ ev (MvPolynomial.X i)) '' I) B := by
  simp [measured, family, rows, equations, Set.image_image, map_row]

/-- Each finite choice of original rows misses an independent variable. A single
nonzero 17-torsion value distinguishes the resulting specialized arithmetic modules. -/
theorem omitted_variable {σ : G} (u : G → ZMod 17) (lc : IsLocallyConstant u)
    (add : ∀ g h, u (g*h) = u g + u h) (unr : ∀ g ∈ inertiaAbove placesᶜ, u g = 0)
    (hit : u σ = 1) (F : Finset ℕ) (R B : Type) [CommRing R] [AddCommGroup B] [Module R B]
    (hm : ∀ b : B, (17:ℕ) • b = 0) {b : B} (hb : b ≠ 0) :
    ∃ ev : Coeff →+* R, ∃ z ∈ measured ev σ F B, z σ () = b ∧ z ∉ measured ev σ Set.univ B := by
  let j := F.sup id + 1
  have outside : j ∉ F := fun h ↦ (Nat.not_succ_le_self (F.sup id)) (Finset.le_sup (f := id) h)
  let ev : Coeff →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) (fun i ↦ if i = j then 1 else 0)
  let c (i : ℕ) := ev (MvPolynomial.X i)
  have off (i : ℕ) (hi : i ∈ F) : c i = 0 := by
    have ne : i ≠ j := fun eq ↦ outside (eq ▸ hi)
    simp [c, ev, ne]
  have live : c j = 1 := by simp [c, ev]
  obtain ⟨z, hz, at_one⟩ := (possible_values u lc add unr hit (c '' (F : Set ℕ)) hm b).2 <| by
    rintro _ ⟨i,hi,rfl⟩
    rw [off i hi, zero_smul]
  refine ⟨ev,z,(measured_eq ev σ F B).symm ▸ hz,at_one,?_⟩
  intro hall
  rw [measured_eq] at hall
  have killed := (test_equations (c '' Set.univ) z).1 (mem_selmerModule_iff.1 hall).2.2.1
    (c j) ⟨j, Set.mem_univ j, rfl⟩
  rw [live,one_smul,at_one] at killed
  exact hb killed

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- One fixed Galois element and one fixed DVR suffice. After the rows have been
selected, specialize into the 17-adic integers and read in their principal quotient. -/
theorem no_uniform_original_rows :
    ∃ σ : G, ∀ F : Finset ℕ, ∃ ev : Coeff →+* ℤ_[17],
      ∃ z ∈ measured ev σ F (QuotSpan (17 : ℤ_[17])), z σ () = 1 ∧
        z ∉ measured ev σ Set.univ (QuotSpan (17 : ℤ_[17])) := by
  obtain ⟨u, lc, add, unr, σ, hit⟩ := exists_arithmetic_reading
  have live : (1 : QuotSpan (17 : ℤ_[17])) ≠ 0 := by
    intro dead
    have killed : Ideal.Quotient.mk (Ideal.span {(17 : ℤ_[17])}) (1 : ℤ_[17]) = 0 := by simpa using dead
    have unit : IsUnit (17 : ℤ_[17]) := isUnit_iff_dvd_one.2 ((Ideal.Quotient.eq_zero_iff_dvd _ _).1 killed)
    exact (PadicInt.prime_p (p := 17)).not_isUnit (by simpa using unit)
  exact ⟨σ, fun F ↦ omitted_variable u lc add unr hit F ℤ_[17] _
    (fun b ↦ nsmul_quot_eq_zero (ℓ := 17) (M := 1) (by simp) b) live⟩

end Hearthline.UnboundedRows
