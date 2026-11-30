/-
This application uses the matrix and residue identification from
Lib.Adelic.TraceFormula.TestFunction in the pinned community edition. The multiplicity step uses
the kernel criterion through the injective inclusion of the valuation ring into its fraction field.
Source revision 955ed7bcf406b68788867754274231508dda061c, under Apache-2.0.
-/
import Lib.Adelic.TraceFormula.TestFunction
import PowerSpecialization

open New NumberField Polynomial Matrix IsLocalRing
open HearthlineSpecialization

namespace HearthlineTraceExample

/-- The actual local characteristic polynomial with a simple zero after reduction can only
be a power of exponent one. The multiplicity argument uses injectivity of the coefficient map. -/
theorem exponent_eq_one {E n : Type} [Field E] [NumberField E] [Fintype n] [DecidableEq n]
    {w : FinPlace E} {g : GL n (LocField w)} (hg : HasSimpleZero g)
    (Q : (LocField w)[X]) {j : ℕ} (h_pow : g.val.charpoly = Q ^ j) : j = 1 := by
  classical
  obtain ⟨h_int, h_simple⟩ : (∀ a b : n, Valued.v (g a b) ≤ 1) ∧
      (g.val.map residueOrZero).charpoly.rootMultiplicity 0 = 1 := hg
  let M : Matrix n n (LocInt w) := of fun a b ↦ ⟨g a b, h_int a b⟩
  have h_red : g.val.map residueOrZero = M.map (residue (LocInt w)) :=
    Matrix.ext fun a b ↦ residueOrZero_coe (M a b)
  have h_map : M.charpoly.map (algebraMap (LocInt w) (LocField w)) = Q ^ j := by
    rw [← charpoly_map, show M.map (algebraMap (LocInt w) (LocField w)) = g.val from rfl, h_pow]
  have hx : (M.charpoly.map (residue (LocInt w))).rootMultiplicity 0 = 1 := by
    rw [← charpoly_map, ← h_red, h_simple]
  have hdiv := dvd_after_injective_map (IsFractionRing.injective (LocInt w) (LocField w))
    (residue (LocInt w)) M.charpoly Q j 0 h_map
  exact Nat.dvd_one.mp (hx ▸ hdiv)

private local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- A multiplicity can survive in a field that has no polynomial square root of the result. -/
example :
    let p : ℤ[X] := -(X ^ 2)
    p.map (algebraMap ℤ ℂ) = (C Complex.I * X) ^ 2 ∧
    2 ∣ (p.map (Int.castRingHom (ZMod 3))).rootMultiplicity 0 ∧
    ¬ ∃ v : (ZMod 3)[X], p.map (Int.castRingHom (ZMod 3)) = v ^ 2 := by
  dsimp only
  have h : (-(X ^ 2) : ℤ[X]).map (algebraMap ℤ ℂ) = (C Complex.I * X) ^ 2 := by
    rw [mul_pow, ← C_pow, Complex.I_sq]
    simp
  refine ⟨h, dvd_after_injective_map (FaithfulSMul.algebraMap_injective ℤ ℂ)
    (Int.castRingHom (ZMod 3)) _ _ 2 0 h, ?_⟩
  rintro ⟨v, hv⟩
  have he := congrArg (fun t : (ZMod 3)[X] ↦ t.eval 1) hv
  have hsq : -(1 : ZMod 3) = (v.eval 1) ^ 2 := by simpa using he
  exact (show ∀ a : ZMod 3, -(1 : ZMod 3) ≠ a ^ 2 by decide) _ hsq

end HearthlineTraceExample
