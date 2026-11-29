import SplitPlaces
import TauCeti.RingTheory.DedekindDomain.AdicValuation.IntegersExtension

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Site

open IsDedekindDomain NumberField Valued
open scoped Classical AdicCompletionExtension

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
variable (s : Site)

private local instance baseAlgebra : Algebra ℚ s.Base :=
  HeightOneSpectrum.instAlgebraAdicCompletion ℤ ℚ s.basePlace

/-- Transport a rational p-adic integer into the actual completed integer ring. -/
def integerMap (w : s.Above) : ℤ_[s.q] →+* LocInt w.val :=
  (HeightOneSpectrum.adicCompletionIntegersExtension ℚ F s.basePlace w.val).comp
    (PadicInt.adicCompletionIntegersEquiv ℤ s.prime).toRingHom

theorem integerMap_coe (w : s.Above) (z : ℤ_[s.q]) :
    ((s.integerMap w z : LocInt w.val) : LocField w.val) =
      algebraMap s.Base (LocField w.val) (s.toBase (z : ℚ_[s.q])) := by
  change ((HeightOneSpectrum.adicCompletionIntegersExtension ℚ F s.basePlace w.val
    (PadicInt.adicCompletionIntegersEquiv ℤ s.prime z)) : LocField w.val) = _
  rw [HeightOneSpectrum.coe_adicCompletionIntegersExtension,PadicInt.coe_adicCompletionIntegersEquiv_apply]
  rfl

theorem transported_unit (e : F →ₐ[ℚ] ℚ_[s.q]) (a : F) (u : ℤ_[s.q]ˣ)
    (eq : e a = (u.val : ℚ_[s.q])) :
    v (algebraMap F (LocField (s.slot e).val) a) = 1 := by
  let u' := Units.map (s.integerMap (s.slot e)).toMonoidHom u
  have h : algebraMap F (LocField (s.slot e).val) a = (u'.val : LocField (s.slot e).val) := by
    rw [← s.local_diagonal e a,eq]
    exact (s.integerMap_coe _ _).symm
  rw [h]
  exact HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.1 u'.isUnit

end New.Selmer.ClassTransfer.Sextic.Ray.Site
