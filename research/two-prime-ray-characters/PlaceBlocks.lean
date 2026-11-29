import AuxiliaryFrames
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Semilocal

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray

open IsDedekindDomain NumberField
open scoped Classical TensorProduct NumberField AdicCompletionExtension

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide

private local instance : Fact (Nat.Prime 2869771) := ⟨New.Selmer.LengthAudit.CrossReadings.atFirst.prime⟩
private local instance : Fact (Nat.Prime 12622943) := ⟨New.Selmer.LengthAudit.CrossReadings.atSecond.prime⟩

namespace Site

variable (s : Site)

abbrev prime : Nat.Primes := ⟨s.q,Fact.out⟩
abbrev basePlace : HeightOneSpectrum ℤ := Rat.HeightOneSpectrum.primesEquiv.symm s.prime
abbrev Above := {w : FinPlace F // w.asIdeal.LiesOver s.basePlace.asIdeal}

private local instance baseAlgebra : Algebra ℚ (s.basePlace.adicCompletion ℚ) :=
  HeightOneSpectrum.instAlgebraAdicCompletion ℤ ℚ s.basePlace

private theorem base_ideal : s.basePlace.asIdeal = Ideal.span {(s.q : ℤ)} := by
  change (Ideal.span {(s.q : ℤ)}).map (Rat.IsIntegralClosure.intEquiv ℤ).symm = _
  rw [Ideal.map_span]
  simp

theorem above_divides (w : s.Above) : w.val ∈ placesDividing F s.q := by
  have mem : (s.q : ℤ) ∈ s.basePlace.asIdeal := s.base_ideal ▸ Ideal.subset_span (by simp)
  rw [w.property.over] at mem
  change algebraMap ℤ (𝓞 F) (s.q : ℤ) ∈ w.val.asIdeal at mem
  change (s.q : 𝓞 F) ∈ w.val.asIdeal
  simpa only [map_natCast] using mem

abbrev Base := s.basePlace.adicCompletion ℚ

def toBase : ℚ_[s.q] ≃ₐ[ℚ] s.Base := (Padic.adicCompletionEquiv ℤ s.prime).toAlgEquiv

/-- Read a tuple of completions over the base completion. This is an algebra map
over that base, which will identify the single local factor it reads. -/
def linearRead (e : F →ₐ[ℚ] ℚ_[s.q]) : (∀ w : s.Above, LocField w.val) →ₐ[s.Base] s.Base :=
  (Algebra.TensorProduct.lift (AlgHom.id s.Base s.Base) (s.toBase.toAlgHom.comp e)
    (fun _ _ ↦ Commute.all _ _)).comp
    (s.basePlace.adicCompletionSemilocalEquiv ℚ (𝓞 F) F).symm.toAlgHom

theorem linear_diagonal (e : F →ₐ[ℚ] ℚ_[s.q]) (a : F) :
    s.linearRead e (fun w ↦ algebraMap F (LocField w.val) a) = s.toBase (e a) := by
  simp [linearRead]

/-- Evaluate the tuple of actual completions over the rational prime through
a specified rational embedding of the named sextic. -/
def blockMap (e : F →ₐ[ℚ] ℚ_[s.q]) :
    (∀ w : s.Above, LocField w.val) →+* ℚ_[s.q] :=
  s.toBase.symm.toRingHom.comp (s.linearRead e).toRingHom

theorem block_diagonal (e : F →ₐ[ℚ] ℚ_[s.q]) (a : F) :
    s.blockMap e (fun w ↦ algebraMap F (LocField w.val) a) = e a := by
  change s.toBase.symm (s.linearRead e _) = _
  rw [s.linear_diagonal,AlgEquiv.symm_apply_apply]

def input (e : F →ₐ[ℚ] ℚ_[s.q]) : (𝔸f F)ˣ →* ℚ_[s.q]ˣ :=
  Units.map ((s.blockMap e).comp (RingHom.pi (fun w : s.Above ↦ evalAt w.val))).toMonoidHom

theorem input_principal (e : F →ₐ[ℚ] ℚ_[s.q]) (a : Fˣ) :
    s.input e (principalIdele a) = Units.map e.toMonoidHom a := by
  apply Units.ext
  exact s.block_diagonal e a.val

theorem input_congr (e : F →ₐ[ℚ] ℚ_[s.q]) {x y : (𝔸f F)ˣ}
    (agree : ∀ w : s.Above, ideleAt w.val x = ideleAt w.val y) :
    s.input e x = s.input e y := by
  apply Units.ext
  apply congrArg (s.blockMap e)
  funext w
  exact congrArg Units.val (agree w)

end Site

/-- Put back exactly the local components above the two selected rational primes. -/
def keepPair (x : (𝔸f F)ˣ) : (𝔸f F)ˣ :=
  ∏ w : PairPlace, locIdele (underlying w) (ideleAt (underlying w) x)

theorem kept_at (x : (𝔸f F)ˣ) (w : PairPlace) :
    ideleAt (underlying w) (keepPair x) = ideleAt (underlying w) x := by
  rw [keepPair,map_prod,Finset.prod_eq_single w]
  · simp
  · intro j _ different
    exact ideleAt_locIdele_of_ne (underlying_injective.ne different.symm) _
  · simp

theorem Site.input_kept (s : Site) (e : F →ₐ[ℚ] ℚ_[s.q]) (x : (𝔸f F)ˣ) :
    s.input e (keepPair x) = s.input e x := by
  apply s.input_congr e
  intro w
  have divides := s.above_divides w
  cases s with
  | first => exact kept_at x (.inl ⟨w.val, divides⟩)
  | second => exact kept_at x (.inr ⟨w.val, divides⟩)

end New.Selmer.ClassTransfer.Sextic.Ray
