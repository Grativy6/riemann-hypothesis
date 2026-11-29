import AtFive
import TauCeti.NumberTheory.LocalField.PowerSubgroup.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

noncomputable section

namespace New.Selmer.CriticalDepth.Seven

open scoped NumberField
open Valued WithZero ValuativeRel IsLocalRing
private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide

/-- Every principal unit at a place of the quadratic field over five is a cube.
The two integer primes are already separated by 3+3−5=1. -/
theorem cube_at_five {v : FinPlace E} (hv : v ∈ placesDividing E 5) (u : (LocField v)ˣ)
    (hu : Valued.v u.val=1) (close : Valued.v (u.val-1)<1) : ∃ y, y^3=u := by
  have no_three : (3 : 𝓞 E) ∉ v.asIdeal := by
    intro h3
    have h5 : (5 : 𝓞 E) ∈ v.asIdeal := hv
    have one : (1 : 𝓞 E) ∈ v.asIdeal := by
      convert v.asIdeal.sub_mem (v.asIdeal.add_mem h3 h3) h5 using 1
      norm_num
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 one)
  have three : IsUnit (3 : (ValuativeRel.valuation (LocField v)).integer) := by
    apply (residue_ne_zero_iff_isUnit _).1
    rw [map_ofNat]
    intro zero
    apply no_three
    apply (v.ringChar_residueField_adicCompletion_dvd_iff (K:=E)).1
    exact (ringChar.spec _ 3).1 zero
  apply TauCeti.unitFiltration_one_le_range_powMonoidHom_of_isUnit three
  apply (v.mem_unitFiltration_adicCompletion_iff (K:=E)).2
  refine ⟨hu,?_⟩
  by_cases zero : Valued.v (u.val-1)=0
  · simp [zero]
  · rw [←WithZero.exp_log zero] at close ⊢
    rw [←WithZero.exp_zero] at close
    rw [WithZero.exp_lt_exp] at close
    rw [WithZero.exp_le_exp]
    omega

end New.Selmer.CriticalDepth.Seven
