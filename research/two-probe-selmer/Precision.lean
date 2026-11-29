import AlignedFamily
import NamedDatum

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Action

open NumberField New.Selmer.CriticalDepth New.Selmer.CriticalDepth.Seven
open scoped Classical NumberField New.Selmer.DatumAudit.Cubic

private local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
variable (O : CoeffRing 17)

/-- The actual test module at the second power of 17 in a project coefficient ring. -/
abbrev Level := QuotSpan ((17:O.val)^2)

/-- Reduction from O to the second level. -/
def reduce : O.val →+* Level O := Ideal.Quotient.mk _

theorem level_kills : (289:Level O)=0 := by
  have zero : reduce O ((17:O.val)^2)=0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
  calc (289:Level O) = reduce O ((17:O.val)^2) := by rw [map_pow,map_ofNat];norm_num
       _ = 0 := zero

def modMap : ZMod 289 →+* Level O :=
  ZMod.castHom ((CharP.cast_eq_zero_iff (Level O) (ringChar (Level O)) 289).1 (level_kills O)) _

/-- In the actual quotient 17 still survives. Cancelling it in O would otherwise
make it a unit there, although it has norm less than one and every element of O has norm at most one. -/
theorem seventeen_survives : (17:Level O)≠0 := by
  intro zero
  have mem : (17:O.val) ∈ Ideal.span {((17:O.val)^2)} := Ideal.Quotient.eq_zero_iff_mem.1
    (show reduce O (17:O.val)=0 by simpa only [map_ofNat] using zero)
  obtain ⟨u,eq⟩ := Ideal.mem_span_singleton.1 mem
  have eq' : (17:O.val)*1=17*(17*u) := by linear_combination eq
  have one := mul_left_cancel₀ (by norm_num : (17:O.val)≠0) eq'
  have lift : (1 : PadicAlgCl 17)=17*(u : PadicAlgCl 17) := congrArg Subtype.val one
  have size := congrArg norm lift
  rw [norm_one,norm_mul] at size
  exact (mul_le_of_le_one_right (norm_nonneg _) (CoeffRing.norm_le_one u)).trans_lt
    (PadicAlgCl.norm_p_lt_one 17) |>.ne size.symm

end New.Selmer.ClassTransfer.Sextic.Ray.Action
