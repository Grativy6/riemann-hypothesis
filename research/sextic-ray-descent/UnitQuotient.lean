import UnitLifting

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace New.Selmer.ClassTransfer.Sextic.UnitTest

open Function New.Selmer.CriticalDepth.Seven
open scoped Classical NumberField

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide

private local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

abbrev powers := (powMonoidHom 17 : GlobalUnits →* GlobalUnits).range
abbrev UnitQuotient := GlobalUnits ⧸ powers
abbrev project := QuotientGroup.mk' powers

theorem quotient_exponent (a : UnitQuotient) : a ^ 17 = 1 := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective powers a
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).2 ⟨x,rfl⟩

private theorem reduce_power (a : UnitQuotient) (e : ℤ) :
    a ^ (e : ZMod 17).val = a ^ e := by
  rw [← zpow_natCast, ZMod.val_intCast]
  have zero : a ^ (17 : ℤ) = 1 := quotient_exponent a
  calc a ^ (e % 17) = a ^ (e % 17) * (a ^ (17 : ℤ)) ^ (e / 17) := by rw [zero,one_zpow]; exact (_root_.mul_one (a ^ (e % 17))).symm
       _ = a ^ e := by
         calc _ = a ^ (e % 17) * a ^ (17 * (e / 17)) := congrArg (a ^ (e % 17) * ·) (zpow_mul a 17 (e / 17)).symm
              _ = a ^ (e % 17 + 17 * (e / 17)) := (zpow_add ..).symm
              _ = _ := congrArg (fun z : ℤ ↦ a ^ z) (Int.emod_add_mul_ediv e 17)

def combinations (units : Fin 5 → GlobalUnits) (a : Fin 5 → ZMod 17) : UnitQuotient :=
  ∏ i, project (units i) ^ (a i).val

private theorem torsion_vanishes (u : CommGroup.torsion GlobalUnits) : project u.val = 1 := by
  have ord : project u.val ^ orderOf u.val = 1 := by rw [← map_pow,pow_orderOf_eq_one,map_one]
  have cop := ((by decide : Nat.Prime 17).coprime_iff_not_dvd.2 (torsion_unit_order u)).symm
  apply orderOf_eq_one_iff.1
  exact Nat.dvd_one.1 (cop.gcd_eq_one ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one ord)
    (orderOf_dvd_of_pow_eq_one (quotient_exponent _)))

private theorem old_surjects : Surjective (combinations fundamental) := by
  intro x
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective powers x
  obtain ⟨⟨u,e⟩,eq,-⟩ := TauCeti.NumberField.SUnit.exist_unique_eq_mul_prod S17 a
  let indices := finCongr five_generators
  refine ⟨fun i ↦ (e (indices.symm i) : ZMod 17), ?_⟩
  rw [eq,map_mul,map_prod,torsion_vanishes]
  dsimp only
  rw [_root_.one_mul (∏ i, project ((TauCeti.NumberField.SUnit.fundSystem S17 i) ^ e i))]
  unfold combinations
  simp_rw [reduce_power, map_zpow]
  exact indices.symm.prod_comp (fun k ↦ project (TauCeti.NumberField.SUnit.fundSystem S17 k) ^ e k)

private local instance : Finite UnitQuotient := Finite.of_surjective _ old_surjects

/-- An independent five-tuple modulo 17 spans the quotient, since the earlier five
fundamental units already bound its cardinality. -/
theorem quotient_covered (units : Fin 5 → GlobalUnits) (ind : Injective (combinations units)) :
    Surjective (combinations units) := by
  have size := le_antisymm (Nat.card_le_card_of_injective _ ind) (Nat.card_le_card_of_surjective _ old_surjects)
  exact (Nat.bijective_iff_injective_and_card _).2 ⟨ind,size⟩ |>.2

theorem test_independent_units {C : Type*} [CommGroup C] (units : Fin 5 → GlobalUnits)
    (ind : Injective (combinations units)) (n : ℕ) (f : GlobalUnits →* C)
    (killed : ∀ x : GlobalUnits, f x ^ (17 ^ n) = 1) (tests : ∀ i, f (units i) = 1) : ∀ x, f x = 1 := by
  apply test_at_all_levels units _ n f killed tests
  intro x
  obtain ⟨a, equality⟩ := quotient_covered units ind (project x)
  let l := ∏ i, units i ^ (a i).val
  have inL : l ∈ Subgroup.closure (Set.range units) :=
    Subgroup.prod_mem _ fun i _ ↦ Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_range_self i)) _
  have eq : project l = project x := by
    simpa [l,combinations,map_prod,map_pow] using equality
  have ker : x / l ∈ powers := (QuotientGroup.eq_one_iff _).1 (show project (x/l)=1 by rw [map_div,eq]; exact div_self' (project x))
  obtain ⟨y,hy⟩ := ker
  change y ^ 17 = x / l at hy
  exact ⟨l,inL,y,by rw [hy]; exact (mul_div_cancel l x).symm⟩

end New.Selmer.ClassTransfer.Sextic.UnitTest
