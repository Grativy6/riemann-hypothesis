import RootsAt137

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.UnitTest

private local instance : Fact (Nat.Prime 137) := ⟨by decide⟩

private def stripped (x : ℚ_[137]ˣ) : ℚ_[137] :=
  x.val * (137 : ℚ_[137]) ^ (-x.val.valuation)

private theorem norm_stripped (x : ℚ_[137]ˣ) : ‖stripped x‖ = 1 := by
  rw [stripped, norm_mul, Padic.norm_eq_zpow_neg_valuation x.ne_zero,
    show ‖(137 : ℚ_[137]) ^ (-x.val.valuation)‖ = (137 : ℝ) ^ x.val.valuation by
      simpa using Padic.norm_p_zpow (p := 137) (-x.val.valuation)]
  rw [zpow_neg]
  exact inv_mul_cancel₀ (zpow_ne_zero _ (by norm_num : (137:ℝ) ≠ 0))

private def integerPart (x : ℚ_[137]ˣ) : ℤ_[137] := ⟨stripped x, (norm_stripped x).le⟩

/-- Divide by the chosen power of 137 and reduce the remaining unit. -/
def read137 : ℚ_[137]ˣ →* ZMod 137 where
  toFun x := PadicInt.toZMod (integerPart x)
  map_one' := by
    change PadicInt.toZMod (integerPart 1) = 1
    have h : integerPart 1 = 1 := Subtype.ext (by simp [integerPart,stripped])
    rw [h,map_one]
  map_mul' x y := by
    rw [← map_mul]
    apply congrArg PadicInt.toZMod
    apply Subtype.ext
    change stripped (x*y) = stripped x * stripped y
    simp only [stripped, Units.val_mul, Padic.valuation_mul x.ne_zero y.ne_zero, neg_add,
      zpow_add₀ (by norm_num : (137 : ℚ_[137]) ≠ 0)]
    ring

theorem read_unit (x : ℚ_[137]ˣ) (a : ℤ_[137]) (ha : x.val = a)
    (nonzero : PadicInt.toZMod a ≠ 0) : read137 x = PadicInt.toZMod a := by
  have unit : IsUnit a := by
    by_contra bad
    apply nonzero
    apply RingHom.mem_ker.mp
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact bad
  have eq : (137 : ℝ) ^ (-x.val.valuation) = 1 :=
    (Padic.norm_eq_zpow_neg_valuation x.ne_zero).symm.trans (ha ▸ PadicInt.isUnit_iff.mp unit)
  have index : -x.val.valuation = (0:ℤ) :=
    (zpow_right_injective₀ (by norm_num : (0:ℝ)<137) (by norm_num : (137:ℝ) ≠ 1)) (eq.trans (zpow_zero _).symm)
  change PadicInt.toZMod (integerPart x) = _
  apply congrArg PadicInt.toZMod
  exact Subtype.ext (by change stripped x = _; simpa [stripped,index] using ha)

private def digit (a : ZMod 137) : ZMod 17 :=
  ((List.finRange 17).find? fun i ↦ (119 : ZMod 137) ^ i.val = a ^ 8).getD 0 |>.val

private theorem identifies_digit (a : ZMod 137) (nz : a ≠ 0) :
    (119 : ZMod 137) ^ (digit a).val = a ^ 8 := by
  set_option maxRecDepth 8192 in
  exact (by decide : ∀ b : ZMod 137, b ≠ 0 → (119 : ZMod 137) ^ (digit b).val = b ^ 8) a nz

private theorem powers_injective : Function.Injective (fun i : ZMod 17 ↦ (119 : ZMod 137) ^ i.val) := by
  set_option maxRecDepth 8192 in decide

private theorem add_digits (a b : ZMod 17) :
    (119 : ZMod 137) ^ (a + b).val = 119 ^ a.val * 119 ^ b.val := by
  set_option maxRecDepth 8192 in
  exact (by decide : ∀ a b : ZMod 17, (119 : ZMod 137) ^ (a + b).val = 119 ^ a.val * 119 ^ b.val) a b

/-- Reduce the unit part, take the eighth power, and read its exponent on 119. -/
def powerReading : ℚ_[137]ˣ →* Multiplicative (ZMod 17) where
  toFun x := Multiplicative.ofAdd (digit (read137 x))
  map_one' := by change digit (read137 1) = 0; rw [map_one]; decide
  map_mul' x y := by
    change digit (read137 (x*y)) = digit (read137 x) + digit (read137 y)
    apply powers_injective
    change (119:ZMod 137) ^ _ = 119 ^ _
    rw [add_digits, identifies_digit _ ((Group.isUnit x).map read137).ne_zero,
      identifies_digit _ ((Group.isUnit y).map read137).ne_zero,
      identifies_digit _ ((Group.isUnit (x*y)).map read137).ne_zero, map_mul, mul_pow]

theorem powerReading_of_unit (x : ℚ_[137]ˣ) (a : ℤ_[137]) (ha : x.val = a) (j : ZMod 17)
    (nz : PadicInt.toZMod a ≠ 0) (proof : PadicInt.toZMod a ^ 8 = (119 : ZMod 137) ^ j.val) :
    (powerReading x).toAdd = j := by
  apply powers_injective
  change (119 : ZMod 137) ^ (digit (read137 x)).val = _
  rw [identifies_digit _ ((Group.isUnit x).map read137).ne_zero, read_unit x a ha nz, proof]

end New.Selmer.ClassTransfer.Sextic.UnitTest
