import TwoPrimeEmbeddings

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Site

open Function
variable (s : Site)

private theorem root_nonzero : (s.rootOfUnity : ZMod s.q) ≠ 0 := by
  intro h
  have eq := s.root_power.1
  rw [h,zero_pow (by decide : 289≠0)] at eq
  exact zero_ne_one eq

def zeta : (ZMod s.q)ˣ := Units.mk0 _ s.root_nonzero

theorem primitive : IsPrimitiveRoot s.zeta 289 := by
  have pow : s.zeta^289=1 := Units.ext s.root_power.1
  have ne : s.zeta^17≠1 := fun h ↦ s.root_power.2 (congrArg Units.val h)
  obtain ⟨k,le,h⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 17) (m:=2)).1
    (orderOf_dvd_of_pow_eq_one pow)
  apply IsPrimitiveRoot.iff_orderOf.2
  interval_cases k
  · have hz : s.zeta=1 := orderOf_eq_one_iff.1 (by simpa using h)
    exact (ne (by rw [hz,one_pow])).elim
  · exact (ne (by simpa only [h,pow_one] using pow_orderOf_eq_one s.zeta)).elim
  · exact h

private def powerImage : (ZMod s.q)ˣ →* Subgroup.zpowers s.zeta :=
  (powMonoidHom s.cofactor).codRestrict _ (fun x ↦ by
    rw [s.primitive.zpowers_eq]
    change (x ^ s.cofactor)^289 = 1
    rw [←pow_mul,s.cofactor_spec]
    exact Units.ext (ZMod.pow_card_sub_one_eq_one x.ne_zero))

/-- The residue logarithm at the specified generator, with values modulo 289.
Only the order of its projected root of unity is required. -/
def residueLog : (ZMod s.q)ˣ →* Multiplicative (ZMod 289) :=
  s.primitive.zmodEquivZPowers.symm.toMultiplicative.toMonoidHom.comp s.powerImage

theorem residue_log_eq (x : (ZMod s.q)ˣ) (j : ℕ)
    (h : (x.val)^s.cofactor = (s.rootOfUnity : ZMod s.q)^j) :
    (s.residueLog x).toAdd = (j : ZMod 289) := by
  have eq : s.powerImage x = ⟨s.zeta^j,Subgroup.npow_mem_zpowers _ _⟩ := Subtype.ext (Units.ext h)
  change s.primitive.zmodEquivZPowers.symm (Additive.ofMul (s.powerImage x)) = _
  rw [eq]
  exact s.primitive.zmodEquivZPowers_symm_apply_pow j

private def stripped (x : ℚ_[s.q]ˣ) : ℚ_[s.q] := x.val * (s.q : ℚ_[s.q])^(-x.val.valuation)

private theorem norm_stripped (x : ℚ_[s.q]ˣ) : ‖s.stripped x‖=1 := by
  rw [stripped,norm_mul,Padic.norm_eq_zpow_neg_valuation x.ne_zero,Padic.norm_p_zpow,neg_neg,zpow_neg]
  exact inv_mul_cancel₀ (zpow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : Nat.Prime s.q).ne_zero))

private def integerPart (x : ℚ_[s.q]ˣ) : ℤ_[s.q] := ⟨s.stripped x,(s.norm_stripped x).le⟩

private def reducePart : ℚ_[s.q]ˣ →* ZMod s.q where
  toFun x := PadicInt.toZMod (s.integerPart x)
  map_one' := by
    have h : s.integerPart 1 = 1 := Subtype.ext (by simp [integerPart,stripped])
    rw [h,map_one]
  map_mul' x y := by
    rw [←map_mul]
    apply congrArg PadicInt.toZMod
    apply Subtype.ext
    change s.stripped (x*y) = s.stripped x * s.stripped y
    simp only [stripped,Units.val_mul,Padic.valuation_mul x.ne_zero y.ne_zero,neg_add,
      zpow_add₀ (show (s.q : ℚ_[s.q]) ≠ 0 from Nat.cast_ne_zero.2 (Fact.out : Nat.Prime s.q).ne_zero)]
    ring

private def unitResidue : ℚ_[s.q]ˣ →* (ZMod s.q)ˣ := s.reducePart.toHomUnits

private theorem unit_at (x : ℚ_[s.q]ˣ) (a : ℤ_[s.q]) (ha : x.val=a) (nz : PadicInt.toZMod a≠0) :
    (s.unitResidue x).val = PadicInt.toZMod a := by
  have unit : IsUnit a := by
    by_contra bad
    apply nz
    apply RingHom.mem_ker.mp
    rw [PadicInt.ker_toZMod,IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
    exact bad
  have eq : (s.q : ℝ)^(-x.val.valuation)=1 :=
    (Padic.norm_eq_zpow_neg_valuation x.ne_zero).symm.trans (ha ▸ PadicInt.isUnit_iff.mp unit)
  have lt : (1:ℝ)<s.q := by exact_mod_cast (Fact.out : Nat.Prime s.q).one_lt
  have idx : -x.val.valuation = (0:ℤ) := (zpow_right_injective₀ (zero_lt_one.trans lt) lt.ne')
    (eq.trans (zpow_zero _).symm)
  change PadicInt.toZMod (s.integerPart x) = PadicInt.toZMod a
  exact congrArg PadicInt.toZMod (Subtype.ext (by change s.stripped x = _; simpa [stripped,idx] using ha))

def localLog : ℚ_[s.q]ˣ →* Multiplicative (ZMod 289) := s.residueLog.comp s.unitResidue

theorem local_log_unit (x : ℚ_[s.q]ˣ) (a : ℤ_[s.q]) (ha : x.val=a) (nz : PadicInt.toZMod a≠0)
    (j : ℕ) (test : (PadicInt.toZMod a)^s.cofactor = (s.rootOfUnity : ZMod s.q)^j) :
    (s.localLog x).toAdd = (j : ZMod 289) := by
  apply s.residue_log_eq
  rwa [s.unit_at x a ha nz]

end New.Selmer.ClassTransfer.Sextic.Ray.Site
