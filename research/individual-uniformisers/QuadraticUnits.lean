import MarkedBlocks
import QuadraticGenerator

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Principal

open NumberField Function New.Selmer.CriticalDepth.Seven
open scoped Classical NumberField

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide

def baseGenerator (s : Site) : Fˣ := Units.mk0
  (algebraMap (𝓞 F) F (quadraticElement s)) (by
    intro van
    have h : quadraticElement s=0 := Subtype.ext van
    have prod := quadratic_norm s
    rw [h,zero_mul] at prod
    exact (Nat.cast_ne_zero.2 (Fact.out : Nat.Prime s.q).ne_zero) prod.symm)

theorem base_value (s : Site) : (baseGenerator s).val =
    (plain s:F)+(slope s:F)*orientedOmega := by
  change algebraMap (𝓞 F) F (quadraticElement s) = _
  simp only [quadraticElement,map_add,map_mul,map_natCast]
  rfl

theorem base_away (s : Site) (w : FinPlace F) (away : w ∉ placesDividing F s.q) :
    Valued.v (algebraMap F (LocField w) (baseGenerator s).val)=1 :=
  unit_away_of_product s _ _ (quadratic_norm s) w away

private theorem unit_of_residue (t : Site) {x : ℤ_[t.q]} (h : PadicInt.toZMod x ≠ 0) : IsUnit x := by
  apply IsLocalRing.notMem_maximalIdeal.mp
  rintro mem
  apply h
  apply RingHom.mem_ker.mp
  rwa [PadicInt.ker_toZMod]

private def ten (t : Site) : ℤ_[t.q]ˣ := (unit_of_residue t (x:=10) (by
  rw [map_ofNat];cases t <;> decide)).unit

/-- A single integral lift of the quadratic generator works throughout a given local orbit. -/
def localOmega (t : Site) (b : Bool) : ℤ_[t.q] :=
  (5-liftedDelta t b 0)*((ten t)⁻¹).val

private theorem ten_omega (t : Site) (b : Bool) : 10*localOmega t b=5-liftedDelta t b 0 := by
  change (ten t).val * ((5-liftedDelta t b 0)*((ten t)⁻¹).val) = _
  rw [mul_left_comm]
  change (5-liftedDelta t b 0)*((ten t*(ten t)⁻¹).val) = _
  simp

theorem omega_at (t : Site) (b : Bool) (j : Fin 3) :
    t.embedding (assignment b j) orientedOmega = ((localOmega t b : ℤ_[t.q]):ℚ_[t.q]) := by
  rw [embedded_omega_constant t b j,orientedOmega,map_div₀,map_sub,map_ofNat,map_ofNat,delta_under_embedding]
  apply (div_eq_iff (by norm_num : (10:ℚ_[t.q])≠0)).2
  have h := congrArg (PadicInt.Coe.ringHom (p:=t.q)) (ten_omega t b)
  simp only [map_mul,map_sub,map_ofNat,PadicInt.Coe.ringHom_apply] at h
  rw [mul_comm]
  exact h.symm

theorem omega_residue (t : Site) (b : Bool) :
    PadicInt.toZMod (localOmega t b) =
      if b then (t.omegaValue : ZMod t.q) else 1-(t.omegaValue : ZMod t.q) := by
  have h := congrArg PadicInt.toZMod (ten_omega t b)
  simp only [map_mul,map_sub,map_ofNat,orientation_of_each_place] at h
  have nonzero : (10:ZMod t.q)≠0 := by cases t <;> decide
  apply mul_left_cancel₀ nonzero
  rw [h]
  cases b <;> simp <;> ring

def localBase (s t : Site) (b : Bool) : ℤ_[t.q] :=
  (plain s:ℤ_[t.q])+(slope s:ℤ_[t.q])*localOmega t b

private def localConjugate (s t : Site) (b : Bool) : ℤ_[t.q] :=
  (plain s:ℤ_[t.q])+(slope s:ℤ_[t.q])*(1-localOmega t b)

theorem base_embedding (s t : Site) (b : Bool) (j : Fin 3) :
    t.embedding (assignment b j) (baseGenerator s).val = ((localBase s t b : ℤ_[t.q]):ℚ_[t.q]) := by
  rw [base_value]
  simp only [map_add,map_mul,map_natCast,omega_at,localBase,PadicInt.coe_add,PadicInt.coe_mul,PadicInt.coe_natCast]

private theorem conjugate_embedding (s t : Site) (b : Bool) (j : Fin 3) :
    t.embedding (assignment b j) (algebraMap (𝓞 F) F (quadraticComplement s)) =
      ((localConjugate s t b : ℤ_[t.q]):ℚ_[t.q]) := by
  change t.embedding (assignment b j) ((plain s:F)+(slope s:F)*(1-orientedOmega)) = _
  simp only [map_add,map_mul,map_sub,map_one,map_natCast,omega_at,localConjugate,
    PadicInt.coe_add,PadicInt.coe_mul,PadicInt.coe_sub,PadicInt.coe_one,PadicInt.coe_natCast]

private theorem local_norm (s t : Site) (b : Bool) :
    localBase s t b * localConjugate s t b = (s.q : ℤ_[t.q]) := by
  apply Subtype.ext
  have overF := congrArg (algebraMap (𝓞 F) F) (quadratic_norm s)
  simp only [map_mul,map_natCast] at overF
  have eq := congrArg (t.embedding (assignment b 0)) overF
  simp only [map_mul,map_natCast] at eq
  change t.embedding (assignment b 0) (baseGenerator s).val *
    t.embedding (assignment b 0) (algebraMap (𝓞 F) F (quadraticComplement s)) = (s.q:ℚ_[t.q]) at eq
  rw [base_embedding,conjugate_embedding] at eq
  exact eq

def positiveSlots : Finset Slots := Finset.univ.filter (fun p ↦ p.1=true)

theorem positive_factor (s t : Site) (b : Bool) (j : Fin 3) :
    divisorAt s positiveSlots t (b,j) = if s=t ∧ b=true then t.q else 1 := by
  simp [divisorAt,positiveSlots]

/-- Only the positive orbit has to be divided by q. Its surviving local unit is
the inverse of the conjugate quadratic factor. -/
theorem base_units (s : Site) (b : Bool) (j : Fin 3) :
    ∃ z : ℤ_[s.q]ˣ, s.embedding (assignment b j)
      ((baseGenerator s).val/(divisorAt s positiveSlots s (b,j):F))=(z.val:ℚ_[s.q]) := by
  rw [map_div₀,map_natCast,base_embedding,positive_factor]
  cases b
  · have nz : PadicInt.toZMod (localBase s s false) ≠ 0 := by
      simpa [localBase,omega_residue] using (plus_marker s).2
    let u := (unit_of_residue s nz).unit
    exact ⟨u,by simp [u]⟩
  · have nz : PadicInt.toZMod (localConjugate s s true) ≠ 0 := by
      simpa [localConjugate,omega_residue]
        using (plus_marker s).2
    let u := (unit_of_residue s nz).unit
    refine ⟨u⁻¹,?_⟩
    simp only [and_self,↓reduceIte]
    apply (div_eq_iff (Nat.cast_ne_zero.2 (Fact.out : Nat.Prime s.q).ne_zero)).2
    have prod := congrArg (PadicInt.Coe.ringHom (p:=s.q)) (local_norm s s true)
    simp only [map_mul,map_natCast,PadicInt.Coe.ringHom_apply] at prod
    rw [←prod,mul_left_comm]
    change _ = _ * (((u⁻¹*u).val : ℤ_[s.q]):ℚ_[s.q])
    simp

end New.Selmer.ClassTransfer.Sextic.Ray.Principal
