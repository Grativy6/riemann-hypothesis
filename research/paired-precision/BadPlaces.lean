import KernelLocal

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete

open Function Filter NumberField Multiplicative Matrix.Module New.Selmer.CriticalDepth New.Selmer.CriticalDepth.Seven
open Principal New.Selmer.ClassTransfer.Sextic.Ray.Action
open scoped Classical NumberField Topology New.Selmer.DatumAudit.Cubic

private local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : Algebra E Ω := (Ω.fieldEmb E).toAlgebra

variable {O : CoeffRing 17} {S : Finset (FinPlace E)} {γ₀ : Gal(Ω/E)}
  (T : SelmerDatum 17 S γ₀ O.val Unit) (e : SourceRing →+* O.val)
  (rho : T.ρ=DatumAudit.lineRep (e.toMonoidHom.comp character))
  {z : Gal(Ω/E) → Level O} (mem : (fun g (_ : Unit) ↦ z g) ∈ ModuleAt T)

include mem rho in
theorem inertia_at_normalizing_place {v : FinPlace E} {P : ClosurePlace} (hP : IsPlaceOver P v)
    (five : v ∈ placesDividing E 5) (inert : T.γ ∈ inertiaGroup Gal(Ω/E) P) :
    ∀ g ∈ inertiaGroup Gal(Ω/E) P, z g=0 := by
  let c (g : Gal(Ω/E)) (_ : Unit) := z g
  have hc : ∀ g h, c (g*h)=c g+T.ρ g • c h := (mem_selmerModule_iff.1 mem).1
  have lc : IsLocallyConstant c := (mem_selmerModule_iff.1 mem).2.2.2
  let action := affineAction hc
  have h_one : c 1=0 := by simpa using hc 1 1
  have near : ∀ᶠ g : Gal(Ω/E) in nhds 1, g ∈ inertiaGroup Gal(Ω/E) P → action g=1 := by
    filter_upwards [lc.eventually_eq 1,locally_constant.eventually_eq 1] with g eq hchar _
    have linear : T.ρ g=1 := by simp [rho,DatumAudit.lineRep_scalar,hchar]
    exact Equiv.ext fun b ↦ by simp [action,affineAction_apply,eq,h_one,linear]
  have hB (b : Level O) : (17^2:ℕ) • b=0 := by
    change (289:ℕ) • b=0
    rw [nsmul_eq_mul];change (289:Level O)*b=0;rw [level_kills,zero_mul]
  have order (g : Gal(Ω/E)) (_ : g ∈ inertiaGroup Gal(Ω/E) P) : T.ρ (g^3)=1 := by
    rw [rho,DatumAudit.lineRep_scalar]
    simp [value_cube]
  have iter (g : Gal(Ω/E)) (hg : g ∈ inertiaGroup Gal(Ω/E) P) (m : ℕ) (x : Unit → Level O) :
      (affineAction hc (g^3)^m) x=x+m • c (g^3) := by
    rw [affineAction_pow_apply hc (α:=1) (by simpa using order g hg)]
    simp [Nat.cast_smul_eq_nsmul]
  have power (g : Gal(Ω/E)) (hg : g ∈ inertiaGroup Gal(Ω/E) P) :
      action g^(3*(17^2:ℕ))=1 := by
    rw [pow_mul,←map_pow]
    ext x i
    change ((affineAction hc (g^3))^(17^2)) x i=x i
    rw [iter g hg (17^2) x]
    change x i+(17^2:ℕ) • c (g^3) i=x i
    rw [hB,add_zero]
  have h3 : P.valuation (3:Ω)=1 := hP.valuation_natCast_eq_one_iff.2
    (fun h ↦ (show ¬5∣3 by decide) ((v.natCast_mem_iff_dvd (p:=5) five).1 h))
  have h17 : P.valuation (17:Ω)=1 := hP.valuation_natCast_eq_one_iff.2
    (fun h ↦ (show ¬5∣17 by decide) ((v.natCast_mem_iff_dvd (p:=5) five).1 h))
  have prime : P.valuation ((3*(17^2):ℕ):Ω)=1 := by
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,map_mul,map_pow,h3,h17,one_pow,mul_one]
  obtain ⟨i,hi⟩ := (hP.tame_inertia action near prime power ⟨T.γ,inert⟩).1
  intro g hg
  obtain ⟨j,hj⟩ := (hP.tame_inertia action near prime power ⟨g,hg⟩).1
  have comm : Commute (action T.γ) (action g) := by
    change action T.γ=action hP.tameGenerator^i at hi
    change action g=action hP.tameGenerator^j at hj
    rw [hi,hj]
    exact (Commute.refl _).pow_pow _ _
  have eq := DFunLike.congr_fun comm.eq (0 : Unit → Level O)
  change action T.γ (action g 0)=action g (action T.γ 0) at eq
  have normal : c T.γ=0 := funext fun _ ↦ at_normalizer T mem
  simp only [action,affineAction_apply,smul_zero,add_zero,normal,zero_add,T.ρ_γ,smul_assoc,one_smul] at eq
  have fix : reduce O T.ζ*z g=z g := congrFun eq ()
  have unit : IsUnit (reduce O T.ζ-1) := by simpa only [map_sub,map_one] using T.isUnit_ζ_sub_one.map (reduce O)
  apply unit.mul_right_injective
  change (reduce O T.ζ-1)*z g=(reduce O T.ζ-1)*0
  linear_combination fix

include rho mem in
theorem kernel_at_five {v5 : FinPlace E} (five : v5 ∈ placesDividing E 5)
    (shape : S=insert v5 (placesDividing E 17).toFinite.toFinset) {v : FinPlace E} {P : ClosurePlace}
    (atP : IsPlaceOver P v) (hv : v ∈ placesDividing E 5) (h : character.ker)
    (inert : h.val ∈ inertiaGroup Gal(Ω/E) P) : z h.val=0 := by
  obtain ⟨w,hw,A,hA,hγ⟩ := T.γ_mem_inertiaAbove
  have old := T.subset hw.1
  rw [shape,Finset.mem_insert] at old
  obtain rfl : w=v5 := old.resolve_right (fun x ↦ hw.2 (by simpa using x))
  obtain rfl : v=w := unique_five hv five
  obtain ⟨g,shift⟩ := atP.exists_smul Gal(Ω/E) hA
  have hi : g*h.val*g⁻¹ ∈ inertiaGroup Gal(Ω/E) A := shift ▸ inert.conj g
  exact zero_via_conjugation T e rho mem g h (inertia_at_normalizing_place T e rho mem hA five hγ _ hi)

end New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete
