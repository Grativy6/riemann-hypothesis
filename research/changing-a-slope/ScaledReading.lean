import ActualReplacement

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Selection.Change

open Function NumberField Multiplicative New.Selmer.CriticalDepth New.Selmer.CriticalDepth.Seven
open Principal New.Selmer.ClassTransfer.Sextic.Ray.Action
open scoped Classical NumberField New.Selmer.DatumAudit.Cubic

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : Algebra E Ω := (Ω.fieldEmb E).toAlgebra

/-- After scaling a class with unit inertia reading, the remaining slope ambiguity is exactly
the annihilator of the scale. Both local equations are included. -/
theorem scaled_passes {A : Type*} [CommRing A] {z : Gal(Ω/E) → A} {s : A} {f : Gal(Ω/E)}
    (ok : passes z s f) (unit : IsUnit (z (lies marked).tameGenerator)) (a v : A) :
    passes (fun g ↦ a*z g) v f ↔ a*(v-s)=0 := by
  have first : z (lies marked).tameGenerator=s*z f := ok true
  have product : IsUnit (s*z f) := first ▸ unit
  have fu := (IsUnit.mul_iff.1 product).2
  constructor
  · intro h
    have other : a*z (lies marked).tameGenerator=v*(a*z f) := h true
    rw [first] at other
    apply fu.mul_left_injective
    change a*(v-s)*z f=0*z f
    rw [zero_mul]
    linear_combination -other
  · intro h b
    dsimp only
    rw [ok b]
    linear_combination -(z (idOrConjInv b f))*h

/-- In any integral domain, cancellation before taking the quotient identifies the exact
annihilator of a power of a nonzero element, including the endpoints m = 0 and r = 0. -/
theorem ann_power {R : Type*} [CommRing R] [IsDomain R] {p : R} (hp : p≠0) (m r : ℕ) (x : R) :
    Ideal.Quotient.mk (Ideal.span {p^(m+r)}) (p^r*x)=0 ↔ p^m ∣ x := by
  rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton,pow_add,mul_comm (p^m) (p^r)]
  exact mul_dvd_mul_iff_left (pow_ne_zero _ hp)

theorem level_ann (O : CoeffRing 17) (v s : O.val) :
    (17:Level O)*(reduce O v-reduce O s)=0 ↔ (17:O.val) ∣ v-s := by
  have eq : (17:Level O)*(reduce O v-reduce O s)=reduce O ((17:O.val)*(v-s)) := by
    rw [map_mul,map_sub,map_ofNat]
  rw [eq]
  simpa only [reduce,pow_one] using
    (ann_power (R:=O.val) (p:=17) (by norm_num) 1 1 (v-s))

/-- In the same global Selmer datum the unscaled class selects one slope modulo 289.
Its nonzero multiple by 17 selects precisely one congruence class modulo 17. -/
theorem named_one_digit :
    ∃ (O : CoeffRing 17) (S : Finset (FinPlace E)) (γ₀ : Gal(Ω/E))
      (T : SelmerDatum 17 S γ₀ O.val Unit) (e : SourceRing →+* O.val),
      IsTorsionLevel (fun _ : Unit ↦ T) 2 ∧ T.β=0 ∧ T.ρ=DatumAudit.lineRep (e.toMonoidHom.comp character) ∧
      (17:Level O)≠0 ∧ (∃ f : Gal(Ω/E), IsFrob P₀ v₀.q f) ∧
      ∀ f : Gal(Ω/E), IsFrob P₀ v₀.q f → ∃ (s : O.val) (z : Gal(Ω/E) → Level O),
        IsUnit (z (lies marked).tameGenerator) ∧ (17:Level O)*z (lies marked).tameGenerator≠0 ∧
        ∀ (q : ℕ) (χ : Gal(Ω/E) →* Multiplicative (ZMod q)) (v : O.val),
          ((fun g (_ : Unit) ↦ z g) ∈ singleAt T χ f v ↔ reduce O v=reduce O s) ∧
          ((fun g (_ : Unit) ↦ (17:Level O)*z g) ∈ singleAt T χ f v ↔ (17:O.val) ∣ v-s) := by
  obtain ⟨O,S,γ₀,T,e,level,beta0,rho,alive,hasF,axes⟩ := named_axes
  refine ⟨O,S,γ₀,T,e,level,beta0,rho,alive,hasF,?_⟩
  intro f hf
  obtain ⟨s,_,z,_,_,mem,_,unit,_,onlyZ,_⟩ := axes f hf
  have stays : (fun g (_ : Unit) ↦ (17:Level O)*z g) ∈ ModuleAt T :=
    (ModuleAt T).smul_mem (17:O.val) mem
  have markedNonzero : (17:Level O)*z (lies marked).tameGenerator≠0 := by
    intro eq
    exact alive (unit.mul_left_injective (eq.trans (zero_mul _).symm))
  refine ⟨s,z,unit,markedNonzero,?_⟩
  intro q χ v
  exact ⟨(in_single_iff T mem χ f v).trans (onlyZ _),
    ((in_single_iff T stays χ f v).trans (scaled_passes ((onlyZ _).2 rfl) unit 17 _)).trans
      (level_ann O v s)⟩

end New.Selmer.ClassTransfer.Sextic.Ray.Selection.Change
