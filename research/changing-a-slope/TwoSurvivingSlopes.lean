import SlopeScope

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Selection.Change

open Function NumberField Multiplicative New.Selmer.CriticalDepth New.Selmer.CriticalDepth.Seven
open Principal New.Selmer.ClassTransfer.Sextic.Ray.Action
open scoped Classical NumberField New.Selmer.DatumAudit.Cubic

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : Algebra E Ω := (Ω.fieldEmb E).toAlgebra

def passes {A : Type*} [CommRing A] (z : Gal(Ω/E) → A) (s : A) (f : Gal(Ω/E)) : Prop :=
  ∀ b, z (idOrConjInv b (lies marked).tameGenerator)=s*z (idOrConjInv b f)

/-- A unit inertia reading of a passing class makes its direct Frobenius reading a unit.
This direct reading determines its slope even when the coefficient ring has zero divisors. -/
theorem only_slope {A : Type*} [CommRing A] {z : Gal(Ω/E) → A} {s : A} {f : Gal(Ω/E)}
    (hs : passes z s f) (strong : IsUnit (z (lies marked).tameGenerator)) (v : A) :
    passes z v f ↔ v=s := by
  constructor
  · intro hv
    have first : z (lies marked).tameGenerator=s*z f := hs true
    have second : z (lies marked).tameGenerator=v*z f := hv true
    have prod : IsUnit (s*z f) := first ▸ strong
    exact (IsUnit.mul_iff.1 prod).2.mul_left_injective (second.symm.trans first)
  · rintro rfl
    exact hs

/-- In this normalized ray family two slope tests with unit difference have only zero in common. -/
theorem no_common_ray {A : Type*} [CommRing A] (k : ZMod 289 →+* A) (r : SourceRing →+* A)
    (γ : Gal(Ω/E)) (mark : character γ=xi) {f : Gal(Ω/E)} (hf : IsFrob P₀ v₀.q f)
    {u v : A} {z : Gal(Ω/E) → A} (rep : Realizes k r γ u v z)
    {s t : A} (gap : IsUnit (t-s)) (hs : passes z s f) (ht : passes z t f) : z=0 := by
  apply integral_ties_kill_family k r γ mark hf 0 rep
  intro b
  have killed : (t-s)*z (idOrConjInv b f)=0 := by linear_combination hs b-ht b
  have quiet := gap.mul_right_injective (killed.trans (mul_zero _).symm)
  rw [hs b,quiet,mul_zero,map_zero,zero_mul]

/-- Two different classes at the same actual place, datum, generator and Frobenius. Each passes
at exactly one residue slope and the difference of those slopes is a unit. -/
theorem named_axes :
    ∃ (O : CoeffRing 17) (S : Finset (FinPlace E)) (γ₀ : Gal(Ω/E))
      (T : SelmerDatum 17 S γ₀ O.val Unit) (e : SourceRing →+* O.val),
      IsTorsionLevel (fun _ : Unit ↦ T) 2 ∧ T.β=0 ∧ T.ρ=DatumAudit.lineRep (e.toMonoidHom.comp character) ∧
      (17:Level O)≠0 ∧ (∃ f : Gal(Ω/E), IsFrob P₀ v₀.q f) ∧
      ∀ f : Gal(Ω/E), IsFrob P₀ v₀.q f → ∃ (s t : O.val) (z w : Gal(Ω/E) → Level O),
        IsUnit (reduce O t-reduce O s) ∧ (fun g (_ : Unit) ↦ z g) ∈ ModuleAt T ∧
        (fun g (_ : Unit) ↦ w g) ∈ ModuleAt T ∧
        IsUnit (z (lies marked).tameGenerator) ∧ IsUnit (w (lies marked).tameGenerator) ∧
        (∀ v : Level O, passes z v f ↔ v=reduce O s) ∧
        (∀ v : Level O, passes w v f ↔ v=reduce O t) := by
  obtain ⟨O,S,γ₀,T,e,hlevel,hbeta,rho,marker,family⟩ := named_family
  refine ⟨O,S,γ₀,T,e,hlevel,hbeta,rho,seventeen_survives O,?_,?_⟩
  · exact ⟨matchedFrob.val,by rw [base_norm marked];exact matched_spec.1⟩
  intro f hf
  let k := modMap O
  let r := (reduce O).comp e
  let ξ := aligned r T.γ
  have cubic := (aligned_weight r T.γ marker).1
  let D := k (tameDigit marked)
  let N := k (offset hf)
  let L := value ξ-N
  let L' := value (ξ^2)-N
  have dunit : IsUnit D := (tame_digit_unit marked).map k
  have units := offset_units k ξ cubic (offset hf)
  obtain ⟨i,hi⟩ := isUnit_iff_exists_inv.1 units.1
  obtain ⟨j,hj⟩ := isUnit_iff_exists_inv.1 units.2
  obtain ⟨s,hs⟩ : ∃ s : O.val, reduce O s= -D*i := Ideal.Quotient.mk_surjective _
  obtain ⟨t,ht⟩ : ∃ t : O.val, reduce O t= -D*j := Ideal.Quotient.mk_surjective _
  have a : reduce O s*L= -D := by
    calc _ = -D*(L*i) := by rw [hs];ring
         _ = -D := by rw [show L*i=1 from hi,mul_one]
  have b : reduce O t*L'= -D := by
    calc _ = -D*(L'*j) := by rw [ht];ring
         _ = -D := by rw [show L'*j=1 from hj,mul_one]
  have product : ((reduce O t-reduce O s)*L)*L'=D*(value (ξ^2)-value ξ) := by
    calc _ = (reduce O t*L')*L-(reduce O s*L)*L' := by ring
         _ = _ := by rw [a,b];dsimp only [L,L'];ring
  have prodUnit : IsUnit (((reduce O t-reduce O s)*L)*L') :=
    product ▸ dunit.mul (eigen_gap_unit k ξ cubic)
  have gunit := (IsUnit.mul_iff.1 (IsUnit.mul_iff.1 prodUnit).1).1
  have obtainAxis (u : O.val) (x y : Level O) (total : x+y=1)
      (left : (D+reduce O u*L)*x=0) (right : (D+reduce O u*L')*y=0) :
      ∃ z : Gal(Ω/E) → Level O, (fun g (_ : Unit) ↦ z g) ∈ ModuleAt T ∧
      IsUnit (z (lies marked).tameGenerator) ∧ passes z (reduce O u) f := by
    let p := modes ξ (x,y)
    obtain ⟨z,⟨rep,mem⟩,_⟩ := family (p.1+p.2) (ξ*p.1+ξ^2*p.2)
    obtain ⟨pars,μ,h0,h1,m,norm⟩ := rep
    have same : (pars .first true,pars .first false)=(p.1,p.2) :=
      (coordinates_bijective k ξ cubic).1 (Prod.ext h0 h1)
    obtain ⟨pos,neg⟩ := Prod.mk.inj same
    have read := base_tame_reading k ξ pars μ m z norm.2.2 marked
    change z (lies marked).tameGenerator=(1*pars .first true)*D at read
    have unit : IsUnit (beta ξ) := isUnit_iff_exists_inv.2 ⟨_,Action.other_input_inverse k ξ cubic⟩
    refine ⟨z,mem,?_,?_⟩
    · rw [read,one_mul,pos]
      simpa [p,modes,total] using unit.mul dunit
    · unfold passes
      rw [pair_iff k ξ cubic pars μ m z norm.2.2 hf,pos,neg]
      apply (diagonal_iff k ξ cubic (D-reduce O u*N) (reduce O u) x y).2
      constructor
      · dsimp only [L] at left
        linear_combination left
      · dsimp only [L'] at right
        linear_combination right
  obtain ⟨z,hz,uz,pz⟩ := obtainAxis s 1 0 (add_zero _) (by rw [a];ring) (mul_zero _)
  obtain ⟨w,hw,uw,pw⟩ := obtainAxis t 0 1 (zero_add _) (mul_zero _) (by rw [b];ring)
  exact ⟨s,t,z,w,gunit,hz,hw,uz,uw,only_slope pz uz,only_slope pw uw⟩

end New.Selmer.ClassTransfer.Sextic.Ray.Selection.Change
