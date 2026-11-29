import PairSpectrum

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Selection

open Function NumberField Multiplicative New.Selmer.CriticalDepth New.Selmer.CriticalDepth.Seven
open Principal New.Selmer.ClassTransfer.Sextic.Ray.Action
open scoped Classical NumberField New.Selmer.DatumAudit.Cubic

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : Algebra E Ω := (Ω.fieldEmb E).toAlgebra

variable {A : Type*} [CommRing A]

theorem row_determinant (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0) (u s : A) :
    (u+s*alpha ξ)*(u+s*alpha (ξ^2))-(s*beta ξ)*(s*beta (ξ^2))=u^2+135*u*s+105*s^2 := by
  obtain ⟨trace,det,_,_⟩ := trace_det k ξ cubic
  linear_combination u*s*trace+s^2*det

/-- Every slope in the prime subring forces both input coordinates to zero.
The tame digit is the release's chosen one and f is any arithmetic lift. -/
theorem integral_pair_iff (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0)
    (t : Site → Bool → A) (μ : character.ker →* Multiplicative A) (m : Matches k ξ t μ)
    (z : Gal(Ω/E) → A) (restricts : ∀ h : character.ker, z h.val=(μ h).toAdd)
    {f : Gal(Ω/E)} (hf : IsFrob P₀ v₀.q f) (s : ZMod 289) :
    (∀ b, z (idOrConjInv b (lies marked).tameGenerator)=k s*z (idOrConjInv b f)) ↔
      t .first true=0 ∧ t .first false=0 := by
  rw [pair_iff k ξ cubic t μ m z restricts hf]
  let u := k (tameDigit marked)-k s*k (offset hf)
  let det := (u+k s*alpha ξ)*(u+k s*alpha (ξ^2))-(k s*beta ξ)*(k s*beta (ξ^2))
  have unit : IsUnit det := by
    unfold det
    rw [row_determinant k ξ cubic]
    simpa only [u,map_add,map_sub,map_pow,map_mul,map_ofNat] using
      (prime_determinant (tameDigit marked) (offset hf) s (tame_digit_unit marked)).map k
  dsimp only
  constructor
  · rintro ⟨a,b⟩
    change (u+k s*alpha ξ)*t .first true+k s*beta ξ*t .first false=0 at a
    change k s*beta (ξ^2)*t .first true+(u+k s*alpha (ξ^2))*t .first false=0 at b
    have xpos : det*t .first true=0 := by
      unfold det;linear_combination (u+k s*alpha (ξ^2))*a-(k s*beta ξ)*b
    have ypos : det*t .first false=0 := by
      unfold det;linear_combination (u+k s*alpha ξ)*b-(k s*beta (ξ^2))*a
    exact ⟨unit.mul_right_injective (xpos.trans (mul_zero det).symm),
      unit.mul_right_injective (ypos.trans (mul_zero det).symm)⟩
  · rintro ⟨x,y⟩
    simp [x,y]

private theorem origin (k : ZMod 289 →+* A) (r : SourceRing →+* A) (γ : Gal(Ω/E)) :
    Realizes k r γ 0 0 (0 : Gal(Ω/E) → A) := by
  refine ⟨fun _ _ ↦ 0,1,by simp [Z],by simp [W],?_,?_⟩
  · intro u h _
    apply Multiplicative.toAdd.injective
    simp [product_local,pairReading,site_value]
  · exact ⟨by simp, rfl,fun h ↦ rfl⟩

theorem integral_ties_kill_family (k : ZMod 289 →+* A) (r : SourceRing →+* A) (γ : Gal(Ω/E))
    (mark : character γ=xi) {f : Gal(Ω/E)} (hf : IsFrob P₀ v₀.q f) (s : ZMod 289)
    {a b : A} {z : Gal(Ω/E) → A} (rep : Realizes k r γ a b z)
    (ties : ∀ side, z (idOrConjInv side (lies marked).tameGenerator)=k s*z (idOrConjInv side f)) : z=0 := by
  obtain ⟨t,μ,ha,hb,m,hz⟩ := rep
  obtain ⟨x,y⟩ := (integral_pair_iff k _ (aligned_weight r γ mark).1 t μ m z hz.2.2 hf s).1 ties
  have a0 : Z t .first=0 := by simp [Z,x,y]
  have b0 : W (aligned r γ) t .first=0 := by simp [W,x,y]
  obtain ⟨c,_,uniq⟩ := realizes_unique k r γ mark 0 0
  exact (uniq z ⟨t,μ,a0,b0,m,hz⟩).trans (uniq 0 (origin k r γ)).symm

/-- The conclusion uses the generator and the Frobenius stored by
IsAuxPrimeDataAt itself at the named closure place. -/
theorem packaged_integral_ties (k : ZMod 289 →+* A) (r : SourceRing →+* A) (γ : Gal(Ω/E))
    (mark : character γ=xi) {S : Set (FinPlace E)} (d : AuxPrimeData E 289)
    (aux : IsAuxPrimeDataAt S v₀ d) (here : d.place=P₀) (s : ZMod 289)
    {a b : A} {z : Gal(Ω/E) → A} (rep : Realizes k r γ a b z)
    (ties : ∀ side, z (idOrConjInv side d.tameGenerator)=k s*z (idOrConjInv side d.frob)) : z=0 := by
  rcases d with ⟨P,τ,f,χ⟩
  change P=P₀ at here
  subst P
  have same : (lies marked).tameGenerator.val=τ := aux.tame_gen.2.2
  apply integral_ties_kill_family k r γ mark aux.isFrob s rep
  intro side
  rw [same]
  exact ties side

/-- In the full coefficient ring a finite slope can retain a class whose
tame reading is a unit. The slope lifts to the actual coefficient ring O.
The statement concerns this local pair, before imposing ties at other primes. -/
theorem named_surviving_pair :
    ∃ (O : CoeffRing 17) (S : Finset (FinPlace E)) (γ₀ : Gal(Ω/E))
      (T : SelmerDatum 17 S γ₀ O.val Unit) (e : SourceRing →+* O.val),
      IsTorsionLevel (fun _ : Unit ↦ T) 2 ∧ T.β=0 ∧ T.ρ=DatumAudit.lineRep (e.toMonoidHom.comp character) ∧
      (17:Level O)≠0 ∧ (∃ f : Gal(Ω/E), IsFrob P₀ v₀.q f) ∧
      ∀ f : Gal(Ω/E), IsFrob P₀ v₀.q f → ∃ (s : O.val) (z : Gal(Ω/E) → Level O),
        (fun g (_ : Unit) ↦ z g) ∈ ModuleAt T ∧ IsUnit (z (lies marked).tameGenerator) ∧
        (∀ j : ZMod 289, reduce O s≠modMap O j) ∧ ∀ b, z (idOrConjInv b (lies marked).tameGenerator)=reduce O s*z (idOrConjInv b f) := by
  obtain ⟨O,S,γ₀,T,e,level,beta0,ρ,marker,family⟩ := named_family
  refine ⟨O,S,γ₀,T,e,level,beta0,ρ,seventeen_survives O,?_,?_⟩
  · refine ⟨matchedFrob.val,?_⟩
    rw [base_norm marked];exact matched_spec.1
  intro f hf
  let k := modMap O
  let r := (reduce O).comp e
  let ξ := aligned r T.γ
  have cubic := (aligned_weight r T.γ marker).1
  let D := k (tameDigit marked)
  let N := k (offset hf)
  obtain ⟨inv,hInv⟩ := isUnit_iff_exists_inv.1 (offset_units k ξ cubic (offset hf)).1
  let s := -D*inv
  obtain ⟨o,ho⟩ : ∃ o : O.val, reduce O o=s := Ideal.Quotient.mk_surjective s
  have mode : (D-s*N)+s*value ξ=0 := by
    calc _ = D-D*(inv*(value ξ-N)) := by dsimp [s];ring
         _ = 0 := by rw [mul_comm inv,hInv];ring
  let p := modes ξ (1,0)
  obtain ⟨z,⟨rep,mem⟩,_⟩ := family (p.1+p.2) (ξ*p.1+ξ^2*p.2)
  obtain ⟨t,μ,h0,h1,m,norm⟩ := rep
  have same : (t .first true,t .first false)=(p.1,p.2) :=
    (coordinates_bijective k ξ cubic).1 (Prod.ext h0 h1)
  have pos := congrArg Prod.fst same
  have neg := congrArg Prod.snd same
  change t .first true=p.1 at pos
  change t .first false=p.2 at neg
  have unitRead : IsUnit (z (lies marked).tameGenerator) := by
    have read := base_tame_reading k ξ t μ m z norm.2.2 marked
    change z (lies marked).tameGenerator=(1*t .first true)*D at read
    rw [read,one_mul,pos]
    have betaUnit : IsUnit (beta ξ) := isUnit_iff_exists_inv.2 ⟨_,Action.other_input_inverse k ξ cubic⟩
    simpa [p,modes] using betaUnit.mul ((tame_digit_unit marked).map k)
  have ties : ∀ b, z (idOrConjInv b (lies marked).tameGenerator)=reduce O o*z (idOrConjInv b f) := by
    rw [ho,pair_iff k ξ cubic t μ m z norm.2.2 hf,pos,neg]
    exact (diagonal_iff k ξ cubic (D-s*N) s 1 0).2 ⟨by simpa only [mul_one] using mode,mul_zero _⟩
  refine ⟨o,z,mem,unitRead,?_,ties⟩
  intro j eq
  have same := integral_ties_kill_family k r T.γ marker hf j
    (show Realizes k r T.γ (p.1+p.2) (ξ*p.1+ξ^2*p.2) z from ⟨t,μ,h0,h1,m,norm⟩) (eq ▸ ties)
  let : Nontrivial (Level O) := ⟨⟨17,0,seventeen_survives O⟩⟩
  exact unitRead.ne_zero (congrFun same _)

end New.Selmer.ClassTransfer.Sextic.Ray.Selection
