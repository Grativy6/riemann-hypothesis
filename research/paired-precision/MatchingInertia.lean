import KernelLocal

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete

open Function Filter NumberField Multiplicative Matrix.Module New.Selmer.CriticalDepth New.Selmer.CriticalDepth.Seven
open Principal New.Selmer.ClassTransfer.Sextic.Ray.Action Both
open scoped Classical NumberField Topology New.Selmer.DatumAudit.Cubic

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : Algebra E Ω := (Ω.fieldEmb E).toAlgebra

theorem tame_sides {A : Type*} [CommRing A] (k : ZMod 289 →+* A) (ξ : A)
    (cubic : ξ^2+ξ+1=0) (t : Site → Bool → A) (μ : character.ker →* Multiplicative A)
    (m : Matches k ξ t μ) (z : Gal(Ω/E) → A) (law : ∀ h : character.ker, z h.val=(μ h).toAdd)
    (s : Site) :
    let τ : Gal(Ω/E) := (lies (slot s)).tameGenerator
    let d := k (tameDigit (slot s))
    z (idOrConjInv true τ)=t s true*d ∧
    z (idOrConjInv false τ)= -(reflectionWeight ξ*(t s false*d)) := by
  let ν := μ.comp mirrorKernel
  have negative (h : character.ker) : z (conjGal h.val)⁻¹= -(ν h).toAdd := by
    change z ((mirrorKernel h)⁻¹:character.ker).val=_
    rw [law,map_inv,toAdd_inv]
    rfl
  have direct := base_tame_reading k ξ t μ m z law (slot s)
  have reflected := digit_reads k (ξ^2) (reflectedParameters ξ t) ν (reflected_matches k ξ cubic t μ m)
    (slot s) (tame (slot s))
  constructor
  · change z (lies (slot s)).tameGenerator=(1*t s true)*k (tameDigit (slot s)) at direct
    exact direct.trans (by rw [one_mul])
  · change z (conjGal (tame (slot s)).val.val)⁻¹=_
    rw [negative]
    change (ν (tame (slot s)).val).toAdd=(1*(reflectionWeight ξ*t s false))*k (tameDigit (slot s)) at reflected
    rw [reflected];ring

variable {O : CoeffRing 17} {S : Finset (FinPlace E)} {γ₀ : Gal(Ω/E)}
  (T : SelmerDatum 17 S γ₀ O.val Unit) (e : SourceRing →+* O.val)
  (rho : T.ρ=DatumAudit.lineRep (e.toMonoidHom.comp character))
  (marker : character T.γ=xi) {v5 : FinPlace E} (five : v5 ∈ placesDividing E 5)
  (shape : S=insert v5 (placesDividing E 17).toFinite.toFinset)
  {z : Gal(Ω/E) → Level O} (mem : (fun g (_ : Unit) ↦ z g) ∈ ModuleAt T)

include five shape in
theorem outside_support_prime {v : FinPlace E} (s : Site) (above : v ∈ placesDividing E s.q) : v∉S := by
  rw [shape]
  intro h
  rcases Finset.mem_insert.1 h with rfl|at17
  · exact (show ¬s.q∣5 by cases s <;> decide) ((v.natCast_mem_iff_dvd (p:=s.q) above).1 five)
  · have h17 : v ∈ placesDividing E 17 := by simpa using at17
    exact (show ¬s.q∣17 by cases s <;> decide) ((v.natCast_mem_iff_dvd (p:=s.q) above).1 h17)

include rho marker five shape in
/-- At either marked place the direct and reflected tame readings can be prescribed independently. -/
theorem prescribed_pair (s : Site) (input : Bool → Level O) :
    let k := modMap O
    let r := (reduce O).comp e
    let ξ := aligned r T.γ
    ∃ (t : Site → Bool → Level O) (μ : character.ker →* Multiplicative (Level O))
      (w : Gal(Ω/E) → Level O), Matches k ξ t μ ∧ Normalized r T.γ μ w ∧
      (fun g (_ : Unit) ↦ w g) ∈ ModuleAt T ∧
      ∀ bit, input bit=w (idOrConjInv bit (lies (slot s)).tameGenerator) := by
  let k := modMap O
  let r := (reduce O).comp e
  let ξ := aligned r T.γ
  let p := slot s
  let τ : Gal(Ω/E) := (lies p).tameGenerator
  let d := k (tameDigit p)
  let mir := reflectionWeight ξ
  have cubic := (aligned_weight r T.γ marker).1
  obtain ⟨di,idh⟩ := isUnit_iff_exists_inv.1 ((tame_digit_unit p).map k)
  obtain ⟨ei,ieh⟩ := isUnit_iff_exists_inv.1 (reflection_weight_unit ξ cubic)
  let x := di*input true
  let y := -(ei*di*input false)
  obtain ⟨a,b,read⟩ := request_at k ξ cubic s x y
  obtain ⟨w,rep,_⟩ := realizes_unique k r T.γ marker a b
  have wm := mem_named_module T e rho marker (places_over_five T v5 five shape) rep
  obtain ⟨t,μ,hz,hw,m,wlaw⟩ := rep
  obtain ⟨pos,neg⟩ := read t μ m hz hw
  obtain ⟨wa,wb⟩ := tame_sides k ξ cubic t μ m w wlaw.2.2 s
  have matchτ : ∀ bit, input bit=w (idOrConjInv bit τ) := by
    intro bit
    cases bit
    · rw [wb,neg]
      change input false= -(mir*(-(ei*di*input false)*d))
      calc _ = ((mir*ei)*(d*di))*input false := by rw [show mir*ei=1 from ieh,show d*di=1 from idh];ring
           _ = _ := by ring
    · rw [wa,pos]
      change input true=(di*input true)*d
      calc _ = (d*di)*input true := by rw [show d*di=1 from idh,one_mul]
           _ = _ := by ring
  exact ⟨t,μ,w,m,wlaw,wm,matchτ⟩

include rho marker five shape mem in
/-- Match the two inertia readings of *any* class in the named untied module at one rational
prime, then transport that equality to every inertia group over the prime. -/
theorem match_one_site (s : Site) :
    let k := modMap O
    let r := (reduce O).comp e
    let ξ := aligned r T.γ
    ∃ (t : Site → Bool → Level O) (μ : character.ker →* Multiplicative (Level O))
      (w : Gal(Ω/E) → Level O), Matches k ξ t μ ∧ Normalized r T.γ μ w ∧
      ∀ (v : FinPlace E), v ∈ placesDividing E s.q → ∀ g ∈ inertiaAbove {v}, z g=w g := by
  let p := slot s
  let τ : Gal(Ω/E) := (lies p).tameGenerator
  obtain ⟨t,μ,w,m,wlaw,wm,matchτ⟩ := prescribed_pair T e rho marker five shape s
    (fun bit ↦ z (idOrConjInv bit τ))
  refine ⟨t,μ,w,m,wlaw,?_⟩
  intro v above h hI
  let c : Gal(Ω/E) → Unit → Level O := (fun g _ ↦ z g)-(fun g _ ↦ w g)
  have cm : c ∈ ModuleAt T := (ModuleAt T).sub_mem mem wm
  have away : v∉T.places := fun hv ↦ outside_support_prime five shape s above (T.subset hv)
  have hρ : ∀ g ∈ inertiaAbove {v}, T.ρ g=1 := by
    rintro g ⟨h,rfl,hlocal⟩
    exact T.unramified g ⟨h,away,hlocal⟩
  have which := quadratic_pair (base_above p) above
  have not17 : sitePlace p ∉ placesDividing E 17 := fun h ↦ (show ¬s.q∣17 by cases s <;> decide)
    (((sitePlace p).natCast_mem_iff_dvd (p:=s.q) (base_above p)).1 h)
  have ann (u : Level O) : 17^2 • u=0 := by
    change (289:ℕ) • u=0
    rw [nsmul_eq_mul];change (289:Level O)*u=0;rw [level_kills,zero_mul]
  obtain ⟨bit,_,_,detect⟩ := exists_conj_side_detects (ρ:=T.ρ) ann (lies p) not17 hρ which
  have van : c (idOrConjInv bit τ)=0 := funext fun _ ↦ sub_eq_zero.2 (matchτ bit)
  exact sub_eq_zero.1 (congrFun ((detect c cm van).1 h hI) ())

end New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete
