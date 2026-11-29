import ReflectedCharacter
import TiedStability

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Selection

open Function NumberField Multiplicative Matrix.Module New.Selmer.CriticalDepth New.Selmer.CriticalDepth.Seven
open Principal New.Selmer.ClassTransfer.Sextic.Ray.Action
open scoped Classical NumberField New.Selmer.DatumAudit.Cubic

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : Algebra E Ω := (Ω.fieldEmb E).toAlgebra

private theorem origin {A : Type*} [CommRing A] (k : ZMod 289 →+* A) (r : SourceRing →+* A) (γ : Gal(Ω/E)) :
    Realizes k r γ 0 0 (0 : Gal(Ω/E) → A) := by
  refine ⟨fun _ _ ↦ 0,1,by simp [Z],by simp [W],?_,?_⟩
  · intro u h _
    apply Multiplicative.toAdd.injective
    simp [product_local,pairReading,site_value]
  · exact ⟨by simp, rfl,fun h ↦ rfl⟩

/-- The two local parameters at either supported site detect the zero member of the
normalized ray family. The return from the second site uses a determinant of 32. -/
theorem zero_of_site {A : Type*} [CommRing A] (k : ZMod 289 →+* A)
    (r : SourceRing →+* A) (γ : Gal(Ω/E)) (mark : character γ=xi)
    (t : Site → Bool → A) (μ : character.ker →* Multiplicative A)
    (m : Matches k (aligned r γ) t μ) (z : Gal(Ω/E) → A) (law : Normalized r γ μ z)
    (s : Site) (van : ∀ b, t s b=0) : z=0 := by
  let ξ := aligned r γ
  have cubic := (aligned_weight r γ mark).1
  have z0 : Z t s=0 := by simp [Z,van]
  have w0 : W ξ t s=0 := by simp [W,van]
  have first : Z t .first=0 ∧ W ξ t .first=0 := by
    cases s with
    | first => exact ⟨z0,w0⟩
    | second =>
      let : TopologicalSpace (Multiplicative A) := ⊥
      let : DiscreteTopology (Multiplicative A) := ⟨rfl⟩
      obtain ⟨q,h⟩ := fit_forces_graph k ξ cubic t μ (fits_of_matches k ξ t μ m)
      have finiteDet : IsUnit (257*254-51*95 : ZMod 289) :=
        isUnit_iff_exists_inv.2 ⟨-9, by decide⟩
      have unit : IsUnit (257*254-51*95 : A) := by
        simpa only [map_sub,map_mul,map_ofNat] using finiteDet.map k
      constructor
      · apply unit.mul_right_injective
        linear_combination 254*(z0-q)-51*(w0-h)
      · apply unit.mul_right_injective
        linear_combination -95*(z0-q)+257*(w0-h)
  obtain ⟨_,_,unique⟩ := realizes_unique k r γ mark 0 0
  exact (unique z ⟨t,μ,first.1,first.2,m,law⟩).trans (unique 0 (origin k r γ)).symm

private theorem invertible_weight {A : Type*} [CommRing A] (ξ : A) (cubic : ξ^2+ξ+1=0)
    (b : Bool) (j : Fin 3) : IsUnit (weight ξ b j) := by
  have cube : ξ^3=1 := by linear_combination (ξ-1)*cubic
  have unit : IsUnit ξ := isUnit_iff_exists_inv.2 ⟨ξ^2,by linear_combination cube⟩
  cases b <;> fin_cases j <;> simp [weight,unit,unit.pow]

private theorem position_over (s : Site) {v : FinPlace E} {P : ClosurePlace}
    (above : v ∈ placesDividing E s.q) (atP : IsPlaceOver P v) :
    ∃ b j, sitePlace (s,b,j)=v := by
  have low := atP.valuation_natCast_lt_one_iff.2 above
  obtain ⟨w,hw⟩ := exists_isPlaceOver_of_val_ne_one F (A:=P) (x:=(s.q:Ω))
    (Nat.cast_ne_zero.2 (Fact.out : s.q.Prime).ne_zero) low.ne
  obtain ⟨b,j,same⟩ := position_of_divides s (hw.valuation_natCast_lt_one_iff.1 low)
  refine ⟨b,j,?_⟩
  change (namedPlace (s,b,j)).below E=v
  rw [same]
  exact hw.isPlaceOver_below.unique atP

variable {O : CoeffRing 17} {S : Finset (FinPlace E)} {γ₀ : Gal(Ω/E)}

/-- If either supported rational prime plays the distinguished role, the tied
module meets the normalized two-parameter ray family only at zero. The statement
allows any base place and any closure place in the auxiliary data. -/
theorem first_tie_kills (T : SelmerDatum 17 S γ₀ O.val Unit) (r : SourceRing →+* Level O)
    (mark : character T.γ=xi)
    (s : Site) {v : FinPlace E} (above : v ∈ placesDividing E s.q)
    {ι : Type} {V : ι → Gal(Ω/E) → Prop} {W' : Set Gal(Ω/E)} {N : ℕ} {J : Finset (FinPlace E)}
    {data : FinPlace E → AuxPrimeData E (17^N) × (ι → O.val)} (hJ : IsTiedPrimes 17 S V W' N v J data)
    (R : Finset (FinPlace E)) (i : ι) {a b : Level O} {z : Gal(Ω/E) → Level O}
    (rep : Realizes (modMap O) r T.γ a b z)
    (tied : (fun g (_ : Unit) ↦ z g) ∈ T.tiedSelmer R J data i ((17:O.val)^2)) : z=0 := by
  let c (g : Gal(Ω/E)) (_ : Unit) := z g
  let k := modMap O
  let ξ := aligned r T.γ
  have cubic := (aligned_weight r T.γ mark).1
  obtain ⟨t,μ,_,_,m,norm⟩ := rep
  have aux := hJ.isAuxPrimeDataAt v hJ.first_mem
  let A := (data v).1.place
  have atA : IsPlaceOver A v := aux.isPlaceOver
  have quiet (b : Bool) : c (idOrConjInv b atA.tameGenerator)=0 := by
    rw [aux.tame_gen.2.2]
    exact T.apply_first_tameGenerator_eq_zero_of_mem_tiedSelmer hJ tied b
  have ann (u : Level O) : 17^2 • u=0 := by
    change (289:ℕ) • u=0
    rw [nsmul_eq_mul];change (289:Level O)*u=0;rw [level_kills,zero_mul]
  have good := hJ.auxiliary v hJ.first_mem
  have unram {w : FinPlace E} (which : w=v ∨ w=star v)
      (g : Gal(Ω/E)) (hg : g ∈ inertiaAbove {w}) : T.ρ g=1 := by
    obtain ⟨w',eq : w'=w,P,hP,hg⟩ := hg
    subst w'
    have outside : w∉T.places := by
      rcases which with rfl|rfl
      · exact fun h ↦ good.1 (T.subset h)
      · exact fun h ↦ good.2.2.2 (T.subset h)
    exact T.unramified g ⟨w,outside,P,hP,hg⟩
  have van {w : FinPlace E} (which : w=v ∨ w=star v)
      {g : Gal(Ω/E)} (hg : g ∈ inertiaAbove {w}) : z g=0 := by
    obtain ⟨b,_,_,detect⟩ := exists_conj_side_detects (ρ:=T.ρ) ann atA aux.notMem (unram which) which
    exact congrFun ((detect c tied (quiet b)).1 g hg) ()
  obtain ⟨side,j,same⟩ := position_over s above atA
  let p : Position := (s,side,j)
  let h := tame p
  have here : IsPlaceOver (closureAt p) v := same ▸ lies p
  have inert : h.val.val ∈ inertiaGroup Gal(Ω/E) (closureAt p) := (lies p).tameGenerator.property
  have direct := van (Or.inl rfl) (g:=h.val.val) ⟨v,rfl,_,here,inert⟩
  have other := van (Or.inr rfl) (g:=conjGal h.val.val)
    ⟨star v,rfl,_,here.conjPlace_star,inert.conjPlace_conjGal⟩
  have read := digit_reads k ξ t μ m p h
  have conjRead := digit_reads k (ξ^2) (reflectedParameters ξ t) (μ.comp mirrorKernel)
    (reflected_matches k ξ cubic t μ m) p h
  have x0 : (unitWeight ξ t p)*k (tameDigit p)=0 := read.symm.trans ((norm.2.2 h.val).symm.trans direct)
  have y0 : (unitWeight (ξ^2) (reflectedParameters ξ t) p)*k (tameDigit p)=0 :=
    conjRead.symm.trans ((norm.2.2 (mirrorKernel h.val)).symm.trans other)
  have digitUnit := (tame_digit_unit p).map k
  have x := digitUnit.mul_left_injective (x0.trans (zero_mul _).symm)
  have y := digitUnit.mul_left_injective (y0.trans (zero_mul _).symm)
  have xx : t s side=0 := (invertible_weight ξ cubic side j).mul_right_injective (x.trans (mul_zero _).symm)
  have yy := (invertible_weight (ξ^2) (square_root ξ cubic) side j).mul_right_injective (y.trans (mul_zero _).symm)
  have zz : t s (!side)=0 := (reflection_weight_unit ξ cubic).mul_right_injective (yy.trans (mul_zero _).symm)
  apply zero_of_site k r T.γ mark t μ m z norm s
  cases side <;> intro b <;> cases b <;> first | exact xx | exact zz

/-- Outside both supported rational primes the distinguished tie may be erased
from the set of imposed ties for every class in the named untied module.
The permitted ramification set R and every other tie stay fixed. -/
theorem erase_first_tie_off_support (T : SelmerDatum 17 S γ₀ O.val Unit)
    {v : FinPlace E} (away : ∀ s : Site, v ∉ placesDividing E s.q)
    {ι : Type} {V : ι → Gal(Ω/E) → Prop} {W' : Set Gal(Ω/E)} {N : ℕ} {J : Finset (FinPlace E)}
    {data : FinPlace E → AuxPrimeData E (17^N) × (ι → O.val)} (hJ : IsTiedPrimes 17 S V W' N v J data)
    (R : Finset (FinPlace E)) (i : ι) {c : Gal(Ω/E) → Unit → Level O} (mem : c ∈ ModuleAt T) :
    c ∈ T.tiedSelmer R J data i ((17:O.val)^2) ↔
      c ∈ T.tiedSelmer R (J.erase v) data i ((17:O.val)^2) := by
  have good := hJ.auxiliary v hJ.first_mem
  have outside {w : FinPlace E} (hw : w∉S) (h : ∀ s : Site, w∉placesDividing E s.q) : w∉support T := by
    rintro ((hp|one)|two)
    · exact hw (T.subset hp)
    · exact h .first one
    · exact h .second two
  have aux := hJ.isAuxPrimeDataAt v hJ.first_mem
  have quiet (b : Bool) : c (idOrConjInv b (data v).1.tameGenerator)=0 :=
    (mem_selmerModule_iff.1 mem).2.1 _ (idOrConjInv_mem_inertiaAbove aux.isPlaceOver aux.tame_gen.1
      ⟨outside good.1 away,outside good.2.2.2 (fun s h ↦ away s (star_mem_placesDividing.1 h))⟩ b)
  have split (Q : Finset (FinPlace E)) : c ∈ T.tiedSelmer R Q data i ((17:O.val)^2) ↔
      c ∈ selmerModule T.ρ (unionWithConj T.places R) T.classRelations (Level O) ∧
      c ∈ obeying (tieRelations Q data i) (Level O) := by
    simp only [SelmerDatum.tiedSelmer,mem_selmerModule_iff,mem_obeying,Set.forall_mem_union]
    tauto
  rw [split,split]
  apply and_congr_right
  intro _
  rw [SelmerDatum.mem_obeying_tieRelations_iff,SelmerDatum.mem_obeying_tieRelations_iff]
  constructor
  · exact fun h w hw ↦ h w (Finset.mem_of_mem_erase hw)
  · intro h w hw side
    by_cases eq : w=v
    · subst w
      rw [hJ.first_slope,Pi.zero_apply,zero_smul]
      exact quiet side
    · exact h w (Finset.mem_erase.2 ⟨eq,hw⟩) side

end New.Selmer.ClassTransfer.Sextic.Ray.Selection
