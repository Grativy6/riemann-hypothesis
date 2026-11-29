import TiedStability

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Selection

open Filter Function NumberField Multiplicative Matrix.Module Finset MvPolynomial
open scoped Classical NumberField Topology

/-- The selector fixes the image of a Frobenius lift in any tame monoid
quotient covered by its modulus. No triviality of the entire coefficient
module is needed when the exponent of the actual action is available. -/
theorem equal_images {K G : Type} [Field K] [EmbeddedNumberField K] [Monoid G]
    {w : FinPlace K} {P : ClosurePlace} (atP : IsPlaceOver P w) (q : ℕ) (unit : P.valuation (q:Ω)=1)
    (χ : Gal(Ω/K) →* Multiplicative (ZMod q)) (lc : IsLocallyConstant χ)
    (tag : χ atP.tameGenerator=ofAdd 1)
    (action : Gal(Ω/K) →* G)
    (near : ∀ᶠ g : Gal(Ω/K) in nhds 1, g ∈ inertiaGroup Gal(Ω/K) P → action g=1)
    (expo : ∀ g ∈ inertiaGroup Gal(Ω/K) P, action g^q=1)
    {t : ℕ} {f h : Gal(Ω/K)} (hf : IsFrob P t f) (hh : IsFrob P t h) (same : χ f=χ h) :
    action f=action h := by
  have mem : f⁻¹*h ∈ inertiaGroup Gal(Ω/K) P := (hf.mul_iff (q':=1) (τ:=f⁻¹*h)).1 (by simpa using hh)
  have zero : χ (f⁻¹*h)=1 := by rw [map_mul,map_inv,same,inv_mul_cancel]
  have openχ : ∀ᶠ g : Gal(Ω/K) in nhds 1, g ∈ inertiaGroup Gal(Ω/K) P → χ g=1 :=
    (lc.eventually_eq 1).mono fun g e _ ↦ e.trans (map_one χ)
  have image := power_from_selector atP q unit χ openχ atP.isTameGenerator_tameGenerator tag action near expo
    (⟨_,mem⟩ : inertiaGroup Gal(Ω/K) P)
  change action (f⁻¹*h)=action atP.tameGenerator^(χ (f⁻¹*h)).toAdd.val at image
  rw [zero,toAdd_one,ZMod.val_zero,pow_zero] at image
  calc _ = action (f*(f⁻¹*h)) := by rw [map_mul,image,mul_one]
       _ = _ := by rw [mul_inv_cancel_left]

theorem precision_from_geom {R : Type*} [CommRing R] (ℓ M N : ℕ) (y : R)
    (geom : ∀ a : R, y ∣ a-1 → (ℓ:R)^M ∣ ∑ j ∈ range (ℓ^N), a^j) :
    (ℓ:R)^M ∣ (ℓ:R)^N := by simpa using geom 1 (by simp)

section
variable {ℓ : ℕ} [ThePrime ℓ] {E ι n O : Type} [Field E] [EmbeddedNumberField E] [IsCMField E]
  [CommRing O] [Fintype n] [DecidableEq n] {J S₀ : Finset (FinPlace E)} {P₀ : FinPlace E}
  {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)} {N M : ℕ}
  {d : FinPlace E → AuxPrimeData E (ℓ^N) × (ι → O)} {ρ : Gal(Ω/E) →* Matrix n n O}

/-- At the maintained point twist, a replacement Frobenius with the same
local selector value gives the same reading on both conjugate sides.
The geometric-sum bound supplies the exponent of the twisted affine action. -/
theorem stable_at_point (hp : IsTiedPrimes ℓ S₀ V W N P₀ J d)
    (unram : ∀ g ∈ inertiaAbove S₀ᶜ, reduceModPow ℓ M ρ g=1)
    {O' : Type} [CommRing O'] (e : O →+* O') {y : O'}
    (geom : ∀ a : O', y ∣ a-1 → (ℓ:O')^M ∣ ∑ j ∈ range (ℓ^N), a^j)
    {x : J → O'} (near_x : ∀ w : J,y ∣ x w)
    {S : Set (FinPlace E)} {L : Set (Gal(Ω/E) →₀ Matrix n n O)} {z : Gal(Ω/E) → n → QuotSpan ((ℓ:O')^M)}
    (hz : z ∈ selmerAtPoint ℓ M (fun w : J ↦ (d w).1.character) ρ S L e x)
    (v : J) {f : Gal(Ω/E)} (hf : IsFrob (d v).1.place v.val.q f)
    (same : (d v).1.character (d v).1.frob=(d v).1.character f) (b : Bool) :
    z (idOrConjInv b (d v).1.frob)=z (idOrConjInv b f) := by
  let B := QuotSpan ((ℓ:O')^M)
  let chars (w : J) := (d w).1.character
  have sum {a : O'} (ha : y ∣ a-1) : ∑ j ∈ range (ℓ^N), algebraMap O' B a^j=0 := by
    simpa [B] using (Ideal.Quotient.eq_zero_iff_dvd _ _).2 (geom a ha)
  have roots (w : J) : algebraMap O' B (1+x w)^(ℓ^N)=1 :=
    TauCeti.pow_eq_one_of_geom_sum_eq_zero (sum (by simp [near_x]))
  obtain ⟨R,linear,scalar⟩ : ∃ R : Gal(Ω/E) →* Matrix n n B,
      (∀ g (u : n → B), R g • u=pointTwist chars x e ρ g • u) ∧
      ∀ g : Gal(Ω/E), reduceModPow ℓ M ρ g=1 →
        R g=algebraMap O' B (eval x (universalChar chars g)) • 1 :=
    exists_monoidHom_smul_eq_pointTwist_smul chars e roots
  obtain ⟨coc,_,_,lc⟩ := mem_selmerModule_iff.1 hz
  have hc (g h : Gal(Ω/E)) : z (g*h)=z g+R g • z h := by rw [linear,coc]
  let act := affineAction hc
  have one : z 1=0 := by simpa using hc 1 1
  have nearR : ∀ᶠ g in nhds 1, g ∈ inertiaAbove S₀ᶜ → R g=1 := by
    have live (w : J) := (hp.isAuxPrimeDataAt w w.property).isLocallyConstant
    have simultaneous : ∀ᶠ g : Gal(Ω/E) in nhds 1, ∀ w : J, chars w g=1 := by
      rw [Filter.eventually_all]
      exact fun w ↦ (live w).eventually_eq 1 |>.mono fun g eq ↦ eq.trans (map_one _)
    filter_upwards [simultaneous] with g eq hg
    simp [scalar g (unram g hg),eval_universalChar,eq]
  have nearAct : ∀ᶠ g : Gal(Ω/E) in nhds 1, g ∈ inertiaAbove S₀ᶜ → act g=1 := by
    filter_upwards [lc.eventually_eq 1,nearR] with g eq hR hg
    exact Equiv.ext fun u ↦ by simp [act,affineAction_apply,eq,one,hR hg]
  have exponent (g : Gal(Ω/E)) (hg : g ∈ inertiaAbove S₀ᶜ) : act g^(ℓ^N)=1 :=
    affineAction_pow_eq_one hc (scalar g (unram g hg)) (sum (dvd_eval_universalChar_sub_one chars near_x g))
  let aux := hp.isAuxPrimeDataAt v v.property
  obtain ⟨outside,_,_,barOutside⟩ := hp.auxiliary v v.property
  have localMem (g : Gal(Ω/E)) (hg : g ∈ inertiaGroup Gal(Ω/E) (d v).1.place) : g ∈ inertiaAbove S₀ᶜ :=
    ⟨v.val,outside,_,aux.isPlaceOver,hg⟩
  have bar (g : Gal(Ω/E)) (hg : g ∈ inertiaGroup Gal(Ω/E) (d v).1.place) : conjGal g ∈ inertiaAbove S₀ᶜ :=
    ⟨star v.val,barOutside,_,aux.isPlaceOver.conjPlace_star,conjGal_mem_inertiaGroup_iff.2 hg⟩
  have prime : (d v).1.place.valuation ((ℓ^N:ℕ):Ω)=1 := by
    rw [Nat.cast_pow,map_pow,aux.isPlaceOver.valuation_natCast_eq_one_iff.2 aux.notMem,one_pow]
  have tag : (d v).1.character aux.isPlaceOver.tameGenerator=ofAdd 1 := aux.tame_gen.2.2 ▸ aux.tame_gen.2.1
  have eq : act (idOrConjInv b (d v).1.frob)=act (idOrConjInv b f) := by
    cases b
    · have nearBar : ∀ᶠ g : Gal(Ω/E) in nhds 1, g ∈ inertiaGroup Gal(Ω/E) (d v).1.place →
          (act.comp conjGal) g=1 := by
        have ct : Tendsto (conjGal (E:=E)) (nhds 1) (nhds (conjGal (1 : Gal(Ω/E)))) :=
          (continuous_conjGal (E:=E)).continuousAt.tendsto
        rw [map_one] at ct
        have lifted : ∀ᶠ g : Gal(Ω/E) in nhds 1, conjGal g ∈ inertiaAbove S₀ᶜ → act (conjGal g)=1 :=
          ct nearAct
        exact lifted.mono fun g h hg ↦ h (bar g hg)
      have eqBar := equal_images aux.isPlaceOver _ prime _ aux.isLocallyConstant tag (act.comp conjGal)
        nearBar (fun g hg ↦ exponent _ (bar g hg)) aux.isFrob hf same
      change act (conjGal (d v).1.frob)=act (conjGal f) at eqBar
      change act (conjGal (d v).1.frob)⁻¹=act (conjGal f)⁻¹
      rw [map_inv,map_inv,eqBar]
    · exact equal_images aux.isPlaceOver _ prime _ aux.isLocallyConstant tag act
        (nearAct.mono fun g h hg ↦ h (localMem g hg)) (fun g hg ↦ exponent _ (localMem g hg)) aux.isFrob hf same
  simpa [act,affineAction_apply] using DFunLike.congr_fun eq 0

end
end New.Selmer.ClassTransfer.Sextic.Ray.Selection
