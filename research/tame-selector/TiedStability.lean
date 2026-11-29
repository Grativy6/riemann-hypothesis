import TameRatio
import New.Congruences.Selmer.Count

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Selection

open Function Filter NumberField Multiplicative Matrix.Module
open scoped Classical Topology NumberField

section Local
variable {K R n B : Type} [Field K] [EmbeddedNumberField K] [CommRing R] [Fintype n] [DecidableEq n]
  [AddCommGroup B] [Module R B] {ρ : Gal(Ω/K) →* Matrix n n R} {c : Gal(Ω/K) → n → B}

/-- Two arithmetic Frobenii with the same selector value agree under the
cocycle and its linear representation when inertia acts trivially and the
selector modulus annihilates the coefficients. -/
theorem same_frobenius_value (hc : ∀ g h, c (g*h)=c g+ρ g • c h) (lc : IsLocallyConstant c)
    {v : FinPlace K} {P : ClosurePlace} (atP : IsPlaceOver P v)
    (trivial : ∀ g ∈ inertiaGroup Gal(Ω/K) P, ρ g=1) (q : ℕ)
    (unit : P.valuation (q:Ω)=1) (ann : ∀ b : B, q • b=0)
    (χ : Gal(Ω/K) →* Multiplicative (ZMod q)) (locχ : IsLocallyConstant χ)
    (mark : χ atP.tameGenerator=ofAdd 1) {t : ℕ} {f h : Gal(Ω/K)}
    (hf : IsFrob P t f) (hh : IsFrob P t h) (same : χ f=χ h) : c f=c h ∧ ρ f=ρ h := by
  have diff : f⁻¹*h ∈ inertiaGroup Gal(Ω/K) P := (hf.mul_iff (q':=1) (τ:=f⁻¹*h)).1 (by simpa using hh)
  have eq : χ (f⁻¹*h)=1 := by rw [map_mul,map_inv,same,inv_mul_cancel]
  have near : ∀ᶠ g : Gal(Ω/K) in nhds 1, g ∈ inertiaGroup Gal(Ω/K) P → χ g=1 :=
    (locχ.eventually_eq 1).mono fun g hg _ ↦ hg.trans (map_one χ)
  have quiet := cocycle_from_selector hc lc atP trivial q unit ann χ near atP.isTameGenerator_tameGenerator mark
    (⟨f⁻¹*h,diff⟩ : inertiaGroup Gal(Ω/K) P)
  change c (f⁻¹*h)=(χ (f⁻¹*h)).toAdd.val • c atP.tameGenerator at quiet
  rw [eq,toAdd_one,ZMod.val_zero,zero_smul] at quiet
  have identity : f*(f⁻¹*h)=h := by group
  constructor
  · calc c f = c (f*(f⁻¹*h)) := by rw [hc,quiet,smul_zero,add_zero]
         _ = c h := congrArg c identity
  · calc ρ f = ρ (f*(f⁻¹*h)) := by rw [map_mul,trivial _ diff,mul_one]
         _ = ρ h := congrArg ρ identity

variable [IsCMField K]

/-- The same single selector fixes both cocycle readings in the conjugate
pair. The second comparison is made on the conjugated cocycle before inversion. -/
theorem same_pair_value (hc : ∀ g h, c (g*h)=c g+ρ g • c h) (lc : IsLocallyConstant c)
    {v : FinPlace K} {P : ClosurePlace} (atP : IsPlaceOver P v)
    (direct : ∀ g ∈ inertiaGroup Gal(Ω/K) P, ρ g=1)
    (reflected : ∀ g ∈ inertiaGroup Gal(Ω/K) (conjPlace P), ρ g=1) (q : ℕ)
    (unit : P.valuation (q:Ω)=1) (ann : ∀ b : B, q • b=0)
    (χ : Gal(Ω/K) →* Multiplicative (ZMod q)) (locχ : IsLocallyConstant χ)
    (mark : χ atP.tameGenerator=ofAdd 1) {t : ℕ} {f h : Gal(Ω/K)}
    (hf : IsFrob P t f) (hh : IsFrob P t h) (same : χ f=χ h) (b : Bool) :
    c (idOrConjInv b f)=c (idOrConjInv b h) := by
  cases b
  · let d : Gal(Ω/K) → n → B := c ∘ conjGal
    let σ := ρ.comp conjGal
    have coc (u v) : d (u*v)=d u+σ u • d v := by
      change c (conjGal (u*v))=_
      rw [map_mul];exact hc _ _
    have tr (g) (hg : g ∈ inertiaGroup Gal(Ω/K) P) : σ g=1 := reflected _ (conjGal_mem_inertiaGroup_iff.2 hg)
    obtain ⟨values,linear⟩ := same_frobenius_value coc (lc.comp_continuous continuous_conjGal) atP tr q
      unit ann χ locχ mark hf hh same
    change c (conjGal f) = c (conjGal h) at values
    change ρ (conjGal f) = ρ (conjGal h) at linear
    change c (conjGal f)⁻¹ = c (conjGal h)⁻¹
    have units : ρ.toHomUnits (conjGal f)=ρ.toHomUnits (conjGal h) := Units.ext linear
    have inv : ρ (conjGal f)⁻¹=ρ (conjGal h)⁻¹ :=
      congrArg (fun u : (Matrix n n R)ˣ ↦ (u⁻¹).val) units
    rw [cocycle_apply_inv hc,cocycle_apply_inv hc,values,inv]
  · exact (same_frobenius_value hc lc atP direct q unit ann χ locχ mark hf hh same).1

end Local

section Ties
variable {ℓ : ℕ} [ThePrime ℓ] {E ι O n : Type} [Field E] [EmbeddedNumberField E]
  [IsCMField E] [CommRing O] [PadicIntegerRing O ℓ] [Fintype n] [DecidableEq n]
  {S₀ J : Finset (FinPlace E)} {γ₀ : Gal(Ω/E)} {N : ℕ}
  {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)} {P₀ : FinPlace E}
  {data : FinPlace E → AuxPrimeData E (ℓ^N) × (ι → O)}

def withFrobenius (data : FinPlace E → AuxPrimeData E (ℓ^N) × (ι → O)) (lifts : FinPlace E → Gal(Ω/E)) :
    FinPlace E → AuxPrimeData E (ℓ^N) × (ι → O) :=
  fun w ↦ ({(data w).1 with frob:=lifts w},(data w).2)

/-- With the actual tied-prime hypotheses, replacing Frobenius lifts preserves
the tied Selmer module at all levels dividing the selector modulus. At the first
prime the slope is zero; elsewhere only the local selector value is needed. -/
theorem tied_module_stable (T : SelmerDatum ℓ S₀ γ₀ O n) (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J data)
    (lifts : FinPlace E → Gal(Ω/E))
    (frob : ∀ v ∈ J, IsFrob (data v).1.place v.q (lifts v))
    (zero : ∀ v ∈ J, v≠P₀ → (data v).1.character (lifts v)=1)
    (R : Finset (FinPlace E)) (i : ι) (a : O) (precision : a ∣ (ℓ:O)^N) :
    T.tiedSelmer R J data i a=T.tiedSelmer R J (withFrobenius data lifts) i a := by
  ext c
  simp only [SelmerDatum.tiedSelmer,mem_selmerModule_iff]
  have compare (hc : ∀ g h, c (g*h)=c g+T.ρ g • c h) (lc : IsLocallyConstant c) :
      c ∈ obeying (tieRelations J data i) (QuotSpan a) ↔
      c ∈ obeying (tieRelations J (withFrobenius data lifts) i) (QuotSpan a) := by
    rw [SelmerDatum.mem_obeying_tieRelations_iff,SelmerDatum.mem_obeying_tieRelations_iff]
    have reading (v : FinPlace E) (hv : v ∈ J) (b : Bool) :
        (data v).2 i • c (idOrConjInv b (data v).1.frob)=(data v).2 i • c (idOrConjInv b (lifts v)) := by
      by_cases first : v=P₀
      · subst v;rw [hJ.first_slope];simp
      let l := (data v).1
      have aux := hJ.isAuxPrimeDataAt v hv
      have good := hJ.auxiliary v hv
      have tr (g) (hg : g ∈ inertiaGroup Gal(Ω/E) l.place) : T.ρ g=1 :=
        T.unramified g ⟨v,fun m ↦ good.1 (T.subset m),l.place,aux.isPlaceOver,hg⟩
      have trc (g) (hg : g ∈ inertiaGroup Gal(Ω/E) (conjPlace l.place)) : T.ρ g=1 :=
        T.unramified g ⟨star v,fun m ↦ good.2.2.2 (T.subset m),_,aux.isPlaceOver.conjPlace_star,hg⟩
      have prime : l.place.valuation ((ℓ^N:ℕ):Ω)=1 := by
        rw [Nat.cast_pow,map_pow,aux.isPlaceOver.valuation_natCast_eq_one_iff.2 aux.notMem,one_pow]
      have selected : l.character l.frob=l.character (lifts v) :=
        (by simpa [first] using hJ.char_frob_eq_ite v hv first v hv : l.character l.frob=1).trans (zero v hv first).symm
      have tag := aux.tame_gen
      have value := same_pair_value hc lc aux.isPlaceOver tr trc (ℓ^N) prime (nsmul_quot_eq_zero precision)
        l.character aux.isLocallyConstant (tag.2.2 ▸ tag.2.1) aux.isFrob (frob v hv) selected b
      exact congrArg ((data v).2 i • ·) value
    constructor <;> intro eq v hv b
    · exact (eq v hv b).trans (reading v hv b)
    · exact (eq v hv b).trans (reading v hv b).symm
  have combined (L K : Set (Gal(Ω/E) →₀ Matrix n n O)) :
      c ∈ obeying (L ∪ K) (QuotSpan a) ↔ c ∈ obeying L (QuotSpan a) ∧ c ∈ obeying K (QuotSpan a) := by
    simp only [mem_obeying,Set.forall_mem_union]
  constructor <;> rintro ⟨hc,unram,rel,lc⟩
  · exact ⟨hc,unram,(combined _ _).2 ⟨((combined _ _).1 rel).1,(compare hc lc).1 ((combined _ _).1 rel).2⟩,lc⟩
  · exact ⟨hc,unram,(combined _ _).2 ⟨((combined _ _).1 rel).1,(compare hc lc).2 ((combined _ _).1 rel).2⟩,lc⟩

end Ties
end New.Selmer.ClassTransfer.Sextic.Ray.Selection
