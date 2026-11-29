import KernelLocal

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete

open Function Filter NumberField Multiplicative New.Selmer.CriticalDepth New.Selmer.CriticalDepth.Seven
open Principal New.Selmer.ClassTransfer.Sextic.Ray.Action Both
open scoped Classical NumberField Topology New.Selmer.DatumAudit.Cubic

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : Algebra E Ω := (Ω.fieldEmb E).toAlgebra

variable {A : Type*} [CommRing A] [TopologicalSpace (Multiplicative A)] [DiscreteTopology (Multiplicative A)]

theorem global_cont (μ : character.ker →* Multiplicative A) (hc : Continuous μ) :
    Continuous (globalRead μ hc) := by
  unfold globalRead
  apply Continuous.comp _ (continuous_artinMap (Γ:=character.ker))
  exact continuous_quot_lift _ hc

theorem product_cont (k : ZMod 289 →+* A) (ξ : A) (t : Site → Bool → A) :
    Continuous (productReading (localReadings k ξ t)) := by
  have kill : (289:A)=0 := by simpa only [map_ofNat,map_zero] using congrArg k (show (289:ZMod 289)=0 by decide)
  have exponent (a : Multiplicative A) : a^(17^2)=1 := by
    apply toAdd.injective
    change (289:ℕ) • a.toAdd=0
    rw [nsmul_eq_mul]
    change (289:A)*a.toAdd=0
    rw [kill,zero_mul]
  have each (w : PairPlace) : Continuous (localReadings k ξ t w) := by
    apply Continuous.of_isOpen_ker
    apply isOpen_of_forall_pow_mem (pow_ne_zero 2 (by decide : (17:ℕ)≠0))
    intro y
    change localReadings k ξ t w (y^(17^2))=1
    rw [map_pow,exponent]
  change Continuous (fun v ↦ productReading (localReadings k ξ t) v)
  simp only [productReading,MonoidHom.finsetProd_apply,MonoidHom.comp_apply]
  fun_prop

theorem component_symbol (w : FinPlace F) (v : (LocField w)ˣ) :
    ∃ h : character.ker, h ∈ decompGroup character.ker (placeOver w) ∧
      artinMap character.ker (locIdele w v)=h := by
  obtain ⟨g,hg⟩ : ∃ g : decompGroup character.ker (placeOver w),
      (g : TopologicalAbelianization (decompGroup character.ker (placeOver w)))=
        localArtin character.ker (placeOver w) w v := QuotientGroup.mk_surjective _
  refine ⟨g.val,g.property,?_⟩
  rw [artinMap_locIdele]
  exact w.isPlaceOver_placeOver.artinAt_eq_of_localArtin_eq hg.symm

theorem unit_symbol (w : FinPlace F) (v : (LocField w)ˣ) (hv : Valued.v v.val=1) :
    ∃ h : character.ker, h ∈ inertiaGroup character.ker (placeOver w) ∧
      artinMap character.ker (locIdele w v)=h := by
  obtain ⟨g,hg,localEq⟩ := w.isPlaceOver_placeOver.exists_mem_inertiaGroup_localArtin_eq (Γ:=character.ker) hv
  refine ⟨g.val,hg,?_⟩
  rw [artinMap_locIdele]
  exact w.isPlaceOver_placeOver.artinAt_eq_of_localArtin_eq localEq

/-- A closed kernel and all local components suffice; no infinite product of arbitrary
abstract homomorphisms is assumed. -/
theorem glue_components (k : ZMod 289 →+* A) (ξ : A) (t : Site → Bool → A)
    (μ : character.ker →* Multiplicative A) (hc : Continuous μ)
    (agree : ∀ x : idelesUnitOff S17, ∀ w : FinPlace F,
      globalRead μ hc (locIdele w (ideleAt w x.val))=
        productReading (localReadings k ξ t) (locIdele w (ideleAt w x.val))) :
    Matches k ξ t μ := by
  let f := globalRead μ hc
  let φ := productReading (localReadings k ξ t)
  have cont : Continuous (f/φ : (𝔸f F)ˣ →* Multiplicative A) :=
    (global_cont μ hc).div' (product_cont k ξ t)
  have closed : IsClosed ((f/φ).ker : Set (𝔸f F)ˣ) := isClosed_singleton.preimage cont
  intro x g atX
  rw [←read_at μ hc _ g atX]
  apply div_eq_one.1
  exact mem_of_locIdele_mem closed (fun w ↦ (show (f/φ) (locIdele w (ideleAt w x.val))=1 from
    div_eq_one.2 (agree x w)))

end New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete
