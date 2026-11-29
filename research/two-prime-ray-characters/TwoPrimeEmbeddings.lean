import AuxiliaryFrames
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Site

open Function Polynomial New.Selmer.CriticalDepth.Seven
open scoped Classical

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide

variable (s : Site)

private theorem small (a : ℤ_[s.q]) : PadicInt.toZMod a = 0 ↔ ‖a‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton, PadicInt.norm_lt_one_iff_dvd]

private theorem value (a : ℤ_[s.q]) :
    aeval a (form ℤ) = a ^ 3 - 5 * a - 5 := by
  simp [form,cubic,Cubic.toPoly,map_ofNat]
  ring

private theorem deriv (a : ℤ_[s.q]) :
    aeval a (form ℤ).derivative = 3 * a ^ 2 - 5 := by
  simp [form,cubic,Cubic.toPoly,derivative_add,derivative_mul,map_ofNat]
  ring

theorem lifted_root (i : Fin 3) : ∃ z : ℤ_[s.q],
    z ^ 3 - 5 * z - 5 = 0 ∧ PadicInt.toZMod z = s.roots i := by
  let a : ℤ_[s.q] := (s.roots i).val
  have reduction : PadicInt.toZMod a = s.roots i := by simp [a]
  have hs : ‖aeval a (form ℤ)‖ < 1 := (s.small _).1 (by
    simp only [s.value,map_sub,map_pow,map_mul,map_ofNat,reduction]
    exact (s.roots_simple i).1)
  have nonzero : ¬ ‖aeval a (form ℤ).derivative‖ < 1 := by
    rw [← s.small]
    simp only [s.deriv,map_sub,map_pow,map_mul,map_ofNat,reduction]
    exact (s.roots_simple i).2
  have hu := le_antisymm (PadicInt.norm_le_one (aeval a (form ℤ).derivative)) (le_of_not_gt nonzero)
  obtain ⟨z,hz,close,-,-⟩ := hensels_lemma (F:=form ℤ) (a:=a) (by simpa [hu] using hs)
  refine ⟨z,(s.value z).symm.trans hz,?_⟩
  rwa [hu, ← s.small, map_sub, sub_eq_zero, reduction] at close

def liftInt (i : Fin 3) : ℤ_[s.q] := (s.lifted_root i).choose
abbrev liftRat (i : Fin 3) : ℚ_[s.q] := s.liftInt i

theorem reduction_lift (i : Fin 3) : PadicInt.toZMod (s.liftInt i) = s.roots i :=
  (s.lifted_root i).choose_spec.2

theorem lift_injective : Injective s.liftRat := by
  intro i j h
  have eq := congrArg PadicInt.toZMod (Subtype.ext h : s.liftInt i = s.liftInt j)
  rw [s.reduction_lift,s.reduction_lift] at eq
  exact s.roots_injective eq

private theorem root_of_lift (i : Fin 3) : (form ℚ_[s.q]).IsRoot (s.liftRat i) := by
  have eq : s.liftInt i ^ 3 - 5 * s.liftInt i - 5 = 0 := (s.lifted_root i).choose_spec.1
  have rat : s.liftRat i ^ 3 - 5 * s.liftRat i - 5 = 0 := by
    have mapped := congrArg (PadicInt.Coe.ringHom (p:=s.q)) eq
    simpa only [map_pow,map_sub,map_mul,map_ofNat,map_zero,PadicInt.Coe.ringHom_apply] using mapped
  simpa [Polynomial.IsRoot,form,cubic,Cubic.toPoly,sub_eq_add_neg] using rat

private theorem equals_form : (form ℚ).map (algebraMap ℚ ℚ_[s.q]) = form ℚ_[s.q] := by
  simp [form,cubic,Cubic.toPoly,map_ofNat]

theorem padic_splits : ((form ℚ).map (algebraMap ℚ ℚ_[s.q])).Splits := by
  rw [s.equals_form,splits_iff_card_roots]
  apply le_antisymm (Polynomial.card_roots' _)
  have sub : Finset.univ.image s.liftRat ⊆ (form ℚ_[s.q]).roots.toFinset := by
    intro a ha
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.1 ha
    exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots (monic ℚ_[s.q]).ne_zero).2 (s.root_of_lift i))
  have card := (Finset.card_le_card sub).trans (Multiset.toFinset_card_le _)
  simpa [Finset.card_image_of_injective _ s.lift_injective,degree] using card

private def initial : F →ₐ[ℚ] ℚ_[s.q] := IsSplittingField.lift F (form ℚ) s.padic_splits
private abbrev localRoots := (form ℚ).rootSet ℚ_[s.q]

private theorem local_card : Nat.card s.localRoots = 3 := by
  obtain ⟨e⟩ := Polynomial.nonempty_rootSet_equiv_fin rational_irreducible.separable s.padic_splits
  exact (Nat.card_congr e).trans (by simp [degree])

private def lifted (i : Fin 3) : s.localRoots :=
  ⟨s.liftRat i,(Polynomial.mem_rootSet_of_ne (monic ℚ).ne_zero).2 (by
    rw [aeval_def,← Polynomial.eval_map,s.equals_form]
    exact s.root_of_lift i)⟩

private def fromLift : Fin 3 ≃ s.localRoots := Equiv.ofBijective s.lifted <|
  (Nat.bijective_iff_injective_and_card _).2
    ⟨fun _ _ h ↦ s.lift_injective (congrArg (fun z : s.localRoots ↦ z.val) h),
      (Nat.card_fin 3).trans s.local_card.symm⟩

private def fromField : Root ≃ s.localRoots :=
  let f (x : Root) : s.localRoots := ⟨s.initial x.val,Polynomial.rootSet_mapsTo s.initial x.property⟩
  Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card _).2
    ⟨fun _ _ h ↦ Subtype.ext (s.initial.injective (congrArg Subtype.val h)),
      (Nat.card_congr numberRoots).trans ((Nat.card_fin 3).trans s.local_card.symm)⟩)

private def label : Equiv.Perm (Fin 3) := numberRoots.symm.trans (s.fromField.trans s.fromLift.symm)

private theorem label_spec (i : Fin 3) : s.initial (numberRoots.symm i).val = s.liftRat (s.label i) := by
  have h : s.fromLift (s.label i) = s.fromField (numberRoots.symm i) := s.fromLift.apply_symm_apply _
  exact (congrArg Subtype.val h).symm

theorem apply_root (g : G) (i : Fin 3) :
    g (numberRoots.symm i).val = (numberRoots.symm (permEquiv g i)).val := by
  have h : Gal.galActionHom (form ℚ) F (Gal.restrict (form ℚ) F g) (numberRoots.symm i) =
      numberRoots.symm (permEquiv g i) := by
    apply numberRoots.injective
    change _ = numberRoots (numberRoots.symm (permHom g i))
    simp [permHom,Equiv.permCongrHom,Equiv.permCongr_apply]
  exact (Gal.galActionHom_restrict _ _ g (numberRoots.symm i)).symm.trans (congrArg Subtype.val h)

/-- Each assignment of the three roots gives a rational embedding into the
completion at the original rational prime. Both primes use the same global roots. -/
def embedding (order : Equiv.Perm (Fin 3)) : F →ₐ[ℚ] ℚ_[s.q] :=
  s.initial.comp (permEquiv.symm (order.trans s.label.symm)).toAlgHom

theorem embedding_spec (order : Equiv.Perm (Fin 3)) (i : Fin 3) :
    s.embedding order (numberRoots.symm i).val = s.liftRat (order i) := by
  simp only [embedding,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,apply_root,label_spec,
    Equiv.trans_apply,MulEquiv.apply_symm_apply,Equiv.apply_symm_apply]

end New.Selmer.ClassTransfer.Sextic.Ray.Site
