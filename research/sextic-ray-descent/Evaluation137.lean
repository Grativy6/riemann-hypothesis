import RootsAt137

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.UnitTest

open Polynomial Function New.Selmer.CriticalDepth.Seven
open scoped Classical

private local instance : Fact (Nat.Prime 137) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide

def liftInt (i : Fin 3) : ℤ_[137] := (lifted_root i).choose

theorem reduction_lift (i : Fin 3) : PadicInt.toZMod (liftInt i) = residues i :=
  (lifted_root i).choose_spec.2

abbrev liftRat (i : Fin 3) : ℚ_[137] := liftInt i

theorem lift_injective : Injective liftRat := by
  intro i j e
  have inside : liftInt i = liftInt j := Subtype.ext e
  have reduced := congrArg PadicInt.toZMod inside
  rw [reduction_lift, reduction_lift] at reduced
  exact (by decide : Injective residues) reduced

theorem root_of_lift (i : Fin 3) : (form ℚ_[137]).IsRoot (liftRat i) := by
  have eq := (lifted_root i).choose_spec.1
  change liftInt i ^ 3 - 5 * liftInt i - 5 = 0 at eq
  have rat : liftRat i ^ 3 - 5 * liftRat i - 5 = 0 := by
    have mapped := congrArg (PadicInt.Coe.ringHom (p := 137)) eq
    simpa only [map_pow, map_sub, map_mul, map_ofNat, map_zero, PadicInt.Coe.ringHom_apply] using mapped
  simpa [Polynomial.IsRoot,form,cubic,Cubic.toPoly,sub_eq_add_neg] using rat

private theorem equals_form :
    (form ℚ).map (algebraMap ℚ ℚ_[137]) = form ℚ_[137] := by
  simp [form,cubic,Cubic.toPoly,map_ofNat]

theorem padic_splits : ((form ℚ).map (algebraMap ℚ ℚ_[137])).Splits := by
  rw [equals_form,splits_iff_card_roots]
  apply le_antisymm (Polynomial.card_roots' _)
  have nonzero := (monic ℚ_[137]).ne_zero
  have sub : Finset.univ.image liftRat ⊆ (form ℚ_[137]).roots.toFinset := by
    intro a ha
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.1 ha
    exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots nonzero).2 (root_of_lift i))
  have card := (Finset.card_le_card sub).trans (Multiset.toFinset_card_le _)
  simpa [Finset.card_image_of_injective _ lift_injective,degree] using card

/-- A rational embedding of the actual sextic into the 137-adic field. -/
def embed : F →ₐ[ℚ] ℚ_[137] := IsSplittingField.lift F (form ℚ) padic_splits


abbrev LocalRoot := (form ℚ).rootSet ℚ_[137]

private theorem local_card : Nat.card LocalRoot = 3 := by
  obtain ⟨e⟩ := Polynomial.nonempty_rootSet_equiv_fin rational_irreducible.separable padic_splits
  exact (Nat.card_congr e).trans (by simp [degree])

private def localRoot (i : Fin 3) : LocalRoot :=
  ⟨liftRat i, (Polynomial.mem_rootSet_of_ne (monic ℚ).ne_zero).2 (by
    rw [aeval_def, ← Polynomial.eval_map, equals_form]
    exact root_of_lift i)⟩

private def fromLift : Fin 3 ≃ LocalRoot := Equiv.ofBijective localRoot <|
  (Nat.bijective_iff_injective_and_card _).2
    ⟨fun _ _ h ↦ lift_injective (congrArg (fun z : LocalRoot ↦ z.val) h),
      (Nat.card_fin 3).trans local_card.symm⟩

private def fromField : Root ≃ LocalRoot :=
  let f (x : Root) : LocalRoot := ⟨embed x.val, Polynomial.rootSet_mapsTo embed x.property⟩
  Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card _).2
    ⟨fun _ _ h ↦ Subtype.ext (embed.injective (congrArg Subtype.val h)),
      (Nat.card_congr numberRoots).trans ((Nat.card_fin 3).trans local_card.symm)⟩)

private def label : Equiv.Perm (Fin 3) :=
  numberRoots.symm.trans (fromField.trans fromLift.symm)

private theorem label_spec (i : Fin 3) :
    embed (numberRoots.symm i).val = liftRat (label i) := by
  have h : fromLift (label i) = fromField (numberRoots.symm i) :=
    fromLift.apply_symm_apply _
  exact (congrArg Subtype.val h).symm

private theorem action_spec (g : G) (i : Fin 3) :
    g (numberRoots.symm i).val = (numberRoots.symm (permEquiv g i)).val := by
  have h : Gal.galActionHom (form ℚ) F (Gal.restrict (form ℚ) F g) (numberRoots.symm i) =
      numberRoots.symm (permEquiv g i) := by
    apply numberRoots.injective
    change _ = numberRoots (numberRoots.symm (permHom g i))
    simp [permHom, Equiv.permCongrHom, Equiv.permCongr_apply]
  exact (Gal.galActionHom_restrict _ _ g (numberRoots.symm i)).symm.trans (congrArg Subtype.val h)

/-- Every ordering of the three residue roots is realized by a rational embedding
of the named splitting field into the 137-adic field. -/
theorem realise (order : Equiv.Perm (Fin 3)) :
    ∃ e : F →ₐ[ℚ] ℚ_[137], ∀ i, e (numberRoots.symm i).val = liftRat (order i) := by
  let g := permEquiv.symm (order.trans label.symm)
  refine ⟨embed.comp g.toAlgHom, fun i ↦ ?_⟩
  change embed (g (numberRoots.symm i).val) = _
  rw [action_spec, label_spec]
  simp [g]

end New.Selmer.ClassTransfer.Sextic.UnitTest
