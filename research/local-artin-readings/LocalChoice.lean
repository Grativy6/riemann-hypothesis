import LocalInjectivity
import New.Congruences.FirstOrder.TiedTraces

noncomputable section

namespace New.IsPlaceOver

open Valued WithZero

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K]
    [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω] {A : ClosurePlace} {w : FinPlace K}
    (h : IsPlaceOver A w)
include h

/-- Once a class above the specified Frobenius power is fixed, there is exactly one
local element representing it, and its normalized order is forced. -/
theorem unique_of_frobenius {s : decompGroup Γ A} {m : ℕ} (hs : IsFrob A (w.q^m) s.val⁻¹) :
    ∃! x : (LocField w)ˣ, v x.val=exp (-(m:ℤ)) ∧ localArtin Γ A w x=s := by
  obtain ⟨x, hx, art⟩ := h.exists_localArtin_eq_of_isFrob_pow hs
  exact ⟨x,⟨hx,art⟩,fun y hy ↦ h.localArtin_injective (hy.2.trans art.symm)⟩

/-- Specifying the Frobenius power on residues alone still allows distinct classes.
The uniformizers π and −π give two different geometric Frobenius symbols. -/
theorem distinct_frobenius_classes :
    ∃ s t : decompGroup Γ A, IsFrob A w.q s.val ∧ IsFrob A w.q t.val ∧
      (s : TopologicalAbelianization (decompGroup Γ A)) ≠ t := by
  obtain ⟨s,hs,es⟩ := h.exists_isFrob_localArtin_eq_inv (Γ:=Γ) (v_uniformizer w)
  have hneg : v (-uniformizer w).val=exp (-1) := by simp
  obtain ⟨t,ht,et⟩ := h.exists_isFrob_localArtin_eq_inv (Γ:=Γ) hneg
  refine ⟨s,t,hs,ht,fun eq ↦ ?_⟩
  have same := h.localArtin_injective (es.trans ((congrArg Inv.inv eq).trans et.symm))
  have impossible := congrArg Units.val same
  have zero : (2 : LocField w)*(uniformizer w).val=0 := by
    change (uniformizer w).val= -(uniformizer w).val at impossible
    linear_combination impossible
  exact (mul_ne_zero (by norm_num) (Units.ne_zero _)) zero

end New.IsPlaceOver

namespace New.Patching.TaylorWilesPlaces.LocalChoice

variable {E J : Type} [Field E] [NumberField E] [NumberField.IsCMField E] [Algebra E Ω]
    {m : ℕ} {Q : TaylorWilesPlaces E J m} {j : J}

private theorem eq_of_data (P R : Q.LocalChoice j) (π : P.ϖ=R.ϖ) (u : P.tameUnit=R.tameUnit)
    (ind : P.ind=R.ind) : P=R := by
  cases P
  cases R
  simp only at π u ind
  subst_vars
  rfl

/-- Once the Frobenius datum and its tame generator have been chosen, all the data
in LocalChoice are determined, including the entire residue logarithm. -/
theorem choice_eq (P R : Q.LocalChoice j) : P=R := by
  let A := (Q.frobData j).isPlaceOver
  have π : P.ϖ=R.ϖ := A.localArtin_injective (P.localArtin_ϖ.trans R.localArtin_ϖ.symm)
  have units : P.tameUnit=R.tameUnit :=
    A.localArtin_injective (P.localArtin_tameUnit.trans R.localArtin_tameUnit.symm)
  apply eq_of_data P R π units
  obtain ⟨z, hz, symbol, powers, -⟩ := A.exists_isTameUnit
  have z_eq : z=P.tameUnit := A.localArtin_injective (symbol.trans P.localArtin_tameUnit.symm)
  have residue_eq : (LocInt (Q.place j)).unitGroupToResidueFieldUnits ⟨z,hz⟩ =
      residueUnit z.val := eq_residueUnit rfl rfl
  apply MonoidHom.ext
  intro y
  obtain ⟨n, hn⟩ := powers y
  rw [residue_eq,z_eq] at hn
  rw [←hn,map_zpow,map_zpow,P.ind_tameUnit,units,R.ind_tameUnit]

theorem all_choices_agree : Subsingleton (Q.LocalChoice j) := ⟨choice_eq⟩

end New.Patching.TaylorWilesPlaces.LocalChoice
