import New.Congruences.Selmer.Line
import Mathlib.Algebra.Order.Floor.Div

noncomputable section
namespace Hearthline.PairedTilting

open New New.Selmer NumberField Module IsLocalRing IsDiscreteValuationRing
variable {ℓ : ℕ} [ThePrime ℓ]

theorem earlier_room (O : CoeffRing ℓ)
    (h : 4*addVal O (ℓ : O.val)+1<Nat.card (ResidueField O.val)) :
    2*Fintype.card Unit*((addVal O.val ((ℓ:O.val)^2)).toNat ⌈/⌉ 2)+1 < Nat.card (ResidueField O.val) := by
  obtain ⟨v,hv⟩ : ∃ v : ℕ, (v:ℕ∞)=addVal O (ℓ:O.val) := ENat.ne_top_iff_exists.1
    (fun eq ↦ (NeZero.ne (ℓ:O.val)) (addVal_eq_top_iff.1 eq))
  rw [←hv] at h
  have old : 4*v+1<Nat.card (ResidueField O.val) := by exact_mod_cast h
  rw [addVal_pow,nsmul_eq_mul,←hv]
  change 2*Fintype.card Unit*((2*v) ⌈/⌉ 2)+1 < _
  rw [Fintype.card_unit,Nat.mul_one,Nat.ceilDiv_eq_add_pred_div]
  omega

end Hearthline.PairedTilting
