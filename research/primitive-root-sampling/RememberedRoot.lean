import PositiveShells

noncomputable section
open Finset Polynomial New New.Selmer Hearthline.CoordinateTransfer
open scoped ENNReal NNReal NNRat Classical

namespace Hearthline.RememberedRoot

variable {p : ℕ} [ThePrime p]

/-- One previously observed root in a known valuation interval. -/
def marked (lo ρ : ℚ≥0) (g : (intQpBar p)[X]) : Prop :=
  ∃ a ∈ g.roots, (lo:ℝ≥0) ≤ ellVal a.val ∧ ellVal a.val ≤ (ρ:ℝ≥0)

theorem marked_mono {lo lo' ρ : ℚ≥0} {g : (intQpBar p)[X]} (le : lo' ≤ lo) (h : marked lo ρ g) :
    marked lo' ρ g := by
  obtain ⟨a,ha,left,right⟩ := h
  exact ⟨a,ha,(show ((lo':ℝ≥0):ℝ≥0∞) ≤ (lo:ℝ≥0) by exact_mod_cast le).trans left,right⟩

/-- The observed root contributes its full valuation at the starting radius.
At radius r it contributes only r. The difference pays the next sampling tolerance. -/
theorem credit {lo ρ r : ℚ≥0} {g : (intQpBar p)[X]} (mark : marked lo ρ g)
    (below : r ≤ ρ) (gap : r+r ≤ lo) : gaussVal r g + (r:ℝ≥0) ≤ gaussVal ρ g := by
  obtain ⟨a,ha,lower,upper⟩ := mark
  obtain ⟨tail,rest⟩ := Multiset.exists_cons_of_mem ha
  have both : ((r:ℝ≥0):ℝ≥0∞)+(r:ℝ≥0) ≤ ellVal a.val :=
    (show ((r:ℝ≥0):ℝ≥0∞)+(r:ℝ≥0) ≤ (lo:ℝ≥0) by exact_mod_cast gap).trans lower
  have one : ((r:ℝ≥0):ℝ≥0∞) ≤ ellVal a.val := le_self_add.trans both
  have remaining : (tail.map (fun b : intQpBar p ↦ min (ellVal b.val) (r:ℝ≥0))).sum ≤
      (tail.map (fun b : intQpBar p ↦ min (ellVal b.val) (ρ:ℝ≥0))).sum :=
    Multiset.sum_map_le_sum_map _ _ (fun b _ ↦ min_le_min_left (ellVal b.val)
      (show ((r:ℝ≥0):ℝ≥0∞) ≤ (ρ:ℝ≥0) by exact_mod_cast below))
  rw [gaussVal_eq_add_sum_roots (ρ := r),gaussVal_eq_add_sum_roots (ρ := ρ),rest]
  simp only [Multiset.map_cons,Multiset.sum_cons,min_eq_right one,min_eq_left upper]
  calc _ = gaussVal 0 g + (((r:ℝ≥0):ℝ≥0∞)+(r:ℝ≥0) +
            (tail.map (fun b : intQpBar p ↦ min (ellVal b.val) (r:ℝ≥0))).sum) := by ac_rfl
    _ ≤ _ := add_le_add_right (add_le_add both remaining) _

/-- An evaluation strictly above its original reading requires a root at the new
radius. Away from that shell, evaluation is exactly the Gauss valuation there. -/
theorem mark_of_failure {r ρ : ℚ≥0} {g : (intQpBar p)[X]} {x y : intQpBar p}
    (below : r ≤ ρ) (deep : (ρ:ℝ≥0) ≤ ellVal x.val) (at_y : ellVal y.val = (r:ℝ≥0))
    (fail : ¬ellVal (g.eval y).val ≤ ellVal (g.eval x).val) :
    ∃ a ∈ g.roots, ellVal a.val = (r:ℝ≥0) := by
  by_contra! none
  have empty : rootsOfValuation g r = 0 := Multiset.eq_zero_iff_forall_notMem.2 fun a ha ↦
    (none a (Multiset.mem_filter.1 ha).1) (ellVal_of_mem_rootsOfValuation ha)
  have same := ellVal_eval_add_card_mul g at_y
  rw [empty] at same
  simp only [Multiset.card_zero,Nat.cast_zero,zero_mul,add_zero,Multiset.map_zero,Multiset.sum_zero] at same
  exact fail (same.le.trans ((gaussVal_mono below g).trans (gaussVal_le_eval _ deep)))

private theorem radius_mono {a b : ℕ} (le : a ≤ b) : rootRadius p (b+1) ≤ rootRadius p (a+1) := by
  unfold rootRadius
  exact inv_anti₀ (Nat.cast_pos.2 (totient_pow_pos _)) (Nat.cast_le.2 (strictMono_totient_pow_succ.monotone le))

/-- One stage of exact fixed-family sampling. Every previously marked polynomial is
safe, and any failure marks a polynomial for later stages. Both the new floor and
the order bound are chosen before seeing the family. -/
theorem stage {ρ lo : ℚ≥0} (hρ : 0 < ρ) (hlo : 0 < lo) (B : ℝ≥0) :
    ∃ H : ℕ, ∃ lo' : ℚ≥0, 0 < lo' ∧ lo' ≤ lo ∧
    ∀ (ι : Type) [Fintype ι] (g : ι → (intQpBar p)[X]) (x : ι → intQpBar p),
      (∀ i, (ρ:ℝ≥0) ≤ ellVal (x i).val) → (∑ i, ellVal ((g i).eval (x i)).val ≤ B) →
      ∃ ζ : intQpBar p, ζ^(p^H)=1 ∧ ellVal (ζ-1).val ≤ (ρ:ℝ≥0) ∧
        (∀ i, marked lo ρ (g i) → ellVal ((g i).eval (ζ-1)).val ≤ ellVal ((g i).eval (x i)).val) ∧
        ∀ i, ¬ellVal ((g i).eval (ζ-1)).val ≤ ellVal ((g i).eval (x i)).val → marked lo' ρ (g i) := by
  let r := min ρ lo/2
  have pos : 0 < r := half_pos (lt_min hρ hlo)
  have below : r ≤ ρ := (half_le_self (by positivity : 0 ≤ min ρ lo)).trans (min_le_left ..)
  have gap : r+r ≤ lo := (add_halves (min ρ lo)).le.trans (min_le_right ..)
  obtain ⟨H,test⟩ := Hearthline.PositiveShells.positive_stage (p := p) pos B
    (show (0:ℝ≥0) < (r:ℝ≥0) by exact_mod_cast pos)
  have next_pos : 0 < rootRadius p (H+1) := inv_pos.2 (Nat.cast_pos.2 (totient_pow_pos _))
  refine ⟨H,min lo (rootRadius p (H+1)),lt_min hlo next_pos,min_le_left ..,?_⟩
  intro ι _ g x deep init
  obtain ⟨z,zw,zrad,each⟩ := test ι g
    ((sum_le_sum fun i _ ↦ (gaussVal_mono below (g i)).trans (gaussVal_le_eval _ (deep i))).trans init)
  let y := z-1
  have at_i (i : ι) : ellVal ((g i).eval y).val ≤ gaussVal r (g i)+(r:ℝ≥0) := each i
  have far : ellVal y.val ≤ (ρ:ℝ≥0) := zrad.trans (by exact_mod_cast below)
  refine ⟨z,zw,far,fun i mark ↦ (at_i i).trans ((credit mark below gap).trans (gaussVal_le_eval _ (deep i))),?_⟩
  obtain ⟨n,nH,prim,rs⟩ := recover_order zw zrad
  have newval : ellVal y.val = (rootRadius p (n+1) : ℝ≥0) := ellVal_sub_one_eq_rootRadius (by omega) prim
  intro i failed
  obtain ⟨a,ha,eq⟩ := mark_of_failure (rs.trans below) (deep i) newval failed
  refine ⟨a,ha,?_,?_⟩
  · rw [eq]
    exact_mod_cast (min_le_right lo (rootRadius p (H+1))).trans (radius_mono nH.le)
  · rw [eq]
    exact_mod_cast rs.trans below

end Hearthline.RememberedRoot
