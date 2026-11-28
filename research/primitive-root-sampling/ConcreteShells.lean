import UniformEndpoint
import FixedFamily

noncomputable section
open Finset Polynomial New New.Selmer Hearthline.ShellIndices Hearthline.ShellSampling
open Hearthline.CyclotomicNodes Hearthline.FamilyBudget Hearthline.ZeroBudget
open Hearthline.CoordinateTransfer Hearthline.UniformEndpoint Hearthline.FixedFamily
open scoped ENNReal NNReal NNRat Classical

namespace Hearthline.ConcreteShells

/-- The extremizer really has exactly the prescribed number of roots on this shell. -/
theorem same_count_extremal {p n : ℕ} [ThePrime p] {ω : intQpBar p}
    (prim : IsPrimitiveRoot ω (p^(n+1))) (m : ℕ) : sameCount (extremal ω m) n = m := by
  let s := (range m).val.map (node ω)
  have roots : (extremal ω m).roots = s := by
    change (extremal ω m).roots = (range m).val.map (node ω)
    rw [← roots_multiset_prod_X_sub_C ((range m).val.map (node ω))]
    simp only [extremal,Finset.prod,Multiset.map_map,Function.comp_def]
  have on_shell (a : intQpBar p) (ha : a ∈ s) : ellVal a.val = (rootRadius p (n+1) : ℝ≥0) := by
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.1 ha
    exact node_val prim i
  rw [sameCount,rootsOfValuation,roots,Multiset.filter_eq_self.2 on_shell]
  simp [s]

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
local instance : ThePrime 17 := {}

private theorem φ1 : Nat.totient (17^(0+1)) = 16 := by
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 17)]; decide
private theorem φ2 : Nat.totient (17^(1+1)) = 272 := by
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 17)]; decide

private theorem phi17 : Nat.totient 17 = 16 := φ1
private theorem phi289 : Nat.totient 289 = 272 := φ2

theorem order_289_excess (m : ℕ) : excess 17 1 m = ((m/16:ℕ):ℝ≥0)/17 := by
  simp only [excess,ShellSampling.mass,charge,sum_range_succ,sum_range_zero,zero_add,width,
    pow_zero,mul_one,rootRadius,φ2,NNRat.cast_inv,NNRat.cast_natCast,Nat.cast_mul]
  norm_num
  ring

theorem order_289_first_failure : firstFailure 17 1 (1/17) = 32 := by
  have ok (m : ℕ) : good 17 1 m (1/17) ↔ m < 32 := by
    rw [good,order_289_excess]
    have div : (((m/16:ℕ):ℝ≥0)/17 ≤ 1/17) ↔ m/16 ≤ 1 := by
      rw [div_le_div_iff_of_pos_right (by positivity)]
      exact_mod_cast Iff.rfl
    rw [div]
    norm_num [width]
    omega
  apply le_antisymm (failure_le (fun hm ↦ (lt_irrefl 32) ((ok 32).1 hm)))
  exact le_of_not_gt (fun low ↦ failure_bad 17 1 (1/17) ((ok _).2 low))

theorem order_17_first_failure (δ : ℝ≥0) : firstFailure 17 0 δ = 16 := by
  apply le_antisymm (by simpa [width] using failure_le_width 17 0 δ)
  apply le_of_not_gt
  intro lt
  exact failure_bad 17 0 δ ⟨by simpa [width] using lt,by simp [excess,ShellSampling.mass,charge]⟩

/-- For the first two positive orders, cost 19/17 is already enough to defeat
the prescribed tolerance 1/17. The strict inequality is necessary. -/
theorem two_orders (B : ℝ≥0) :
    covers 17 (1/16) {0,1} B (1/17) ↔ B < 19/17 := by
  have allow : ∀ n ∈ ({0,1} : Finset ℕ), rootRadius 17 (n+1) ≤ 1/16 := by
    intro n hn
    rcases mem_insert.1 hn with rfl | hs
    · norm_num [rootRadius,phi17]
    · obtain rfl := mem_singleton.1 hs
      norm_num [rootRadius,phi289]
      exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by norm_num)
  rw [covers_iff _ allow,threshold]
  norm_num [order_17_first_failure,order_289_first_failure,ShellSampling.mass,rootRadius,phi17,phi289]

theorem seventeen_zero_error (B : ℝ≥0) {s₀ : ℕ} (nonempty : 1 ≤ s₀) :
    (∃ H, jointRule 17 (fun _ ↦ True) (1/16) B H s₀) ↔ B < 17/16 := by
  have pos : (0:ℚ≥0) < 1/16 := by norm_num
  obtain ⟨N,start⟩ := first_admissible (p := 17) pos
  have init : rootRadius 17 (0+1) ≤ 1/16 := by norm_num [rootRadius,phi17]
  obtain rfl := Nat.eq_zero_of_le_zero ((start 0).1 init)
  rw [uniform_iff_below_limit start B nonempty]
  have le : (1:ℝ≥0)/17 ≤ 1 := (div_le_one (by positivity)).2 (by norm_num)
  have sub : (1:ℝ≥0)-1/17 = 16/17 := (tsub_eq_iff_eq_add_of_le le).2 (by norm_num)
  norm_num [limit,ratio,sub]

/-- The same budget at the endpoint distinguishes the two quantifier orders. -/
theorem at_the_boundary (k : ℕ) :
    (¬∃ H, jointRule 17 (fun _ ↦ True) (1/16) (17/16) H 1) ∧
      ∃ H, ∀ s₀, jointRule 17 (· ≤ k) (1/16) (17/16) H s₀ := by
  exact ⟨fun h ↦ (lt_irrefl _) ((seventeen_zero_error _ le_rfl).1 h),
    exact_all_coordinate_counts (by norm_num) _ k⟩

end Hearthline.ConcreteShells
