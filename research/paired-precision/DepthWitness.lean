import Mathlib.Data.Nat.Basic

namespace Hearthline.PairedTilting.Witness

/-- The number of visible p-adic digits of a generator of order p^(2i-1) and
tame image of order p^i, when only elements killed by p^m are allowed. -/
def height (i m : ℕ) := min i (m+1-i)

theorem from_orders {e i : ℕ} (hi : 0 < i) (fits : 2*i-1 ≤ e) (m : ℕ) :
    e-(e-i+(2*i-1-m))=height i m := by
  unfold height
  omega

theorem unique_at_odd {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    height i (2*j-1) ≤ j ∧ (height i (2*j-1)=j ↔ i=j) := by
  unfold height
  omega

theorem two_at_even {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    height i (2*j) ≤ j ∧ (height i (2*j)=j ↔ i=j ∨ i=j+1) := by
  unfold height
  omega

/-- Shifting the source orders up by one moves the unique peaks to even levels.
Consecutive powers of p^2 read those separated peaks. -/
theorem squared_modulus_peaks {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    min i (2*j-i) ≤ j ∧ (min i (2*j-i)=j ↔ i=j) := by omega

end Hearthline.PairedTilting.Witness
