import UniformizerRows

namespace New.Selmer.ClassTransfer.Sextic.Ray.Principal

variable {G : Type*} [AddCommGroup G]

/-- All sums of a positive and a negative position leave precisely one additive constant free. -/
theorem constant_of_pair_sums (p m p' m' : Fin 3 → G)
    (same : ∀ i j, p i + m j = p' i + m' j) :
    ∃! c, (∀ i, p' i = p i + c) ∧ (∀ j, m' j = m j - c) := by
  let c := p' 0-p 0
  have minus (j) : m' j=m j-c := by
    calc m' j = (p' 0+m' j)-p' 0 := by abel
         _ = (p 0+m j)-p' 0 := by rw [←same 0 j]
         _ = m j-c := by dsimp [c];abel
  have positive (i) : p' i=p i+c := by
    calc p' i = (p' i+m' 0)-m' 0 := by abel
         _ = (p i+m 0)-(m 0-c) := by rw [←same i 0,minus]
         _ = p i+c := by abel
  refine ⟨c,⟨positive,minus⟩,?_⟩
  rintro v ⟨hp,-⟩
  exact add_left_cancel ((hp 0).symm.trans (positive 0))

/-- The marked pairs from the three possible generators at the three possible roots
range over all nine positive/negative pairs. -/
theorem all_markers : Function.Bijective
    (fun x : Fin 3 × Fin 3 ↦ (x.1-x.2,x.1+x.2)) := by decide

/-- A zero sum fixes the remaining constant precisely when multiplication by three
separates values in the target group. -/
theorem equal_of_markers_and_sum (p m p' m' : Fin 3 → G)
    (same : ∀ h k : Fin 3, p (h-k) + m (h+k) = p' (h-k) + m' (h+k))
    (sum : ∑ i, p i = ∑ i, p' i) (cancel : ∀ a : G, 3 • a = 0 → a=0) : p=p' ∧ m=m' := by
  have pairs (i j : Fin 3) : p i+m j=p' i+m' j := by
    obtain ⟨⟨h,k⟩,eq⟩ := all_markers.2 (i,j)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact same h k
  obtain ⟨c,⟨hp,hm⟩,-⟩ := constant_of_pair_sums _ _ _ _ pairs
  have z : 3 • c=0 := by
    simp only [hp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at sum
    exact add_left_cancel (sum.symm.trans (add_zero _).symm)
  have dead := cancel c z
  exact ⟨funext fun j ↦ by rw [hp,dead,add_zero],funext fun j ↦ by rw [hm,dead,sub_zero]⟩

end New.Selmer.ClassTransfer.Sextic.Ray.Principal
