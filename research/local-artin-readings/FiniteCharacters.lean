import Lib.General.Groups.ProfiniteCharacters
import Mathlib.GroupTheory.ResiduallyFinite

namespace New.QZ

/-- Finite cyclic readings separate the elements of a residually finite commutative
group. First pass to a separating finite quotient, then use its characters. -/
theorem eq_one_of_finite_characters {G : Type*} [CommGroup G] [Group.ResiduallyFinite G]
    (x : G) (test : ∀ f : G →* Multiplicative QZ, f.ker.FiniteIndex → f x=1) : x=1 := by
  apply Group.eq_one_of_forall_finiteIndexNormalSubgroup
  intro H
  apply (QuotientGroup.eq_one_iff x).1
  change Additive.ofMul ((QuotientGroup.mk' H.toSubgroup) x)=0
  apply eq_zero_of_forall_hom_eq_zero
  intro u
  let f := u.toMultiplicativeRight.comp (QuotientGroup.mk' H.toSubgroup)
  have le : H.toSubgroup ≤ f.ker := by
    intro g hg
    change u.toMultiplicativeRight (QuotientGroup.mk g)=1
    rw [(QuotientGroup.eq_one_iff g).2 hg,map_one]
  exact congrArg Multiplicative.toAdd (test f (Subgroup.finiteIndex_of_le le))

end New.QZ
