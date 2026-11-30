import ScalarGram
import Lib.General.Groups.CongruenceSubgroups
import Mathlib.Data.ZMod.Basic

namespace Hearthline.ScalarGram

open Matrix

variable {R ι : Type*} [CommRing R] [StarRing R] [DecidableEq ι] [Fintype ι]

/-- Exactly which scalars occur as determinants in the community project's own group U(aI). -/
theorem exists_unitary_det_iff (i : ι) (a d : R) :
    (∃ g : New.U (a • (1 : Matrix ι ι R)), g.val.val.det = d) ↔
      IsUnit d ∧ star d * d - 1 ∈ ann a := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨(isUnit_iff_isUnit_det _).mp g.val.isUnit,
      det_error (show Preserves a g.val.val from mem_unitaryGroupOf_iff.mp g.property)⟩
  · rintro ⟨hu, he⟩
    obtain ⟨M, hM, rfl⟩ := (exists_det_iff i a d).2 he
    exact ⟨⟨((isUnit_iff_isUnit_det M).mpr hu).unit, mem_unitaryGroupOf_iff.mpr hM⟩, rfl⟩

section
local instance : StarRing (ZMod 18) := starRingOfComm

/-- At a = 3 the actual unitary group contains a matrix of determinant 5, whose square is 7. -/
theorem exists_unitary_det_five (i : ι) :
    ∃ g : New.U ((3 : ZMod 18) • (1 : Matrix ι ι (ZMod 18))),
      g.val.val.det = 5 ∧ g.val.val.det * g.val.val.det = 7 := by
  have hu : IsUnit (5 : ZMod 18) := (ZMod.isUnit_iff_coprime 5 18).mpr (by decide)
  have he : star (5 : ZMod 18) * 5 - 1 ∈ ann (3 : ZMod 18) := by
    change (5 * 5 - 1 : ZMod 18) * 3 = 0
    decide
  obtain ⟨g, hd⟩ := (exists_unitary_det_iff i 3 5).2 ⟨hu, he⟩
  refine ⟨g, hd, ?_⟩
  rw [hd]
  decide

end
end Hearthline.ScalarGram
