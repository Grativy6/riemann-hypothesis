import Lib.General.Algebra.FittingIdealsAndLengths
import Mathlib.LinearAlgebra.Isomorphisms

noncomputable section
namespace Hearthline.SelmerTies

open Function LinearMap Submodule Module

variable {R X Y : Type*} [CommRing R] [AddCommGroup X] [AddCommGroup Y]
  [Module R X] [Module R Y]

/-- Classes in a fixed ambient module with tame reading equal to slope times Frobenius reading. -/
def tie (C : Submodule R X) (T F : X →ₗ[R] Y) (s : R) : Submodule R X :=
  C ⊓ (T-s • F).ker

def common (C : Submodule R X) (T F : X →ₗ[R] Y) : Submodule R X :=
  (C ⊓ T.ker) ⊓ F.ker

def killedReading (C : Submodule R X) (T F : X →ₗ[R] Y) (s t : R) : Submodule R Y :=
  ((tie C T F s).map F) ⊓ ((s-t) • (LinearMap.id : Y →ₗ[R] Y)).ker

theorem mem_tie {C : Submodule R X} {T F : X →ₗ[R] Y} {s : R} {x : X} :
    x ∈ tie C T F s ↔ x ∈ C ∧ T x=s • F x := by
  simp [tie,sub_eq_zero]

/-- Keeping both equations imposes exactly one extra condition on the first one's Frobenius reading. -/
theorem common_slope_iff {C : Submodule R X} {T F : X →ₗ[R] Y} {s t : R} {x : X} :
    x ∈ tie C T F s ⊓ tie C T F t ↔ x ∈ tie C T F s ∧ (s-t) • F x=0 := by
  rw [mem_inf]
  apply and_congr_right
  intro hs
  obtain ⟨hc,eq⟩ := mem_tie.1 hs
  rw [mem_tie,eq,sub_smul,sub_eq_zero,and_iff_right hc]

theorem readings_of_common_slopes (C : Submodule R X) (T F : X →ₗ[R] Y) (s t : R) :
    (tie C T F s ⊓ tie C T F t).map F=killedReading C T F s t := by
  ext y
  constructor
  · rintro ⟨x,h,rfl⟩
    obtain ⟨hs,hgap⟩ := common_slope_iff.1 h
    exact ⟨⟨x,hs,rfl⟩,hgap⟩
  · rintro ⟨⟨x,hs,rfl⟩,hgap⟩
    exact ⟨x,common_slope_iff.2 ⟨hs,hgap⟩,rfl⟩

theorem common_zero_kernel (C : Submodule R X) (T F : X →ₗ[R] Y) (s t : R) :
    (tie C T F s ⊓ tie C T F t) ⊓ F.ker=common C T F := by
  ext x
  simp only [common,mem_inf,mem_tie,mem_ker]
  constructor
  · rintro ⟨⟨⟨hx,hs⟩,_⟩,hF⟩
    exact ⟨⟨hx,by simpa [hF] using hs⟩,hF⟩
  · rintro ⟨⟨hx,hT⟩,hF⟩
    exact ⟨⟨⟨hx,by simp [hT,hF]⟩,⟨hx,by simp [hT,hF]⟩⟩,hF⟩

/-- The common-slope quotient by the classes invisible to both measurements is the actual
Frobenius-image torsion killed by the slope difference. There is no finiteness assumption. -/
noncomputable def overlapEquiv (C : Submodule R X) (T F : X →ₗ[R] Y) (s t : R) :
    let I := tie C T F s ⊓ tie C T F t
    (I ⧸ (common C T F).submoduleOf I) ≃ₗ[R] killedReading C T F s t := by
  let I := tie C T F s ⊓ tie C T F t
  let read : I →ₗ[R] killedReading C T F s t :=
    (F.comp I.subtype).codRestrict _ fun x ↦ by
      rw [←readings_of_common_slopes]
      exact ⟨x.val,x.property,rfl⟩
  have onto : Surjective read := by
    intro y
    have mem : y.val ∈ I.map F := (readings_of_common_slopes C T F s t).symm ▸ y.property
    obtain ⟨x,hx,e⟩ := mem
    exact ⟨⟨x,hx⟩,Subtype.ext e⟩
  have kernel : (common C T F).submoduleOf I=read.ker := by
    ext x
    change x.val ∈ common C T F ↔ read x=0
    rw [←common_zero_kernel C T F s t]
    constructor
    · exact fun h ↦ Subtype.ext h.2
    · intro h
      exact ⟨x.property,congrArg Subtype.val h⟩
  exact (Submodule.quotEquivOfEq _ _ kernel).trans (read.quotKerEquivOfSurjective onto)

theorem overlap_length (C : Submodule R X) (T F : X →ₗ[R] Y) (s t : R) :
    length R (killedReading C T F s t)+length R (common C T F)=
      length R ↥(tie C T F s ⊓ tie C T F t) := by
  rw [←readings_of_common_slopes,←common_zero_kernel C T F s t]
  exact New.length_map_add_length_inf_ker _ F

theorem one_tie_length (C : Submodule R X) (T F : X →ₗ[R] Y) (s : R) :
    length R (C.map (T-s • F))+length R (tie C T F s)=length R C :=
  New.length_map_add_length_inf_ker C _

theorem overlap_eq_common_iff (C : Submodule R X) (T F : X →ₗ[R] Y) (s t : R) :
    tie C T F s ⊓ tie C T F t=common C T F ↔
      ∀ y ∈ (tie C T F s).map F, (s-t) • y=0 → y=0 := by
  constructor
  · intro eq y hy killed
    obtain ⟨x,hx,rfl⟩ := hy
    have mem := eq ▸ common_slope_iff.2 ⟨hx,killed⟩
    exact (show x ∈ common C T F from mem).2
  · intro separates
    rw [←common_zero_kernel C T F s t]
    apply le_antisymm _ inf_le_left
    intro x hx
    obtain ⟨hs,hgap⟩ := common_slope_iff.1 hx
    exact ⟨hx,separates (F x) ⟨x,hs,rfl⟩ hgap⟩

end Hearthline.SelmerTies
