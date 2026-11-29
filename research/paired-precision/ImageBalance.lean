import SharedTies

noncomputable section
namespace Hearthline.TiltingImage

open New Function Submodule LinearMap Module

variable {R X Y : Type*} [CommRing R] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y]

def oldSide (C : Submodule R X) (T F : X →ₗ[R] Y) := (C ⊓ T.ker) ⊓ (C.map T).comap F
def imageTarget (C : Submodule R X) (T F : X →ₗ[R] Y) := C.map T ⊔ (C ⊓ T.ker).map F

/-- The correct target on the old side charges the Frobenius values of the classes with
tame reading zero, after passing to the quotient by the tame image. -/
theorem old_balance (C : Submodule R X) (T F : X →ₗ[R] Y) :
    length R (imageTarget C T F)+length R (oldSide C T F)=length R C := by
  let A := C.map T
  let K := C ⊓ T.ker
  let B := K.map F
  let Q := A.mkQ
  have image : (A ⊔ B).map Q=K.map (Q.comp F) := by
    rw [Submodule.map_sup,show A.map Q=⊥ from by simp [Q],bot_sup_eq,Submodule.map_comp]
  have kernel : (A ⊔ B) ⊓ Q.ker=A := by simp [Q]
  have h : K ⊓ (Q.comp F).ker=oldSide C T F := by
    ext x
    change (x∈K ∧ Submodule.Quotient.mk (p:=A) (F x)=0) ↔ x∈K ∧ F x∈A
    rw [Submodule.Quotient.mk_eq_zero]
  have sub := length_map_add_length_inf_ker K (Q.comp F)
  have sup := length_map_add_length_inf_ker (A⊔B) Q
  rw [image,kernel] at sup
  rw [h] at sub
  change length R ↥(A⊔B)+_ = _
  calc _ = (length R (K.map (Q.comp F))+length R (oldSide C T F))+length R A := by
             rw [←sup];ac_rfl
       _ = _ := by rw [sub,add_comm];exact length_map_add_length_inf_ker C T

theorem bad_iff (C : Submodule R X) (T F : X →ₗ[R] Y) (u : R) (finite : length R C≠⊤) :
    length R (oldSide C T F)<length R ↥(C ⊓ (u • T-F).ker) ↔
      length R (C.map (u • T-F))<length R (imageTarget C T F) := by
  have one := old_balance C T F
  have two := length_map_add_length_inf_ker C (u • T-F)
  have h₁ := WithTop.add_ne_top.1 (one ▸ finite)
  have h₂ := WithTop.add_ne_top.1 (two ▸ finite)
  obtain ⟨a,ha⟩ := ENat.ne_top_iff_exists.1 h₁.1
  obtain ⟨b,hb⟩ := ENat.ne_top_iff_exists.1 h₁.2
  obtain ⟨c,hc⟩ := ENat.ne_top_iff_exists.1 h₂.1
  obtain ⟨d,hd⟩ := ENat.ne_top_iff_exists.1 h₂.2
  have eq := one.trans two.symm
  rw [←ha,←hb,←hc,←hd] at eq
  have counts : a+b=c+d := by exact_mod_cast eq
  rw [←ha,←hb,←hc,←hd]
  exact_mod_cast (show b<d ↔ c<a by omega)

/-- When tame evaluation has a section, split off an arbitrary tame reading first.
The other classes contribute exactly their Frobenius image on ker T. -/
theorem image_with_section (C : Submodule R X) (T F : X →ₗ[R] Y) (σ : Y →ₗ[R] X)
    (within : ∀ y, σ y ∈ C) (returns : ∀ y, T (σ y)=y) (u : R) :
    C.map (u • T-F)=(u • LinearMap.id-F.comp σ).range ⊔ (C ⊓ T.ker).map F := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    have hK : σ (T x)-x ∈ C ⊓ T.ker := ⟨C.sub_mem (within _) hx,
      by change T (σ (T x)-x)=0;rw [map_sub,returns,sub_self]⟩
    apply Submodule.mem_sup.2
    refine ⟨(u • (LinearMap.id : Y →ₗ[R] Y)-F.comp σ) (T x),⟨T x,rfl⟩,F (σ (T x)-x),⟨_,hK,rfl⟩,?_⟩
    simp
  · apply sup_le
    · rintro _ ⟨y,rfl⟩
      exact ⟨σ y,within y,by simp [returns]⟩
    · rintro _ ⟨x,⟨hx,hzero⟩,rfl⟩
      exact ⟨-x,C.neg_mem hx,by simp [show T x=0 from hzero]⟩

theorem bad_with_section_iff (C : Submodule R X) (T F : X →ₗ[R] Y) (σ : Y →ₗ[R] X)
    (within : ∀ y, σ y ∈ C) (returns : ∀ y, T (σ y)=y) (u : R)
    (finite : length R C≠⊤) [IsArtinian R Y] [IsNoetherian R Y] :
    length R (oldSide C T F)<length R ↥(C ⊓ (u • T-F).ker) ↔
      (u • LinearMap.id-F.comp σ).range ⊔ (C ⊓ T.ker).map F≠⊤ := by
  have onto : C.map T=⊤ := top_unique fun y _ ↦ ⟨σ y,within y,returns y⟩
  rw [bad_iff C T F u finite,image_with_section C T F σ within returns, imageTarget,onto,top_sup_eq]
  let A := (u • LinearMap.id-F.comp σ).range ⊔ (C ⊓ T.ker).map F
  change length R A<length R ↥(⊤ : Submodule R Y) ↔ A≠⊤
  constructor
  · intro h same
    rw [same] at h
    exact lt_irrefl _ h
  · intro h
    simpa only [Module.length_top] using Submodule.length_lt h

end Hearthline.TiltingImage
