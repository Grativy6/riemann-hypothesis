import SeventeenDescent

noncomputable section
namespace New.Selmer.ClassTransfer

open Function Subgroup

/-- Cubing is invertible on a commutative group of bounded 17-power exponent, even
when the group has infinitely many elements. -/
theorem cubing_bijective {C : Type*} [CommGroup C] (n : ℕ) (exponent : ∀ x : C, x^(17^n)=1) :
    Bijective (powMonoidHom 3 : C →* C) := by
  constructor
  · intro x y eq
    apply div_eq_one.mp
    apply no_seventeen_class (x/y) _ n (exponent _)
    change x^3=y^3 at eq
    simp [div_pow,eq]
  · intro x
    have cop := ((by decide : Nat.Coprime 3 17).pow_right n).of_dvd_right (orderOf_dvd_of_pow_eq_one (exponent x))
    obtain ⟨k,h⟩ := exists_pow_eq_self_of_coprime cop
    exact ⟨x^k,by change (x^k)^3=x; rw [pow_right_comm];exact h⟩

/-- A reading on V extends uniquely across G while killing P if every cube belongs
to P V, cubes have unique roots in the target, and the reading kills P ∩ V. -/
theorem extend_across_cubes {G C : Type*} [CommGroup G] [CommGroup C] (P V : Subgroup G)
    (covered : ∀ x : G, x^3 ∈ P ⊔ V) (roots : Bijective (powMonoidHom 3 : C →* C))
    (f : V →* C) (compatible : ∀ v : V, v.val ∈ P → f v=1) :
    ∃! θ : G →* C, (∀ p ∈ P, θ p=1) ∧ ∀ v : V, θ v=f v := by
  let q := QuotientGroup.mk' P
  let h := q.comp V.subtype
  have descent : h.rangeRestrict.ker ≤ f.ker := by
    intro v hv
    apply compatible
    apply (QuotientGroup.eq_one_iff v.val).1
    exact congrArg Subtype.val (MonoidHom.mem_ker.1 hv)
  let read := h.rangeRestrict.liftOfSurjective h.rangeRestrict_surjective ⟨f,descent⟩
  have read_apply (v : V) : read (h.rangeRestrict v)=f v :=
    h.rangeRestrict.liftOfRightInverse_comp_apply _ _ ⟨f,descent⟩ v
  have mem (x : G) : q (x^3) ∈ h.range := by
    obtain ⟨p,hp,v,hv,eq⟩ := Subgroup.mem_sup.1 (covered x)
    refine ⟨⟨v,hv⟩,?_⟩
    change q v=q (x^3)
    rw [←eq,map_mul,show q p=1 from (QuotientGroup.eq_one_iff p).2 hp,one_mul]
  let powered := (q.comp (powMonoidHom 3)).codRestrict h.range mem
  let cuber := MulEquiv.ofBijective (powMonoidHom 3 : C →* C) roots
  let θ := cuber.symm.toMonoidHom.comp (read.comp powered)
  have cube_read (x p : G) (v : V) (hp : p ∈ P) (decomp : p*v.val=x^3) :
      (θ x)^3=f v := by
    have eq : powered x=h.rangeRestrict v := by
      apply Subtype.ext
      change q (x^3)=q v.val
      rw [←decomp,map_mul,show q p=1 from (QuotientGroup.eq_one_iff p).2 hp,one_mul]
    calc (θ x)^3 = read (powered x) := cuber.apply_symm_apply _
         _ = f v := eq ▸ read_apply v
  refine ⟨θ,⟨?_,?_⟩,?_⟩
  · intro p hp
    apply roots.1
    simpa using cube_read p (p^3) 1 (P.pow_mem hp 3) (by simp)
  · intro v
    apply roots.1
    exact (cube_read v.val 1 (v^3) P.one_mem (by simp)).trans (map_pow f v 3)
  · rintro η ⟨kill,extendsV⟩
    ext x
    apply roots.1
    obtain ⟨p,hp,v,hv,eq⟩ := Subgroup.mem_sup.1 (covered x)
    change (η x)^3=(θ x)^3
    rw [cube_read x p ⟨v,hv⟩ hp eq,←map_pow,←eq,map_mul,kill p hp,one_mul]
    exact extendsV ⟨v,hv⟩

end New.Selmer.ClassTransfer
