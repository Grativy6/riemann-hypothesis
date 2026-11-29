import SexticNorms
import Mathlib.GroupTheory.PGroup
import Lib.ClassField.Global.ExistenceTheorem

noncomputable section

namespace New.Selmer.ClassTransfer.Sextic

open NumberField Module Subgroup OddPart
open New.Selmer.CriticalDepth.Seven
open scoped Classical NumberField

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem class_number_power_three : ∃ n : ℕ, classNumber F=3^n := by
  have group : IsPGroup 3 (ClassGroup (𝓞 F)) := fun a ↦ ⟨1,by simpa using class_cube a⟩
  simpa [NumberField.classNumber,Nat.card_eq_fintype_card] using group.exists_card_eq

theorem prime_to_seventeen : Nat.Coprime 17 (classNumber F) := by
  obtain ⟨n,h⟩ := class_number_power_three
  rw [h]
  exact (by decide : Nat.Coprime 17 3).pow_right n

/-- The actual kernel on the three roots acts as the absolute Galois group of the
named field, with its inherited topology. -/
scoped instance kernelGalois : IsProGalois character.ker F Ω := by
  let : IsClosed (character.ker : Set Gal(Ω/E)) := (locally_constant.isClopen_fiber 1).1
  apply IsProGalois.of_fixingSubgroup_eq (K:=E)
  rw [kernel_fixing]
  change _root_.fixingSubgroup _ (Set.range (fun x:F ↦ x.val))=_root_.fixingSubgroup _ (F:Set Ω)
  congr 1
  ext y
  exact ⟨fun ⟨x,eq⟩ ↦ eq ▸ x.property,fun hy ↦ ⟨⟨y,hy⟩,rfl⟩⟩

/-- An everywhere unramified, locally constant additive character of the named
kernel with 17-power torsion values vanishes. Only its 17-part matters. -/
theorem unramified_character_zero {B : Type*} [AddCommGroup B] {x : character.ker → B}
    (n : ℕ) (unr : IsUnramifiedTorsionHom (∅ : Set (FinPlace F)) (17^n) x) : x=0 := by
  let : IsTotallyComplex F := isTotallyComplex_of_algebra E F
  have empty : idelesPowAt (∅ : Set (FinPlace F)) (17^n)=⊤ := by simp [idelesPowAt]
  obtain ⟨ι,_,p,m,_,divs,tests⟩ := exists_detecting_points_hom character.ker
    (∅ : Set (FinPlace F)) (17^n) (by simp)
  rw [empty,Subgroup.index_top,mul_one] at divs
  apply (tests unr).2
  intro i
  have hm := (Finset.dvd_prod_of_mem m (Finset.mem_univ i)).trans divs
  have cop : Nat.Coprime (17^n) (m i) := (prime_to_seventeen.pow_left n).of_dvd_right hm
  exact (nsmul_eq_zero_iff_of_coprime cop).1 ⟨unr.nsmul_eq_zero _,(tests unr).1 i⟩

/-- All the remaining freedom is seen on inertia at the allowed places. A
nonempty global kernel cannot survive after these restrictions vanish. -/
theorem inertia_detects {B : Type*} [AddCommGroup B] {x : character.ker → B}
    (S : Set (FinPlace F)) (n : ℕ) (hx : IsUnramifiedTorsionHom S (17^n) x)
    (onS : ∀ v ∈ S, ∀ g ∈ inertiaGroup character.ker (placeOver v), x g=0) : x=0 := by
  apply unramified_character_zero n
  refine { hx with unramified := ?_ }
  intro v _ g hg
  by_cases h : v ∈ S
  · exact onS v h g hg
  · exact hx.unramified v h g hg

end New.Selmer.ClassTransfer.Sextic
