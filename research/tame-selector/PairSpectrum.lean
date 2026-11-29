import PairedEquations

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Selection

open Function

private local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

variable {A : Type*} [CommRing A]

def value (ξ : A) := 105+75*ξ

private theorem killed (k : ZMod 289 →+* A) : (289:A)=0 := by
  simpa only [map_ofNat,map_zero] using congrArg k (show (289:ZMod 289)=0 by decide)

private theorem conjugate_product (ξ : A) (cubic : ξ^2+ξ+1=0) (a b : A) :
    (a+b*ξ)*(a+b*ξ^2)=a^2-a*b+b^2 := by
  have cube : ξ^3=1 := by linear_combination (ξ-1)*cubic
  linear_combination (a*b)*cubic+b^2*cube

theorem trace_det (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0) :
    alpha ξ+alpha (ξ^2)=135 ∧ alpha ξ*alpha (ξ^2)-beta ξ*beta (ξ^2)=105 ∧
    value ξ+value (ξ^2)=135 ∧ value ξ*value (ξ^2)=105 := by
  unfold alpha beta value
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination 15*cubic
  · rw [conjugate_product ξ cubic 75 15,conjugate_product ξ cubic 68 247]
    linear_combination (-153)*killed k
  · linear_combination 75*cubic
  · rw [conjugate_product ξ cubic 105 75]
    linear_combination 30*killed k

theorem eigen_gap_unit (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0) :
    IsUnit (value (ξ^2)-value ξ) := by
  have c : IsUnit (75:A) := isUnit_iff_exists_inv.2 ⟨158,by linear_combination 41*killed k⟩
  have d : IsUnit (ξ^2-ξ) := isUnit_iff_exists_inv.2 ⟨96*(ξ^2-ξ),by
    linear_combination (96*ξ^2-288*ξ+288)*cubic-killed k⟩
  convert c.mul d using 1
  unfold value;ring

/-- The two columns give the eigenmode coordinates of the paired Frobenius
reading. They are a basis over every receiving ring, including nonreduced rings. -/
def modes (ξ : A) (p : A×A) : A×A :=
  (beta ξ*(p.1+p.2),(value ξ-alpha ξ)*p.1+(value (ξ^2)-alpha ξ)*p.2)

theorem modes_bijective (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0) : Bijective (modes ξ) := by
  have b : IsUnit (beta ξ) := isUnit_iff_exists_inv.2 ⟨117+134*ξ,Action.other_input_inverse k ξ cubic⟩
  have gap := eigen_gap_unit k ξ cubic
  constructor
  · rintro ⟨x,y⟩ ⟨z,w⟩ eq
    have s : x+y=z+w := b.mul_right_injective (congrArg Prod.fst eq)
    have h : (value ξ-alpha ξ)*x+(value (ξ^2)-alpha ξ)*y=(value ξ-alpha ξ)*z+(value (ξ^2)-alpha ξ)*w :=
      congrArg Prod.snd eq
    have line : (value (ξ^2)-value ξ)*y=(value (ξ^2)-value ξ)*w := by
      linear_combination h-(value ξ-alpha ξ)*s
    have yw := gap.mul_right_injective line
    exact Prod.ext (by linear_combination s-yw) yw
  · rintro ⟨x,y⟩
    obtain ⟨bi,ib⟩ := isUnit_iff_exists_inv.1 b
    obtain ⟨gi,ig⟩ := isUnit_iff_exists_inv.1 gap
    let total := bi*x
    let second := gi*(y-(value ξ-alpha ξ)*total)
    refine ⟨(total-second,second),Prod.ext ?_ ?_⟩
    · change beta ξ*(total-second+second)=x
      rw [sub_add_cancel,show total=bi*x from rfl,←mul_assoc,ib,one_mul]
    · change (value ξ-alpha ξ)*(total-second)+(value (ξ^2)-alpha ξ)*second=y
      have diff : (value (ξ^2)-value ξ)*second=y-(value ξ-alpha ξ)*total := by
        unfold second;rw [←mul_assoc,ig,one_mul]
      linear_combination diff

/-- In mode coordinates the coupled tie reduces to two independent annihilator
conditions, so failure of a scalar to be a unit is tracked at its actual precision. -/
theorem diagonal_iff (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0) (u s a b : A) :
    let p := modes ξ (a,b)
    ((u+s*alpha ξ)*p.1+s*beta ξ*p.2=0 ∧ s*beta (ξ^2)*p.1+(u+s*alpha (ξ^2))*p.2=0) ↔
    (u+s*value ξ)*a=0 ∧ (u+s*value (ξ^2))*b=0 := by
  obtain ⟨trace,det,tr,prod⟩ := trace_det k ξ cubic
  have sum := trace.trans tr.symm
  have product := det.trans prod.symm
  let a' := (u+s*value ξ)*a
  let b' := (u+s*value (ξ^2))*b
  have first : (u+s*alpha ξ)*(modes ξ (a,b)).1+s*beta ξ*(modes ξ (a,b)).2=(modes ξ (a',b')).1 := by
    unfold modes a' b';ring
  have second : s*beta (ξ^2)*(modes ξ (a,b)).1+(u+s*alpha (ξ^2))*(modes ξ (a,b)).2=(modes ξ (a',b')).2 := by
    unfold modes a' b'
    linear_combination s*(a*value ξ+b*value (ξ^2))*sum - s*(a+b)*product
  dsimp only
  rw [first,second]
  constructor
  · rintro ⟨aa,bb⟩
    have eq : modes ξ (a',b')=modes ξ (0,0) := by simpa [modes] using (Prod.ext aa bb : modes ξ (a',b')=(0,0))
    exact Prod.mk.inj ((modes_bijective k ξ cubic).1 eq)
  · rintro ⟨a0,b0⟩
    change a'=0 at a0
    change b'=0 at b0
    simp [a0,b0,modes]

private def red : ZMod 289 →+* ZMod 17 := ZMod.castHom (by decide) _

private theorem unit_of_red {d : ZMod 289} (live : red d≠0) : IsUnit d := by
  have nd : ¬17 ∣ d.val := by
    intro h;apply live
    rw [← ZMod.natCast_zmod_val d,map_natCast]
    exact (CharP.cast_eq_zero_iff (ZMod 17) 17 _).2 h
  have cop := ((show Nat.Prime 17 by decide).coprime_iff_not_dvd.2 nd).symm
  have full : d.val.Coprime 289 := (Nat.coprime_pow_right_iff (by decide : 0<2) d.val 17).2 cop
  simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime d.val 289).2 full

private theorem anisotropic : ∀ a b : ZMod 17, a^2+135*a*b+105*b^2=0 → a=0 ∧ b=0 := by decide

theorem prime_determinant (d n s : ZMod 289) (unit : IsUnit d) :
    IsUnit ((d-s*n)^2+135*(d-s*n)*s+105*s^2) := by
  apply unit_of_red
  intro zero
  simp only [map_add,map_pow,map_mul,map_sub,map_ofNat] at zero
  obtain ⟨a,b⟩ := anisotropic _ _ zero
  rw [b,zero_mul,sub_zero] at a
  exact (unit.map red).ne_zero a

/-- The two eigenvalues differ from every prime-subring Frobenius offset by
a unit in A. Consequently the exceptional finite slopes can actually be selected. -/
theorem offset_units (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0) (n : ZMod 289) :
    IsUnit (value ξ-k n) ∧ IsUnit (value (ξ^2)-k n) := by
  have num : IsUnit (n^2-135*n+105) := by
    apply unit_of_red
    intro zero
    simp only [map_add,map_sub,map_pow,map_mul,map_ofNat] at zero
    have eq : (-red n)^2+135*(-red n)*1+105*1^2=0 := by linear_combination zero
    exact (one_ne_zero : (1:ZMod 17)≠0) (anisotropic _ _ eq).2
  obtain ⟨_,_,trace,prod⟩ := trace_det k ξ cubic
  have eq : (value ξ-k n)*(value (ξ^2)-k n)=k (n^2-135*n+105) := by
    simp only [map_add,map_sub,map_pow,map_mul,map_ofNat]
    linear_combination prod-(k n)*trace
  have un : IsUnit ((value ξ-k n)*(value (ξ^2)-k n)) := eq ▸ num.map k
  exact ⟨isUnit_of_mul_isUnit_left un,isUnit_of_mul_isUnit_right un⟩

end New.Selmer.ClassTransfer.Sextic.Ray.Selection
