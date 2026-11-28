import HonestPolynomial

noncomputable section

namespace New.Selmer.LengthAudit

open Filter Finset
open scoped Classical NNReal ENNReal

private local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
private local instance : ThePrime 17 := ⟨⟩

/-- The three possible normalized lengths in the explicit level-289 example. -/
def rootLength (x y : intQpBar 17) : ℝ≥0∞ :=
  if x=1 ∧ y=1 then 4 else if x^17=1 ∧ y^17=1 then 1/8 else 1/136

private theorem primitive_value {h : ℕ} {u : intQpBar 17} (hu : IsPrimitiveRoot u (17^(h+1)))
    (i j : ℕ) (active : ¬17∣i ∨ ¬17∣j) :
    ellVal (readout (u^i-1) (u^j-1)).val = 2 * (Nat.totient (17^(h+1)) : ℝ≥0∞)⁻¹ := by
  obtain ⟨O, f,hf⟩ := (CoeffRing.eventually_exists_toIntQpBar_eq (fun _ : Unit ↦ u)).exists
  let v := f ()
  have inj : Function.Injective O.toIntQpBar := fun _ _ eq ↦
    Subtype.ext (congrArg (fun x : intQpBar 17 ↦ (x : PadicAlgCl 17)) eq)
  have he : O.toIntQpBar v = u := hf ()
  have mappedPrim : IsPrimitiveRoot (O.toIntQpBar v) (17^(h+1)) := he.symm ▸ hu
  have hv := mappedPrim.of_map_of_injective inj
  have val := readout_at_primitive O hv i j active
  rw [CoeffRing.normLength_addVal] at val
  have mapped : O.toIntQpBar (readout (v^i-1) (v^j-1)) = readout (u^i-1) (u^j-1) := by
    simp only [readout,FrobeniusRows.quadratic,map_add,map_pow,map_sub,map_mul,map_ofNat,map_one,he]
  rw [← mapped]
  exact val

/-- All bounded-order inputs have the three displayed values, including the origin. -/
theorem readout_all_roots (x y : intQpBar 17) (hx : x^289=1) (hy : y^289=1) :
    ellVal (readout (x-1) (y-1)).val = rootLength x y := by
  by_cases zero : x=1 ∧ y=1
  · obtain ⟨rfl,rfl⟩ := zero
    simp only [rootLength,readout,FrobeniusRows.quadratic,sub_self,zero_pow (by decide : 2 ≠ 0),
      mul_zero,add_zero,ite_true,and_self]
    change ellVal ((17 : PadicAlgCl 17)^4) = 4
    rw [ellVal_pow,show ellVal (17 : PadicAlgCl 17)=1 from ellVal_ell]
    norm_num
  by_cases small : x^17=1 ∧ y^17=1
  · obtain ⟨u,hu⟩ := exists_isPrimitiveRoot_pow (ℓ := 17) 1
    obtain ⟨i,-,ei⟩ := hu.eq_pow_of_pow_eq_one (by simpa using small.1)
    obtain ⟨j,-,ej⟩ := hu.eq_pow_of_pow_eq_one (by simpa using small.2)
    have active : ¬17∣i ∨ ¬17∣j := by
      by_contra! both
      obtain ⟨c,rfl⟩ := both.1
      obtain ⟨d,rfl⟩ := both.2
      apply zero
      simpa [pow_mul, show u^17=1 by simpa using hu.pow_eq_one] using And.intro ei.symm ej.symm
    rw [rootLength,ite_eq_right zero,ite_eq_left small,← ei,← ej,primitive_value (h := 0) hu i j active]
    rw [show Nat.totient (17^(0+1)) = 16 by decide]
    apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (by norm_num) (by norm_num)) (by norm_num)).1
    norm_num [ENNReal.toReal_mul,ENNReal.toReal_div]
  · obtain ⟨u,hu⟩ := exists_isPrimitiveRoot_pow (ℓ := 17) 2
    obtain ⟨i,-,ei⟩ := hu.eq_pow_of_pow_eq_one (by simpa using hx)
    obtain ⟨j,-,ej⟩ := hu.eq_pow_of_pow_eq_one (by simpa using hy)
    have active : ¬17∣i ∨ ¬17∣j := by
      by_contra! both
      obtain ⟨c,rfl⟩ := both.1
      obtain ⟨d,rfl⟩ := both.2
      have killing (t : ℕ) : (u^(17*t))^17=1 := by
        calc
          _ = (u^(17^2))^t := by rw [← pow_mul,← pow_mul];congr 1;ring
          _ = 1 := by rw [hu.pow_eq_one,one_pow]
      exact small ⟨ei ▸ killing c,ej ▸ killing d⟩
    rw [rootLength,ite_eq_right zero,ite_eq_right small,← ei,← ej,primitive_value (h := 1) hu i j active]
    have phi : Nat.totient (17^(1+1))=272 := by rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 17)];decide
    rw [phi]
    apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (by norm_num) (by norm_num)) (by norm_num)).1
    norm_num [ENNReal.toReal_mul,ENNReal.toReal_div]

end New.Selmer.LengthAudit
