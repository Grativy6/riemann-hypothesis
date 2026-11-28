import New.Congruences.FirstOrder.RibetLemma

noncomputable section

namespace New.Selmer.LengthAudit.RibetBoundary

open Matrix Module Submodule Finsupp Finset
open Matrix.Module
open scoped Classical Matrix

abbrev G := Multiplicative ℤ

def shear (A : Type) [CommRing A] (_ : Unit) : G →* Matrix (Fin 2) (Fin 2) A where
  toFun g := !![1, (g.toAdd : A); 0, 1]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' u v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,add_comm]

variable (A B : Type) [CommRing A] [AddCommGroup B] [Module A B]

abbrev space := ribetCocyclesVanishingOn (shear A) (1 : G →* Matrix Unit Unit A) B ∅ 1

private theorem member (b : B) : (fun (g : G) (_ : Unit) ↦ g.toAdd • b) ∈ space A B := by
  refine (mem_ribetCocyclesVanishingOn _).2 ⟨(mem_ribetCocyclesIn_iff _).2 ⟨?_,?_⟩,by simp,by ext; simp⟩
  · apply mem_obeying_cocycleRelations.2
    intro g h
    ext i
    simp [add_smul]
  · intro θ hθ
    have row := congrArg (fun m : Unit → Matrix (Fin 2) (Fin 2) A ↦ m () 0 1) hθ
    have weight : ∑ g ∈ θ.support, θ g * (g.toAdd : A) = 0 := by
      simpa [Finsupp.linearCombination_apply,Finsupp.sum,shear,Finset.sum_apply] using row
    funext i
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply]
    change ∑ g ∈ θ.support, θ g • (g.toAdd • b) = 0
    simp only [← Int.cast_smul_eq_zsmul A,← mul_smul,← Finset.sum_smul,weight,zero_smul]

/-- A genuine family of Ribet cocycles can encode an arbitrary element of its coefficients.
Send n to the upper triangular shear of amount n. A cocycle on the trivial line is
determined by its value at one additive generator. -/
def evaluateGenerator : space A B ≃ₗ[A] B := by
  let ev : space A B →ₗ[A] B := ((LinearMap.proj ()).comp (LinearMap.proj (Multiplicative.ofAdd (1 : ℤ)))).comp (space A B).subtype
  apply LinearEquiv.ofBijective ev
  constructor
  · apply LinearMap.ker_eq_bot.1
    apply LinearMap.ker_eq_bot'.2
    intro v hv
    obtain ⟨hc,_,hzero⟩ := (mem_ribetCocyclesVanishingOn _).1 v.property
    have co := mem_obeying_cocycleRelations.1 ((mem_ribetCocyclesIn_iff _).1 hc).1
    let f : ℤ →+ B := {
      toFun := fun n ↦ v.val (Multiplicative.ofAdd n) ()
      map_zero' := congrFun hzero ()
      map_add' := fun a b ↦ by simpa using congrFun (co (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)) () }
    have gone : f 1 = 0 := hv
    apply Subtype.ext
    funext g i
    cases i
    change f g.toAdd = 0
    calc _ = f (g.toAdd • (1 : ℤ)) := by simp
      _ = g.toAdd • f 1 := f.map_zsmul _ _
      _ = 0 := by simp [gone]
  · intro b
    exact ⟨⟨_,member A B b⟩,by simp [ev]⟩

variable {A} [DVR A]

theorem finite_length (a : A) : length A (space A (QuotSpan a)) = IsDiscreteValuationRing.addVal A a :=
  (evaluateGenerator A (QuotSpan a)).length_eq.trans length_quot_span_eq_addVal

/-- At exact equality with the valuation, the next level gives a strictly larger lower
bound on the full length. This is a boundary example inside the Ribet definitions. -/
theorem finite_at_threshold_larger_above {π : A} (hπ : Irreducible π) (d : ℕ) :
    length A (space A (QuotSpan (π^d))) = d ∧
      (d : ℕ∞) < length A (space A (DivisibleQuot A)) := by
  have value (n : ℕ) : IsDiscreteValuationRing.addVal A (π^n) = n := by
    rw [IsDiscreteValuationRing.addVal_pow,IsDiscreteValuationRing.addVal_uniformizer hπ,nsmul_one]
  refine ⟨(finite_length _).trans (value d),?_⟩
  rw [(evaluateGenerator A (DivisibleQuot A)).length_eq]
  have lower := length_le_of_injective _ (divQuot_injective (pow_ne_zero (d+1) hπ.ne_zero))
  change length A (QuotSpan (π^(d+1))) ≤ length A (DivisibleQuot A) at lower
  rw [length_quot_span_eq_addVal,value] at lower
  exact (show (d : ℕ∞) < (d+1 : ℕ) by exact_mod_cast Nat.lt_succ_self d).trans_le lower

end New.Selmer.LengthAudit.RibetBoundary
