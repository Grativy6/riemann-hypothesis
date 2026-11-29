import PairCharacters
import TauCeti.Algebra.Algebra.Pi

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Site

open Function IsDedekindDomain NumberField Module
open scoped Classical NumberField AdicCompletionExtension

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
variable (s : Site)

private local instance baseAlgebra : Algebra ℚ s.Base :=
  HeightOneSpectrum.instAlgebraAdicCompletion ℤ ℚ s.basePlace

private theorem one_component (e : F →ₐ[ℚ] ℚ_[s.q]) :
    ∃ w : s.Above, ∃ m : LocField w.val →ₐ[s.Base] s.Base,
      s.linearRead e = m.comp (Pi.evalAlgHom s.Base (fun v : s.Above ↦ LocField v.val) w) :=
  AlgHom.exists_eq_comp_piEvalAlgHom (s.linearRead e)

def slot (e : F →ₐ[ℚ] ℚ_[s.q]) : s.Above := (s.one_component e).choose

def localMap (e : F →ₐ[ℚ] ℚ_[s.q]) : LocField (s.slot e).val →ₐ[s.Base] s.Base :=
  (s.one_component e).choose_spec.choose

theorem linear_at (e : F →ₐ[ℚ] ℚ_[s.q]) (x : ∀ w : s.Above, LocField w.val) :
    s.linearRead e x = s.localMap e (x (s.slot e)) :=
  DFunLike.congr_fun (s.one_component e).choose_spec.choose_spec x

/-- This completion has local degree one. The chosen local map inverts the
inclusion of the rational completion, which it already fixes. -/
theorem scalar_back (e : F →ₐ[ℚ] ℚ_[s.q]) (x : LocField (s.slot e).val) :
    algebraMap s.Base _ (s.localMap e x) = x := by
  apply (s.localMap e).injective
  exact ((s.localMap e).commutes _).trans (Algebra.algebraMap_self_apply _)

theorem local_diagonal (e : F →ₐ[ℚ] ℚ_[s.q]) (a : F) :
    algebraMap s.Base (LocField (s.slot e).val) (s.toBase (e a)) =
      algebraMap F (LocField (s.slot e).val) a := by
  rw [← s.linear_diagonal e a,s.linear_at]
  apply s.scalar_back

theorem slot_injective : Injective s.slot := by
  intro e f eq
  ext a
  apply s.toBase.injective
  apply (algebraMap s.Base (LocField (s.slot f).val)).injective
  have he := s.local_diagonal e a
  rw [eq] at he
  exact he.trans (s.local_diagonal f a).symm

def component (x : Bool × Fin 3) : s.Above := s.slot (s.embedding (assignment x.1 x.2))

theorem component_injective : Injective s.component := by
  intro x y eq
  have same := s.slot_injective eq
  have sameOrder : assignment x.1 x.2 = assignment y.1 y.2 := by
    apply Equiv.ext
    intro j
    apply s.lift_injective
    rw [← s.embedding_spec,← s.embedding_spec,same]
  exact (by decide : Injective (fun z : Bool × Fin 3 ↦ assignment z.1 z.2)) sameOrder

/-- The six orderings give every place above the original rational prime once.
The sum of all local degrees is six and every place contributes at least one. -/
theorem component_bijective : Bijective s.component := by
  let : Fintype s.Above := Fintype.ofFinite _
  have sum := s.basePlace.sum_finrank_adicCompletion_of_finite (K:=ℚ) (B:=𝓞 F) (L:=F)
  rw [degree_over_rational] at sum
  have bound : Fintype.card s.Above ≤ 6 := calc
    _ = ∑ _ : s.Above, (1:ℕ) := by simp
    _ ≤ ∑ w : s.Above, finrank s.Base (LocField w.val) :=
      Finset.sum_le_sum fun w _ ↦ Module.finrank_pos
    _ = _ := sum
  apply (Nat.bijective_iff_injective_and_card _).2
  refine ⟨s.component_injective,le_antisymm (Nat.card_le_card_of_injective _ s.component_injective) ?_⟩
  simpa [Nat.card_eq_fintype_card] using bound

/-- Only the component at the place belonging to the embedding is needed. -/
theorem same_input_at (e : F →ₐ[ℚ] ℚ_[s.q]) {x y : (𝔸f F)ˣ}
    (same : ideleAt (s.slot e).val x = ideleAt (s.slot e).val y) :
    s.input e x = s.input e y := by
  apply Units.ext
  change s.toBase.symm (s.linearRead e _) = s.toBase.symm (s.linearRead e _)
  apply congrArg s.toBase.symm
  rw [s.linear_at,s.linear_at]
  exact congrArg (s.localMap e) (congrArg Units.val same)

end New.Selmer.ClassTransfer.Sextic.Ray.Site
