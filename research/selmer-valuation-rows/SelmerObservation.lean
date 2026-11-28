import ValuationRows
import CyclicCharacter

noncomputable section
open Module New New.Selmer Ideal LinearMap Hearthline.ValuationRows

namespace Hearthline.SelmerObservation

variable {E R : Type} [Field E] [EmbeddedNumberField E] [CommRing R]
  {m : ℕ} {S : Set (FinPlace E)} {σ : Gal(Ω/E)}

/-- A one-dimensional set of the project's actual finite-support relations, all measured
at the prescribed Galois element. -/
def equations (σ : Gal(Ω/E)) (T : Set R) : Set (Gal(Ω/E) →₀ Matrix Unit Unit R) := row σ '' T

theorem test_equations (T : Set R) {B : Type} [AddCommGroup B] [Module R B]
    (z : Gal(Ω/E) → Unit → B) :
    z ∈ obeying (equations σ T) B ↔ ∀ r ∈ T, r • z σ () = 0 := by
  simp only [equations, mem_obeying, Set.forall_mem_image, row_test]

def residues {B : Type} [AddCommGroup B] (m : ℕ) (b : B) (hb : m • b = 0) : ZMod m →+ B :=
  ZMod.lift m ⟨zmultiplesHom B b, by simpa using hb⟩

theorem residues_one {B : Type} [AddCommGroup B] (b : B) (hb : m • b = 0) :
    residues m b hb 1 = b := by
  simpa [residues] using ZMod.lift_coe (n := m)
    (f := ⟨zmultiplesHom B b, by simpa using hb⟩) (1 : ℤ)

abbrev family (S : Set (FinPlace E)) (σ : Gal(Ω/E)) (T : Set R) (B : Type)
    [AddCommGroup B] [Module R B] :=
  selmerModule (fun _ : Gal(Ω/E) ↦ (1 : Matrix Unit Unit R)) S (equations σ T) B

/-- A locally constant unramified cyclic reading with u(σ)=1 supplies a common section
of evaluation. The possible values at σ are exactly the vectors killed by the chosen scalars. -/
theorem possible_values (u : Gal(Ω/E) → ZMod m) (lc : IsLocallyConstant u)
    (add : ∀ g h, u (g*h) = u g + u h) (unr : ∀ g ∈ inertiaAbove Sᶜ, u g = 0)
    (at_one : u σ = 1) (T : Set R) {B : Type} [AddCommGroup B] [Module R B]
    (hm : ∀ b : B, m • b = 0) (b : B) :
    (∃ z ∈ family S σ T B, z σ () = b) ↔ ∀ r ∈ T, r • b = 0 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (test_equations T z).1 (mem_selmerModule_iff.1 hz).2.2.1
  · intro h
    let f := residues m b (hm b)
    let z (g : Gal(Ω/E)) (_ : Unit) := f (u g)
    have hit : z σ () = b := by simpa only [z, f, at_one] using residues_one b (hm b)
    refine ⟨z, mem_selmerModule_iff.2 ⟨?_, ?_, (test_equations T z).2 (by rwa [hit]), ?_⟩, hit⟩
    · intro g h
      funext i
      simp [z, add g h]
    · intro g hg
      funext i
      simp [z, unr g hg]
    · exact lc.comp (fun t _ ↦ f t)

private theorem ideal_annihilates {B : Type} [AddCommGroup B] [Module R B]
    {T : Set R} (b : B) (hm : m • b = 0) (h : ∀ r ∈ T, r • b = 0) :
    ∀ r ∈ Ideal.span (insert (m : R) T), r • b = 0 := by
  let K : Ideal R := (LinearMap.toSpanSingleton R B b).ker
  have incl : Ideal.span (insert (m:R) T) ≤ K := by
    apply Ideal.span_le.2
    rintro x (rfl | hx)
    · exact (Nat.cast_smul_eq_nsmul R m b).trans hm
    · exact h x hx
  exact fun _ hr ↦ incl hr

/-- Exactly when the observed row can be added for every coefficient module killed by m.
For necessity the single test module is R/(m,T), evaluated at the class of one. -/
theorem redundant_for_all_iff (u : Gal(Ω/E) → ZMod m) (lc : IsLocallyConstant u)
    (add : ∀ g h, u (g*h) = u g + u h) (unr : ∀ g ∈ inertiaAbove Sᶜ, u g = 0)
    (at_one : u σ = 1) (T : Set R) (r : R) :
    (∀ (B : Type) [AddCommGroup B] [Module R B], (∀ b : B, m • b = 0) →
      family S σ (insert r T) B = family S σ T B) ↔ r ∈ Ideal.span (insert (m:R) T) := by
  constructor
  · intro equal
    let I := Ideal.span (insert (m:R) T)
    let B := R ⧸ I
    have hzero (s : R) (hs : s ∈ I) : (Ideal.Quotient.mk I) s = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hs
    have mzero : (m : B) = 0 := by
      exact_mod_cast hzero (m:R) (Ideal.subset_span (Set.mem_insert _ _))
    have hm (b : B) : m • b = 0 := by rw [nsmul_eq_mul, mzero, zero_mul]
    have before : ∀ s ∈ T, s • (1:B) = 0 := fun s hs ↦ by
      change (Ideal.Quotient.mk I) s * 1 = 0
      rw [mul_one]
      exact hzero s (Ideal.subset_span (Set.mem_insert_of_mem _ hs))
    obtain ⟨z, hz, one⟩ := (possible_values u lc add unr at_one T hm (1:B)).2 before
    have after := equal B hm ▸ hz
    have dead := (test_equations (insert r T) z).1 (mem_selmerModule_iff.1 after).2.2.1 r (Set.mem_insert _ _)
    rw [one, Algebra.smul_def, mul_one] at dead
    exact Ideal.Quotient.eq_zero_iff_mem.1 dead
  · intro owned B _ _ hm
    apply le_antisymm
    · intro z hz
      obtain ⟨c, q, e, l⟩ := mem_selmerModule_iff.1 hz
      exact mem_selmerModule_iff.2 ⟨c,q,(test_equations T z).2 (fun s hs ↦ (test_equations _ z).1 e _ (Set.mem_insert_of_mem _ hs)),l⟩
    · intro z hz
      obtain ⟨c, q, e, l⟩ := mem_selmerModule_iff.1 hz
      have all := (test_equations T z).1 e
      refine mem_selmerModule_iff.2 ⟨c,q,(test_equations _ z).2 ?_,l⟩
      rintro s (rfl | hs)
      · exact ideal_annihilates (z σ ()) (hm _) all _ owned
      · exact all s hs

end Hearthline.SelmerObservation
