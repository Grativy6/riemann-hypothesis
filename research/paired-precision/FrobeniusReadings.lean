import New.Congruences.Selmer.AuxiliaryPrimes

noncomputable section
namespace Hearthline.SelmerReadings

open New NumberField Multiplicative
open scoped Classical

variable {E : Type} [Field E] [EmbeddedNumberField E] {n : ℕ} [NeZero n]
  {A : ClosurePlace} {q : ℕ} {χ ψ : Gal(Ω/E) →* Multiplicative (ZMod n)}
  {f τ : Gal(Ω/E)}

/-- The unramified reading is fixed on a Frobenius coset. If inertia contains a generator for
the other character, every value of that character occurs on the same coset. -/
theorem attainable_pair (hf : IsFrob A q f)
    (unram : ∀ h ∈ inertiaGroup Gal(Ω/E) A, χ h = 1)
    (hτ : τ ∈ inertiaGroup Gal(Ω/E) A) (unit : ψ τ = ofAdd 1) (a b : Multiplicative (ZMod n)) :
    (∃ g : Gal(Ω/E), IsFrob A q g ∧ χ g = a ∧ ψ g = b) ↔ χ f = a := by
  constructor
  · rintro ⟨g, hg, ha, _⟩
    have inert : f⁻¹ * g ∈ inertiaGroup Gal(Ω/E) A :=
      (hf.mul_iff (q' := 1) (τ := f⁻¹ * g)).1 (by simpa using hg)
    have equal := unram _ inert
    rw [map_mul, map_inv, inv_mul_eq_one] at equal
    exact equal.trans ha
  · intro ha
    let delta := (ψ f)⁻¹ * b
    let j := delta.toAdd.val
    refine ⟨f * τ ^ j, ?_, ?_, ?_⟩
    · simpa using hf.mul_iff.2 (pow_mem hτ j)
    · simp [map_mul, map_pow, unram _ hτ, ha]
    · have digit : (ofAdd (1 : ZMod n)) ^ j = delta := by
        simp [j, ← ofAdd_nsmul]
      rw [map_mul, map_pow, unit, digit]
      simp [delta]

variable [IsCMField E]

/-- At a later auxiliary prime away from the first prime and its conjugate, the first
character supplies the sole obstruction to prescribing both readings of its Frobenius. -/
theorem at_later_prime {S₀ S₁ : Set (FinPlace E)} {P Q : FinPlace E}
    {l₀ l₁ : New.Selmer.AuxPrimeData E n}
    (h₀ : IsFromU1 S₀ {P} l₀.character) (h₁ : IsAuxPrimeDataAt S₁ Q l₁)
    (apart : Q ∉ ({P} : Set (FinPlace E)).conjClosure) (a b : Multiplicative (ZMod n)) :
    (∃ g : Gal(Ω/E), IsFrob l₁.place Q.q g ∧ l₀.character g = a ∧ l₁.character g = b) ↔
      l₀.character l₁.frob = a := by
  apply attainable_pair h₁.isFrob _ h₁.tame_gen.1 h₁.tame_gen.2.1
  exact fun g hg ↦ h₀.eq_one_of_mem_inertiaAbove g ⟨Q, apart, _, h₁.isPlaceOver, hg⟩

/-- With two distinct marked primes, fix the records, all zero slopes, and the first Frobenius.
The later Frobenius is the only field varied. -/
def twoRecords {ι O : Type} [Zero O] (P : FinPlace E) (l₀ l₁ : New.Selmer.AuxPrimeData E n)
    (g : Gal(Ω/E)) (v : FinPlace E) : New.Selmer.AuxPrimeData E n × (ι → O) :=
  if v = P then (l₀, 0) else ({l₁ with frob := g}, 0)

open New.Selmer in
/-- At two fixed, disjoint auxiliary primes with zero slopes, complete admissibility reduces
to one cross-prime value once the two local records, first neighbourhood and prime norms are given. -/
theorem exists_tied_pair_iff {ι O : Type} [CommRing O] {ℓ N : ℕ} [NeZero (ℓ^N)]
    {S : Finset (FinPlace E)} {U : ι → Gal(Ω/E) → Prop} {W : Set (Gal(Ω/E))}
    {P Q : FinPlace E} (ne : Q ≠ P) {l₀ l₁ : AuxPrimeData E (ℓ^N)}
    (places : IsAuxiliary S {P,Q})
    (norms : ∀ v : FinPlace E, v ∈ S ∨ v = Q → v ∉ placesDividing E P.q)
    (h₀ : IsAuxPrimeDataAt (placesDividing E ℓ) P l₀)
    (h₁ : IsAuxPrimeDataAt (placesDividing E ℓ) Q l₁) (inside : l₀.frob ∈ W) :
    (∃ g : Gal(Ω/E), IsTiedPrimes ℓ S U W N P {P,Q} (twoRecords (O := O) P l₀ l₁ g)) ↔
      l₀.character l₁.frob = ofAdd 1 := by
  classical
  have pJ : P ∈ ({P,Q} : Finset (FinPlace E)) := by simp
  have qJ : Q ∈ ({P,Q} : Finset (FinPlace E)) := by simp
  have nc : star Q ≠ P := fun h ↦ (places Q qJ).2.2.1 (h ▸ pJ)
  have apart : Q ∉ ({P} : Set (FinPlace E)).conjClosure := by
    simp [Set.conjClosure, ne, nc]
  have criterion := at_later_prime h₀.toIsFromU1 h₁ apart (ofAdd 1) 1
  constructor
  · rintro ⟨g, hg⟩
    apply criterion.mp
    refine ⟨g, ?_, ?_, ?_⟩
    · simpa [twoRecords, ne] using (hg.isAuxPrimeDataAt Q qJ).isFrob
    · simpa [twoRecords, ne] using hg.char_frob_eq_ite Q qJ ne P pJ
    · simpa [twoRecords, ne] using hg.char_frob_eq_ite Q qJ ne Q qJ
  · intro cross
    obtain ⟨g, frob, firstRead, selfRead⟩ := criterion.mpr cross
    refine ⟨g, places, pJ, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | h
      · simpa [twoRecords] using h₀
      · obtain rfl := Finset.mem_singleton.1 h
        simpa [twoRecords, ne] using
          (show IsAuxPrimeDataAt (placesDividing E ℓ) _ {l₁ with frob := g} from {h₁ with isFrob := frob})
    · intro v hv nv w hw
      obtain rfl := Finset.mem_singleton.1 ((Finset.mem_insert.1 hv).resolve_left nv)
      rcases Finset.mem_insert.1 hw with rfl | h
      · simpa [twoRecords, ne] using firstRead
      · obtain rfl := Finset.mem_singleton.1 h
        simpa [twoRecords, ne] using selfRead
    · simpa [twoRecords] using inside
    · simp [twoRecords]
    · intro v hv
      apply norms v
      exact hv.imp_right fun h ↦ Finset.mem_singleton.1 ((Finset.mem_insert.1 h.1).resolve_left h.2)
    · intro v _ i h
      by_cases atFirst : v = P <;> simp [twoRecords, atFirst] at h

end Hearthline.SelmerReadings
