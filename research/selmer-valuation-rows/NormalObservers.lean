import ArithmeticGap
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

noncomputable section
open New New.Selmer Matrix.Module Hearthline.ValuationRows
namespace Hearthline.NormalObservers

variable {R : Type*} [CommRing R]

theorem quotient_kill (a c b : R) :
    c • (Ideal.Quotient.mk (Ideal.span {a}) b) = 0 ↔ a ∣ c*b := by
  change (Ideal.Quotient.mk (Ideal.span {a}) c) * (Ideal.Quotient.mk _ b) = 0 ↔ _
  rw [← map_mul]
  exact Ideal.Quotient.eq_zero_iff_dvd _ _

/-- In a normal domain, testing a principal quotient (rather than an arbitrary module)
already makes the mixed row redundant. This uses both square rows and the same lifted value b. -/
theorem principal_mixed [IsDomain R] [IsIntegrallyClosed R] (a x y : R) (v : QuotSpan a)
    (hx : (x*x) • v = 0) (hy : (y*y) • v = 0) : (x*y) • v = 0 := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
  apply (quotient_kill a _ b).2
  apply (IsIntegrallyClosed.pow_dvd_pow_iff (n := 2) (by decide)).1
  have both := mul_dvd_mul ((quotient_kill a _ b).1 hx) ((quotient_kill a _ b).1 hy)
  convert both using 1 <;> ring

theorem normal_selmer {E O : Type} [Field E] [EmbeddedNumberField E] [CommRing O]
    [IsDomain O] [IsIntegrallyClosed O] (a x y : O) (g : Gal(Ω/E))
    (ρ : Gal(Ω/E) → Matrix Unit Unit O) (S : Set (FinPlace E)) :
    selmerModule ρ S (middle g x y) (QuotSpan a) = selmerModule ρ S (ends g x y) (QuotSpan a) := by
  ext z
  simp only [mem_selmerModule_iff, middle_test]
  constructor
  · rintro ⟨c,u,⟨_,e⟩,f⟩
    exact ⟨c,u,e,f⟩
  · rintro ⟨c,u,e,f⟩
    have two := (ends_test _ _ _ _).1 e
    exact ⟨c,u,⟨principal_mixed a x y _ two.1 two.2,e⟩,f⟩

theorem normal_oneSystem (g : ArithmeticGap.G) {ι : Type} [Fintype ι] {q : ℕ}
    (h : ι → ArithmeticGap.G →* Multiplicative (ZMod q)) (ρ : ArithmeticGap.G → Matrix Unit Unit ThickPoint.Poly)
    (O : Type) [CommRing O] [IsDomain O] [IsIntegrallyClosed O] (ev : ThickPoint.Poly →+* O)
    (z : ι → O) :
    selmerAtPoint 17 1 h ρ ArithmeticGap.places (ArithmeticGap.augmented g) ev z =
      selmerAtPoint 17 1 h ρ ArithmeticGap.places (ArithmeticGap.original g) ev z := by
  unfold selmerAtPoint ArithmeticGap.augmented ArithmeticGap.original
  rw [map_middle, map_ends]
  exact normal_selmer _ _ _ _ _ _

end Hearthline.NormalObservers
