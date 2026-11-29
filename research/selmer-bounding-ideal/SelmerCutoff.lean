import PointLayer
import ThreePointBound

noncomputable section

namespace New.Selmer.CriticalDepth

open Finset Module Submodule IsDiscreteValuationRing IsLocalRing
open New.Selmer.LengthAudit

variable {A E n : Type} [CommRing A] [DVR A] [Field E] [EmbeddedNumberField E] [Fintype n] [DecidableEq n]
  (ρ : Gal(Ω/E) → Matrix n n A) (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n A))

/-- Once every divisible cocycle is killed by a, it comes uniquely from the quotient A/a.
The coefficient function ρ can be the evaluation of a nonmultiplicative weight. -/
def equiv_at_stop {a : A} (ha : a≠0) (stop : torsionBy A (selmerModule ρ S L (DivisibleQuot A)) a=⊤) :
    selmerModule ρ S L (QuotSpan a) ≃ₗ[A] selmerModule ρ S L (DivisibleQuot A) := by
  let f := selmerModuleMapOfInjective ρ S L (divQuot_injective ha)
  apply LinearEquiv.ofBijective f
  refine ⟨selmerModuleMapOfInjective_injective ρ S L _,fun y ↦ ?_⟩
  have top : f.range=⊤ :=
    (range_selmerModuleMapOfInjective ρ S L (divQuot_injective ha) (fun _ hh ↦ exists_divQuot_eq ha hh)).trans stop
  exact eq_top_iff'.1 top y

/-- If the four measured local equations determine the residual readings, the next
coefficient quotient contributes nothing further and the full module has stopped. -/
theorem stop_from_four_readings {π : A} (hπ : Irreducible π) (h : ℕ) [CharP (ResidueField A) 17]
    (ξ i j s : ResidueField A) (root : ξ^2+ξ+1=0) (active : i≠0 ∨ j≠0 ∨ s≠0)
    (test : ∀ c ∈ selmerModule ρ S L (QuotSpan (π^(h+1))),
      ∃ u w f g : Fin 2 → ResidueField A,
        (zRead u=0 → wRead ξ u=0 → ∀ x a, firstReading hπ h (c x a)=0) ∧
        zRead w=2*zRead u ∧ wRead ξ w=10*zRead u-wRead ξ u ∧
        zRead f=15*zRead u+6*wRead ξ u ∧ wRead ξ f=2*zRead u+wRead ξ u ∧
        zRead g=3*zRead u+2*wRead ξ u ∧ wRead ξ g=13*zRead u+3*wRead ξ u ∧
        (9*i+14*j-2*s)*u 0=i*f 0 ∧ (-(9*i+14*j)-2*s)*u 1=(-i)*f 1 ∧
        (6*i+9*j-5*s)*w 0=j*g 0 ∧ (-(6*i+9*j)-5*s)*w 1=(-j)*g 1) :
    torsionBy A (selmerModule ρ S L (DivisibleQuot A)) (π^h)=⊤ := by
  apply torsion_top_of_next_quotient ρ S L hπ
  intro c hc
  obtain ⟨u,w,f,g,detect,z₂,w₂,fz,fw,gz,gw,pl,pr,ql,qr⟩ := test c hc
  obtain ⟨zeroZ,zeroW⟩ := four_readings_zero ξ root u w f g i j s active z₂ w₂ fz fw gz gw pl pr ql qr
  exact funext₂ fun x a ↦ (kill_iff_first_zero hπ h _).2 (detect zeroZ zeroW x a)

/-- The last live depth h and the requested precision N truncate independently.
If the earlier levels are two copies of their coefficient quotient, every length is 2 min(h,N). -/
theorem finite_length_from_stop {π : A} (hπ : Irreducible π) (h N : ℕ)
    (stop : torsionBy A (selmerModule ρ S L (DivisibleQuot A)) (π^h)=⊤)
    (lower : ∀ r≤h, length A (selmerModule ρ S L (QuotSpan (π^r)))=2*(r:ℕ∞)) :
    length A (selmerModule ρ S L (QuotSpan (π^N)))=2*(min h N : ℕ) := by
  rcases le_total h N with less | less
  · have later : torsionBy A (selmerModule ρ S L (DivisibleQuot A)) (π^N)=⊤ := by
      apply eq_top_iff'.2
      intro z
      have hz := (mem_torsionBy_iff _ _).1 (eq_top_iff'.1 stop z)
      obtain ⟨k,hk⟩ := pow_dvd_pow π less
      apply (mem_torsionBy_iff _ _).2
      rw [hk,mul_comm,mul_smul,hz,smul_zero]
    rw [min_eq_left less]
    exact ((equiv_at_stop ρ S L (pow_ne_zero N hπ.ne_zero) later).length_eq.trans
      (equiv_at_stop ρ S L (pow_ne_zero h hπ.ne_zero) stop).length_eq.symm).trans (lower h le_rfl)
  · simpa [min_eq_right less] using lower N less

end New.Selmer.CriticalDepth
