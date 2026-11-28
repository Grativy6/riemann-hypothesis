import ActualBoard

noncomputable section
open scoped Classical
open New New.Selmer IsDiscreteValuationRing IsLocalRing Polynomial
open Hearthline.SharpAtPoints Hearthline.CyclicDatum Hearthline.FiniteBoard Hearthline.MarkedTwist

namespace Hearthline.RootPoints

private theorem second_order {R : Type} [CommRing R] (n : ℕ) (z : R) :
    ∃ w : R, (1+z)^n = 1+(n:R)*z+(n.choose 2:R)*z^2+z^3*w := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨w,eq⟩ := ih
    refine ⟨w*(1+z)+(n.choose 2:R),?_⟩
    have binom : (n+1).choose 2 = n+n.choose 2 := by
      simpa only [Nat.choose_one_right] using Nat.choose_succ_succ' n 1
    rw [pow_succ,eq,binom,Nat.cast_add,Nat.cast_succ]
    push_cast
    ring

/-- For x divisible by 17, raising 1+x to the seventeenth power multiplies the
difference from 1 by 17 times a unit. A pencil proof to second order suffices. -/
theorem lift_one_step {R : Type} [CommRing R] [DVR R] (hn : ¬IsUnit (17:R))
    {x : R} (hx : (17:R) ∣ x) :
    ∃ u : Rˣ, (1+x)^17 - 1 = x*17*(u:R) := by
  obtain ⟨y,rfl⟩ := hx
  obtain ⟨w,exp⟩ := second_order 17 ((17:R)*y)
  have binom : ((17:ℕ).choose 2 : R) = (17:R)*8 := by norm_num [Nat.choose_two_right]
  rw [binom] at exp
  have zero : residue R (17 : R) = 0 := (residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 hn)
  have unit : IsUnit (1+(17:R)*(8*y+y^2*w)) := (residue_ne_zero_iff_isUnit _).1 (by simp [zero])
  obtain ⟨u,hu⟩ := unit
  refine ⟨u,?_⟩
  rw [hu,exp]
  push_cast
  ring

theorem no_deep_prime_power_root {R : Type} [CommRing R] [DVR R] [CharZero R] (hn : ¬IsUnit (17:R))
    (k : ℕ) {x : R} (hx : (17:R) ∣ x) (root : (1+x)^(17^k) = 1) : x = 0 := by
  induction k generalizing x with
  | zero => simpa using root
  | succ k ih =>
    obtain ⟨u,hu⟩ := lift_one_step hn hx
    let z := (1+x)^17-1
    have multiple : (17:R) ∣ z := ⟨x*(u:R),by rw [show z = _ from hu];ring⟩
    have root' : (1+z)^(17^k) = 1 := by
      rw [show 1+z=(1+x)^17 by dsimp [z];ring,← pow_mul,Nat.mul_comm,← pow_succ,root]
    have vanish : x*17*(u:R)=0 := hu.symm.trans (ih multiple root')
    exact (mul_eq_zero.1 ((mul_eq_zero.1 vanish).resolve_right u.ne_zero)).resolve_right (by norm_num)

/-- In every mixed-characteristic coefficient DVR at 17, all the genuine 17-power
root points share X+289, regardless of the ramification of the coefficient ring. -/
theorem sharp_on_roots {R : Type} [CommRing R] [DVR R] [CharZero R] (hn : ¬IsUnit (17:R)) :
    sharpOn (289:R) {x : R | ∃ k : ℕ, (1+x)^(17^k) = 1} (X+C 289) := by
  have ha : (289:R) ≠ 0 := by norm_num
  have bound := shifted_linear (a := (289:R)) (S := {x : R | ∃ k : ℕ, (1+x)^(17^k) = 1}) (-1) <| by
    rintro y ⟨k,hy⟩
    have divides : (17:R) ∣ 289*y := ⟨17*y,by ring⟩
    have zero := no_deep_prime_power_root hn k divides hy
    have : y = 0 := (mul_eq_zero.1 zero).resolve_left ha
    simp [this]
  simpa using bound

/-- On reduction modulo 289, every point divisible by 17 already gives a genuine
character. Its seventeenth power is 1 in the quotient. -/
theorem reduced_seventeenth {R : Type} [CommRing R] {t : R} (ht : (17:R) ∣ t) :
    (1 + (Ideal.Quotient.mk (Ideal.span {(289:R)})) t)^17 = 1 := by
  obtain ⟨y,rfl⟩ := ht
  have zero : (289 : QuotSpan (289:R)) = 0 := by
    exact (map_ofNat (Ideal.Quotient.mk (Ideal.span {(289:R)})) 289).symm.trans
      ((Ideal.Quotient.eq_zero_iff_dvd (289:R) 289).2 dvd_rfl)
  let Y := Ideal.Quotient.mk (Ideal.span {(289:R)}) y
  have p2 : (17 : QuotSpan (289:R))^2 = 0 := by convert zero using 1; norm_num
  obtain ⟨w,eq⟩ := second_order 17 ((17 : QuotSpan (289:R))*Y)
  have lin : (17 : QuotSpan (289:R))*(17*Y) = 0 := by rw [← mul_assoc,← pow_two,p2,zero_mul]
  have sq : ((17 : QuotSpan (289:R))*Y)^2 = 0 := by rw [mul_pow,p2,zero_mul]
  have cube : ((17 : QuotSpan (289:R))*Y)^3 = 0 := by rw [pow_succ,sq,zero_mul]
  rw [map_mul,map_ofNat]
  change (1+17*Y)^17 = 1
  rw [eq,sq,cube]
  simp only [Nat.cast_ofNat,lin,mul_zero,zero_mul,add_zero]

theorem actual_reduced_character {R : Type} [CommRing R] (d : Datum) {t : R} (h : (17:R) ∣ t) :
    ∃ χ : G →* QuotSpan (289:R), ∀ g,
      χ g = (1 + (Ideal.Quotient.mk (Ideal.span {(289:R)})) t)^(weight d g) := by
  let y : Unit → QuotSpan (289:R) := fun _ ↦ 1+Ideal.Quotient.mk _ t
  have exp (j : Unit) : y j^289 = 1 := by
    change (1+Ideal.Quotient.mk _ t)^289 = 1
    rw [show 289 = 17*17 from rfl,pow_mul,reduced_seventeenth h,one_pow]
  exact ⟨pointChar (fun _ : Unit ↦ d.char) y exp,fun g ↦ by simp [pointChar,y,weight]⟩

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

theorem board_characters (d : Datum) (t : D) (h : t ∈ board) :
    ∃ χ : G →* QuotSpan (289:D), ∀ g, χ g = (1+Ideal.Quotient.mk _ t)^(weight d g) := by
  apply actual_reduced_character
  rcases Finset.mem_insert.1 h with rfl | h
  · exact dvd_rfl
  · obtain ⟨k,_,rfl⟩ := Finset.mem_image.1 h
    exact ⟨(17:D)*(k:D),by unfold level;ring⟩

end Hearthline.RootPoints
