import CubicRemainders
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma

namespace New.Selmer.DatumAudit.CubicNumerals

open Polynomial Row

def cubicInteger : Cubic ℤ := ⟨1,0,-5,-5⟩

theorem cubic_discriminant : cubicInteger.discr = -175 := by norm_num [cubicInteger,Cubic.discr]

theorem cubic_irreducible : Irreducible (cubicInteger.toPoly.map (Int.castRingHom ℚ)) := by
  have monic : cubicInteger.toPoly.Monic := cubicInteger.monic_of_a_eq_one rfl
  have irr : Irreducible (cubicInteger.toPoly.map (Int.castRingHom (ZMod 2))) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · have deg : (cubicInteger.toPoly.map (Int.castRingHom (ZMod 2))).natDegree = 3 := by
        rw [monic.natDegree_map, Cubic.natDegree_of_a_ne_zero (P := cubicInteger) (by decide)]
      simp [deg]
    · intro x
      change (cubicInteger.toPoly.map (Int.castRingHom (ZMod 2))).eval x ≠ 0
      simp [Cubic.toPoly, cubicInteger, Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_X]
      fin_cases x <;> decide
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast monic.isPrimitive).1
    (Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) cubicInteger.toPoly monic irr)

theorem small_norm_obstructions :
    (∀ x : ZMod 2, Row.cubic x ≠ 0) ∧ (∀ x : ZMod 11, Row.cubic x ≠ 0) ∧
    (∀ x : ZMod 3, x^2 + 7 ≠ 0) ∧ (∀ x : ZMod 5, x^2 + 7 ≠ 0) ∧
    (∀ x : ZMod 13, x^2 + 7 ≠ 0) ∧ (∀ x : ZMod 17, x^2 + 7 ≠ 0) := by decide

namespace oldFirst

theorem prime : Nat.Prime 2869771 := by norm_num
private local instance : Fact (Nat.Prime 2869771) := ⟨prime⟩

private def trace : List (Bool × Row (ZMod 2869771)) := [
  (true, ⟨0, 1, 0⟩),
  (false, ⟨0, 0, 1⟩),
  (true, ⟨25, 25, 5⟩),
  (false, ⟨1875, 2625, 1000⟩),
  (true, ⟨719308, 1787223, 916956⟩),
  (true, ⟨2208714, 1109146, 1657207⟩),
  (true, ⟨1372329, 2554796, 2058165⟩),
  (true, ⟨2179216, 273659, 1180846⟩),
  (false, ⟨2169942, 2602430, 1999654⟩),
  (false, ⟨282629, 82823, 1148419⟩),
  (true, ⟨2000552, 2114309, 1834657⟩),
  (false, ⟨2113067, 494601, 2324610⟩),
  (true, ⟨884, 345669, 526616⟩),
  (false, ⟨1641318, 1107389, 19676⟩),
  (false, ⟨1491614, 2848769, 562866⟩),
  (false, ⟨316576, 481447, 2118688⟩),
  (false, ⟨2077538, 1234997, 2051753⟩),
  (false, ⟨2867910, 1808278, 228498⟩),
  (true, ⟨371332, 962148, 1421008⟩),
  (false, ⟨443833, 1807475, 2211685⟩),
  (true, ⟨489645, 233921, 1574969⟩),
  (true, ⟨0, 1, 0⟩)]

private def kBits := [false, true, false, true, false, false, true, true, false, true, true, false, false, true]

theorem seventeen_power : (17 : ZMod 2869771) ^ 9930 = 1 := by
  have h := binary_spec (1 : ZMod 2869771) 17 (· * ·) id rfl (fun _ _ ↦ rfl) kBits
  rw [show value kBits = 9930 by decide, show binary (1 : ZMod 2869771) 17 (· * ·) kBits = 1 by decide] at h
  exact h.symm

theorem frobenius {K : Type*} [CommRing K] (e : ZMod 2869771 →+* K) {x : K} (hx : Row.cubic x = 0) :
    x ^ 2869771 = x := by
  let first : Row (ZMod 2869771) := ⟨1,0,0⟩
  have valid : traceOK first trace = true := by decide
  have h := trace_sound e hx trace first 0 (by simp [first,evaluate]) valid
  rw [show traceExponent 0 trace = 2869771 by decide,
    show traceEnd first trace = ⟨0,1,0⟩ by decide] at h
  simpa [evaluate] using h

end oldFirst

namespace oldSecond

theorem prime : Nat.Prime 12622943 := by norm_num
private local instance : Fact (Nat.Prime 12622943) := ⟨prime⟩

private def trace : List (Bool × Row (ZMod 12622943)) := [
  (true, ⟨0, 1, 0⟩),
  (true, ⟨5, 5, 0⟩),
  (false, ⟨25, 50, 25⟩),
  (false, ⟨13125, 18125, 6875⟩),
  (false, ⟨4589759, 1646960, 558863⟩),
  (false, ⟨4855306, 10558187, 3331992⟩),
  (false, ⟨2615408, 4478351, 3613875⟩),
  (false, ⟨9719606, 7196963, 3786650⟩),
  (true, ⟨8119049, 1273669, 3411293⟩),
  (false, ⟨12085173, 12027619, 179003⟩),
  (false, ⟨11222996, 2243000, 9134813⟩),
  (true, ⟨10191768, 10444531, 6916820⟩),
  (true, ⟨2305807, 11706475, 6397007⟩),
  (true, ⟨7149800, 11868324, 12488734⟩),
  (false, ⟨5506114, 9071013, 5956193⟩),
  (false, ⟨10948665, 7067013, 9913532⟩),
  (false, ⟨7759467, 9314819, 12399461⟩),
  (true, ⟨11451128, 2803423, 6135372⟩),
  (false, ⟨7907271, 9686135, 395981⟩),
  (true, ⟨3206028, 4765103, 8877749⟩),
  (true, ⟨162089, 1665718, 5480452⟩),
  (true, ⟨1368041, 9995799, 11016186⟩),
  (true, ⟨12622942, 0, 0⟩),
  (true, ⟨0, 1, 0⟩)]

private def kBits := [false, true, true, true, true, false, false, true, false, true, false, true, false, true, false, true]

theorem seventeen_power : (17 : ZMod 12622943) ^ 43678 = 1 := by
  have h := binary_spec (1 : ZMod 12622943) 17 (· * ·) id rfl (fun _ _ ↦ rfl) kBits
  rw [show value kBits = 43678 by decide, show binary (1 : ZMod 12622943) 17 (· * ·) kBits = 1 by decide] at h
  exact h.symm

theorem frobenius {K : Type*} [CommRing K] (e : ZMod 12622943 →+* K) {x : K} (hx : Row.cubic x = 0) :
    x ^ 12622943 = x := by
  let first : Row (ZMod 12622943) := ⟨1,0,0⟩
  have valid : traceOK first trace = true := by decide
  have h := trace_sound e hx trace first 0 (by simp [first,evaluate]) valid
  rw [show traceExponent 0 trace = 12622943 by decide,
    show traceEnd first trace = ⟨0,1,0⟩ by decide] at h
  simpa [evaluate] using h

end oldSecond

namespace newFirst

theorem prime : Nat.Prime 13387637 := by norm_num
private local instance : Fact (Nat.Prime 13387637) := ⟨prime⟩

private def trace : List (Bool × Row (ZMod 13387637)) := [
  (true, ⟨0, 1, 0⟩),
  (true, ⟨5, 5, 0⟩),
  (false, ⟨25, 50, 25⟩),
  (false, ⟨13125, 18125, 6875⟩),
  (true, ⟨4799414, 4069267, 3608123⟩),
  (true, ⟨2631970, 13154321, 3401084⟩),
  (false, ⟨1675738, 8851537, 12326219⟩),
  (false, ⟨6315471, 6093204, 5143741⟩),
  (false, ⟨9429470, 5697968, 10054457⟩),
  (true, ⟨7808632, 5885898, 7360547⟩),
  (false, ⟨11373548, 987360, 6138722⟩),
  (false, ⟨10847403, 3001061, 11041752⟩),
  (false, ⟨7654621, 7611881, 9559474⟩),
  (true, ⟨3143481, 11301391, 13310822⟩),
  (true, ⟨4027388, 4569953, 5706891⟩),
  (true, ⟨5839310, 10909387, 5012306⟩),
  (false, ⟨3919923, 9069446, 7340089⟩),
  (true, ⟨9940386, 2777253, 12332534⟩),
  (true, ⟨2022822, 12417057, 12569905⟩),
  (true, ⟨13318129, 1152742, 2347477⟩),
  (false, ⟨1402169, 1764018, 9351310⟩),
  (true, ⟨1344843, 7776833, 10647845⟩),
  (false, ⟨503457, 932123, 10982156⟩),
  (true, ⟨12167421, 789666, 8398647⟩)]

private def kBits := [false, false, true, false, true, true, true, true, false, false, true, false, true, true, false, true]

theorem seventeen_power : (17 : ZMod 13387637) ^ 46324 = 1 := by
  have h := binary_spec (1 : ZMod 13387637) 17 (· * ·) id rfl (fun _ _ ↦ rfl) kBits
  rw [show value kBits = 46324 by decide, show binary (1 : ZMod 13387637) 17 (· * ·) kBits = 1 by decide] at h
  exact h.symm

theorem frobenius {K : Type*} [CommRing K] (e : ZMod 13387637 →+* K) {x : K} (hx : Row.cubic x = 0) :
    x ^ 13387637 = e (12167421 : ZMod 13387637) + e (789666 : ZMod 13387637)*x + e (8398647 : ZMod 13387637)*x^2 := by
  let first : Row (ZMod 13387637) := ⟨1,0,0⟩
  have valid : traceOK first trace = true := by decide
  have h := trace_sound e hx trace first 0 (by simp [first,evaluate]) valid
  rw [show traceExponent 0 trace = 13387637 by decide,
    show traceEnd first trace = ⟨12167421,789666,8398647⟩ by decide] at h
  simpa [evaluate] using h

theorem no_root (x : ZMod 13387637) : Row.cubic x ≠ 0 := by
  intro hx
  have fr := frobenius (RingHom.id (ZMod 13387637)) hx
  simp only [RingHom.id_apply] at fr
  have gap : 12167421 + 789666*x + 8398647*x^2 - x = 0 := by rw [← fr,ZMod.pow_card,sub_self]
  have cert : (10396339 + 4386990*x) * Row.cubic x + (138462 + 1912520*x + 11167470*x^2) * (12167421 + 789666*x + 8398647*x^2 - x) =
      1 + (13387637 : ZMod 13387637) * (125838 + 1746365*x + 10349282*x^2 + 1858517*x^3 + 7005840*x^4) := by unfold Row.cubic; ring
  rw [hx,gap,mul_zero,mul_zero,zero_add,show (13387637 : ZMod 13387637) = 0 by decide,zero_mul,add_zero] at cert
  exact zero_ne_one cert

end newFirst

namespace newSecond

theorem prime : Nat.Prime 21868631 := by norm_num
private local instance : Fact (Nat.Prime 21868631) := ⟨prime⟩

private def trace : List (Bool × Row (ZMod 21868631)) := [
  (true, ⟨0, 1, 0⟩),
  (false, ⟨0, 0, 1⟩),
  (true, ⟨25, 25, 5⟩),
  (false, ⟨1875, 2625, 1000⟩),
  (false, ⟨7896994, 19225119, 15640625⟩),
  (true, ⟨17200021, 6980994, 5184676⟩),
  (true, ⟨17558648, 1205847, 16368304⟩),
  (false, ⟨12544693, 11714698, 15038118⟩),
  (true, ⟨21385284, 11091896, 15755067⟩),
  (true, ⟨12951508, 17984354, 11360962⟩),
  (false, ⟨923194, 15612127, 2103428⟩),
  (true, ⟨15097289, 6777642, 10072353⟩),
  (true, ⟨2186437, 15837962, 6979408⟩),
  (false, ⟨1651443, 9247793, 10606753⟩),
  (false, ⟨21514028, 12675302, 13605103⟩),
  (false, ⟨13960398, 6524250, 940857⟩),
  (false, ⟨12891432, 7284213, 16717271⟩),
  (false, ⟨17173013, 12261798, 17324524⟩),
  (true, ⟨5743764, 15352694, 4101878⟩),
  (false, ⟨2528195, 15064491, 13023456⟩),
  (true, ⟨18825090, 6837263, 17969996⟩),
  (false, ⟨12950146, 7405801, 7061947⟩),
  (true, ⟨11688166, 12244878, 16135131⟩),
  (true, ⟨15156326, 7374419, 3004623⟩),
  (true, ⟨18493050, 8321872, 16320716⟩)]

private def kBits := [false, true, true, false, true, false, false, true, true, true, true, false, false, true, false, false, true]

theorem seventeen_power : (17 : ZMod 21868631) ^ 75670 = 1 := by
  have h := binary_spec (1 : ZMod 21868631) 17 (· * ·) id rfl (fun _ _ ↦ rfl) kBits
  rw [show value kBits = 75670 by decide, show binary (1 : ZMod 21868631) 17 (· * ·) kBits = 1 by decide] at h
  exact h.symm

theorem frobenius {K : Type*} [CommRing K] (e : ZMod 21868631 →+* K) {x : K} (hx : Row.cubic x = 0) :
    x ^ 21868631 = e (18493050 : ZMod 21868631) + e (8321872 : ZMod 21868631)*x + e (16320716 : ZMod 21868631)*x^2 := by
  let first : Row (ZMod 21868631) := ⟨1,0,0⟩
  have valid : traceOK first trace = true := by decide
  have h := trace_sound e hx trace first 0 (by simp [first,evaluate]) valid
  rw [show traceExponent 0 trace = 21868631 by decide,
    show traceEnd first trace = ⟨18493050,8321872,16320716⟩ by decide] at h
  simpa [evaluate] using h

theorem no_root (x : ZMod 21868631) : Row.cubic x ≠ 0 := by
  intro hx
  have fr := frobenius (RingHom.id (ZMod 21868631)) hx
  simp only [RingHom.id_apply] at fr
  have gap : 18493050 + 8321872*x + 16320716*x^2 - x = 0 := by rw [← fr,ZMod.pow_card,sub_self]
  have cert : (6004991 + 18479085*x) * Row.cubic x + (19319062 + 12496361*x + 18814567*x^2) * (18493050 + 8321872*x + 16320716*x^2 - x) =
      1 + (21868631 : ZMod 21868631) * (16337024 + 17919112*x + 35083708*x^2 + 16485804*x^3 + 14041447*x^4) := by unfold Row.cubic; ring
  rw [hx,gap,mul_zero,mul_zero,zero_add,show (21868631 : ZMod 21868631) = 0 by decide,zero_mul,add_zero] at cert
  exact zero_ne_one cert

end newSecond

end New.Selmer.DatumAudit.CubicNumerals
