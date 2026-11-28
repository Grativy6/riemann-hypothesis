import RootTorsion

noncomputable section

namespace New.Selmer.DatumAudit

open Finset MvPolynomial
open scoped Classical

variable {G σ R : Type} [Group G] [Fintype σ] [CommRing R] {q : ℕ} [NeZero q]

def rootIdeal (q : ℕ) (x : σ → R) : Ideal R := Ideal.span (Set.range fun i ↦ (1 + x i)^q - 1)

def defectIdeal (w : G → R) : Ideal R :=
  Ideal.span (Set.range fun a : G × G ↦ w a.1 * w a.2 - w (a.1 * a.2))

omit [Fintype σ] [NeZero q] in
theorem roots_in_quotient (x : σ → R) (i : σ) :
    (Ideal.Quotient.mk (rootIdeal q x) (1+x i)) ^ q = 1 := by
  have h : (1+x i)^q - 1 ∈ rootIdeal q x := Ideal.subset_span ⟨i,rfl⟩
  simpa [map_sub, map_pow, sub_eq_zero] using (Ideal.Quotient.eq_zero_iff_mem.2 h)

/-- The quotient by the root equations has an honest group character, whose values
are exactly the images of the evaluated weight. -/
theorem projected_weight (lam : σ → G →* Multiplicative (ZMod q)) (x : σ → R) (g : G) :
    Ideal.Quotient.mk (rootIdeal q x) (eval x (universalChar lam g)) =
      pointChar lam (fun i ↦ Ideal.Quotient.mk (rootIdeal q x) (1+x i)) (roots_in_quotient x) g := by
  simp [eval_universalChar, pointChar_apply]

/-- With independent cyclic coordinates the ideal of multiplication defects is exactly
the ideal of the separate root equations. The modulus one is excluded. -/
theorem defectIdeal_eq (lam : σ → G →* Multiplicative (ZMod q)) (x : σ → R) (hq : 1 < q)
    (hind : ∀ i, ∃ g, ∀ j, (lam j g).toAdd = if j=i then 1 else 0) :
    defectIdeal (fun g ↦ eval x (universalChar lam g)) = rootIdeal q x := by
  let w (g : G) := eval x (universalChar lam g)
  change defectIdeal w = _
  apply le_antisymm
  · refine Ideal.span_le.2 ?_
    rintro _ ⟨⟨a,b⟩,rfl⟩
    apply Ideal.Quotient.eq_zero_iff_mem.1
    simp only [w,map_sub,map_mul,projected_weight,sub_self]
  · refine Ideal.span_le.2 ?_
    rintro _ ⟨i,rfl⟩
    change (1+x i)^q - 1 ∈ defectIdeal w
    obtain ⟨g,hg⟩ := hind i
    have first : w g = 1+x i := by
      simpa [w, Nat.mod_eq_of_lt hq] using weight_at_basis_power lam x i hg 1
    have low : q-1 < q := by omega
    have prev : w (g^(q-1)) = (1+x i)^(q-1) := by
      simpa [w, Nat.mod_eq_of_lt low] using weight_at_basis_power lam x i hg (q-1)
    have last : w (g^q) = 1 := by simpa [w] using weight_at_basis_power lam x i hg q
    have hit : w (g^(q-1)) * w g - w (g^(q-1)*g) ∈ defectIdeal w := Ideal.subset_span ⟨(g^(q-1),g),rfl⟩
    simpa only [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q), last, prev, first] using hit

end New.Selmer.DatumAudit
