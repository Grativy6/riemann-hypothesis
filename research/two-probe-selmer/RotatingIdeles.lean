import EmbeddingAction
import RootDirection

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Action

open Function NumberField Multiplicative New.Selmer.CriticalDepth.Seven
open scoped Classical NumberField

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide

/-- Moving the global root order by d advances the positive input labels and
reverses the index shift on the negative orbit. -/
theorem relabel : ∀ (b : Bool) (j d : Fin 3),
    (assignment true d).trans (assignment b j) = assignment b (indexAt b j d) := by decide

theorem entry_forward (s : Site) (b : Bool) (j : Fin 3) (g : Gal(Ω/E)) (x : (𝔸f F)ˣ) :
    s.entry b j (forward (onField g) x) = s.entry b (indexAt b j (step g)) x := by
  change s.localLog (s.input (s.embedding (assignment b j)) _) = s.localLog (s.input _ _)
  rw [forward,s.input_automorphism,s.embedding_comp,permutation,relabel]

variable {A : Type*} [CommRing A]

/-- Relabelling either orbit produces the same inverse cubic scalar on its
weighted sum. Each of the three input values can be varied independently. -/
theorem rotate_weighted_sum (ξ : A) (cubic : ξ^2+ξ+1=0) (b : Bool) (d : Fin 3) (v : Fin 3 → A) :
    ∑ j, weight ξ b j*v (indexAt b j d) =
      weight ξ false d * ∑ j, weight ξ b j*v j := by
  have cube : ξ^3=1 := by linear_combination (ξ-1)*cubic
  have fourth : ξ^4=ξ := by rw [show 4=3+1 by decide,pow_succ,cube,one_mul]
  cases b <;> fin_cases d <;>
    norm_num [Fin.sum_univ_three,weight,indexAt,show -(1:Fin 3)=2 by decide,show -(2:Fin 3)=1 by decide] <;>
    ring_nf <;> simp only [cube,fourth,show -(1:Fin 3)=2 by decide,show -(2:Fin 3)=1 by decide] <;> ring

theorem forward_site (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0) (s : Site) (a b : A)
    (g : Gal(Ω/E)) (x : (𝔸f F)ˣ) :
    (siteReading k ξ s a b (forward (onField g) x)).toAdd =
      weight ξ false (step g)*(siteReading k ξ s a b x).toAdd := by
  simp only [site_value,entry_forward,Finset.sum_add_distrib,mul_assoc,mul_add]
  rw [rotate_weighted_sum ξ cubic true (step g) (fun j ↦ a*k (s.entry true j x).toAdd),
    rotate_weighted_sum ξ cubic false (step g) (fun j ↦ b*k (s.entry false j x).toAdd)]

theorem forward_pair (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0) (t : Site → Bool → A)
    (g : Gal(Ω/E)) (x : (𝔸f F)ˣ) :
    (productReading (localReadings k ξ t) (forward (onField g) x)).toAdd =
      weight ξ false (step g)*(productReading (localReadings k ξ t) x).toAdd := by
  simp only [product_local,pairReading,MonoidHom.mul_apply,toAdd_mul,forward_site k ξ cubic,mul_add]

end New.Selmer.ClassTransfer.Sextic.Ray.Action
