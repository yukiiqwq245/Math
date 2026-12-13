import Schrijver.Sealed

/-! # Charges from full vertices that become open after deletion -/
noncomputable section
namespace Schrijver.Cutset
open Real Finset Port Loop Exterior Subdivision
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S U R B W : Finset V}
  {X Y : Row V} {i j : V} {d : ℕ} {D K H T J : Finset (V × V)}
  {m : Sys V} {p q κ : V × V → V × V} {σ : Equiv.Perm (V × V)}

open Scalar
variable {r : ℕ → ℝ}

theorem sealed_price (h : Division G U R) (he : EvenDegrees G) (hp : Above G r)
    (hd : Even d) (ht : ∀ i ∈ R, size G (U ∪ R) i ≤ d)
    (hi : i ∈ sealed G U R) :
    beta d ≤ term r (deg G i) (size G (U ∪ R) i) - term r (deg G i) (size G R i) := by
  have hf := h.sealed_full hi
  have hv := h.smaller (mem_sdiff.mp hi).1
  have hh := ht i (h.outside (mem_sdiff.mp hi).1).1
  unfold Full at hf
  rw [hf] at hv hh ⊢
  have hi' : 2 ≤ deg G i := by obtain ⟨k,hk⟩ := he i; omega
  have h1 := charge_le (hp i) (show 1 ≤ deg G i by omega) le_rfl
  rw [charge,if_pos rfl] at h1
  exact (beta_mono hi' hh (he i) hd).trans (h1.trans (sub_le_sub_left
    (term_mono (he i) (hp i) (by omega : size G R i ≤ deg G i-1) (by omega)) _))

theorem exterior_budget (h : Division G U R) (he : EvenDegrees G) (hp : Above G r)
    (hd : Even d) (ht : ∀ i ∈ R, size G (U ∪ R) i ≤ d) :
    fullValue G U + (sealed G U R).card * beta d ≤
      budget G r (U ∪ R) - budget G r R := by
  have h1 (i) (hi : i ∈ U) : potential (deg G i) ≤ term r (deg G i) (size G (U ∪ R) i) := by
    have hf : size G (U ∪ R) i = deg G i := by
      apply congrArg card
      ext j
      simp only [mem_near,mem_nbr,mem_union_left R hi,true_and]
      exact ⟨And.right,fun e => ⟨h.filled i hi j (mem_nbr.mpr e),e⟩⟩
    rw [term,if_pos hf]
    exact hp i
  have h2 : sealed G U R ⊆ R := fun i hi => (h.outside (mem_sdiff.mp hi).1).1
  rw [budget,budget,sum_union h.sep,add_sub_assoc,← sum_sub_distrib]
  refine add_le_add (sum_le_sum h1) ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum (fun i hi => sealed_price h he hp hd ht hi)).trans ?_
  apply sum_le_sum_of_subset_of_nonneg h2
  intro i _ _
  apply sub_nonneg.mpr
  apply term_mono (he i) (hp i) _ (size_le _ _ _)
  apply card_le_card
  intro j hj
  obtain ⟨h1,h2,h3⟩ := mem_near.mp hj
  exact mem_near.mpr ⟨mem_union_right _ h1,mem_union_right _ h2,h3⟩

end Schrijver.Cutset
