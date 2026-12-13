import Schrijver.MatchingCount

/-! # Counting free ends paired with ordinary ends -/
noncomputable section
namespace Schrijver.Port
open Real Finset
open scoped Classical

variable {V : Type} [Fintype V] {S F A : Finset V} {x y : V}

def freeOut (F : Finset V) (p : V → V) := F.filter fun x => p x ∉ F

def traffic (F : Finset V) (p : V → V) := ((freeOut F p).card:ℝ)

omit [Fintype V] in
theorem traffic_nn (F : Finset V) (p : V → V) : 0 ≤ traffic F p := by
  unfold traffic; positivity

omit [Fintype V] in
theorem traffic_le (F : Finset V) (p : V → V) : traffic F p ≤ F.card := by
  unfold traffic freeOut
  exact_mod_cast (card_le_card (filter_subset (fun x => p x ∉ F) F))

theorem uniform_pair (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    ((S.card:ℝ)-1) * ∑ p ∈ all S, (if p x = y then (1:ℝ) else 0) = (all S).card := by
  have hs : ({x,y} : Finset V) ⊆ S := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl <;> assumption
  have h0 := card_le_card hs
  rw [card_pair hne] at h0
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,mate_card hx hy hne,all_card,all_card,
    card_sdiff_of_subset hs,card_pair hne]
  generalize S.card = n at h0 ⊢
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
  rw [count_step,Nat.add_sub_cancel]
  push_cast
  ring

theorem uniform_traffic (hf : F ⊆ S) :
    ((S.card:ℝ)-1) * ∑ p ∈ all S, traffic F p =
      F.card*((S.card:ℝ)-F.card)*(all S).card := by
  have he (p : V → V) (hp : p ∈ all S) :
      traffic F p = ∑ x ∈ F, ∑ y ∈ S \ F, if p x = y then (1:ℝ) else 0 := by
    calc
      _ = ∑ x ∈ F, if p x ∉ F then (1:ℝ) else 0 := by
        rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]; rfl
      _ = _ := by
        apply sum_congr rfl
        intro x hx
        rw [sum_ite_eq]
        simp [(mem_all.mp hp).member (hf hx)]
  rw [sum_congr rfl he,sum_comm,mul_sum]
  have hz (x : V) (hx : x ∈ F) :
      ((S.card:ℝ)-1) * (∑ p ∈ all S, ∑ y ∈ S \ F, if p x = y then (1:ℝ) else 0) =
        ((S.card:ℝ)-F.card)*(all S).card := by
    rw [sum_comm,mul_sum]
    have hi (y : V) (hy : y ∈ S \ F) :=
      uniform_pair (hf hx) (mem_sdiff.mp hy).1 (fun h => (mem_sdiff.mp hy).2 (h ▸ hx))
    rw [sum_congr rfl hi,sum_const,nsmul_eq_mul,card_sdiff_of_subset hf,Nat.cast_sub (card_le_card hf)]
  rw [sum_congr rfl hz,sum_const,nsmul_eq_mul,mul_assoc]

theorem keep_traffic (ha : A ⊆ S) (hf : F ⊆ S \ A) :
    (((S \ A).card:ℝ)-1) * ∑ p ∈ keep S A, traffic F p =
      F.card*(((S \ A).card:ℝ)-F.card)*(keep S A).card := by
  have h (p q : V → V) : traffic F (join A p q) = traffic F q := by
    unfold traffic freeOut
    congr 2
    refine filter_congr fun x hx => ?_
    rw [join,if_neg (mem_sdiff.mp (hf hx)).2]
  rw [keep_sum ha,sum_product,keep_card ha]
  simp only [h,sum_const,nsmul_eq_mul,Nat.cast_mul]
  linear_combination (↑(all A).card : ℝ)*uniform_traffic hf

end Schrijver.Port
