import Schrijver.RowTotal

/-! # An upper bound by completing the common neighbourhood -/
noncomputable section
namespace Schrijver.Transfer
open Real Finset
open scoped Classical

open Loop Rows

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
  {X Y : Row V} {P : Duo V} {a b : ℕ} {r : V → ℕ}
variable {W B : Finset V} {s t : V → ℕ} {m : ℕ}
variable {S T U : Finset V} {d : ℕ}

theorem fibre_bound (hb : Disjoint B W) (hd : (B ∪ W).card = 2*m+1)
    (hm : 2 ≤ m) (ht : ∀ i ∈ B, t i = m) (he : balancedRows W t)
    (hy : Directs (completeOn W) Y) :
    ((pieces B W Y).card:ℝ) * count (core B W) t ≤
      normal W B.card t * (filled B W Y).card := by
  have hpos : 0 ≤ normal W B.card t * ((filled B W Y).card:ℝ) :=
    mul_nonneg (prod_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  by_cases h0 : (pieces B W Y).Nonempty
  · by_cases hx : (scored (core B W) t).Nonempty
    · obtain ⟨X,hX⟩ := hx
      have h1 := required_match hb hd ht hX hy h0
      have h2 (i) (hi : i ∈ W) : t i ≤ B.card := by
        have hh := card_le_card ((mem_scored.mp hX).1.sub i)
        rwa [(core_board hb).row i hi,(mem_scored.mp hX).2] at hh
      exact le_trans (mul_le_mul_of_nonneg_right (pieces_bound hb hd Y) (count_nn _ _))
        (le_trans ((core_board hb).extremal he h2 ht hm h1).2
          (mul_le_mul_of_nonneg_left (filled_bound hb hd hy h0) (normal_pos h2).le))
    · rw [count,not_nonempty_iff_eq_empty.mp hx,card_empty,Nat.cast_zero,mul_zero]
      exact hpos
  · rw [not_nonempty_iff_eq_empty.mp h0,card_empty,Nat.cast_zero,zero_mul]
    exact hpos

theorem sum_pieces (B W : Finset V) :
    (∑ Y ∈ directed (completeOn W), ((pieces B W Y).card:ℝ)) =
      (states (completeOn (B ∪ W)) W).card := by
  have hh := sum_fiberwise_of_maps_to (s:=states (completeOn (B ∪ W)) W)
    (t:=directed (completeOn W)) (g:=project (completeOn W))
    (fun _ h => mem_directed.mpr (complete_row (mem_states.mp h))) (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at hh
  exact hh

theorem sum_filled (B W : Finset V) :
    (∑ Y ∈ directed (completeOn W), ((filled B W Y).card:ℝ)) =
      tournament (B ∪ W).card := by
  have hl : completeOn W ≤ completeOn (B ∪ W) := by
    intro i j e
    exact ⟨mem_union_right _ e.1,mem_union_right _ e.2.1,e.2.2⟩
  have hh := sum_fiberwise_of_maps_to
    (s:=(directed (completeOn (B ∪ W))).filter (Balanced (completeOn (B ∪ W))))
    (t:=directed (completeOn W)) (g:=project (completeOn W))
    (fun _ h => mem_directed.mpr (project_dir hl (mem_directed.mp (mem_filter.mp h).1)))
    (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one,eo_card,complete_count] at hh
  exact hh

theorem total_bound (hb : Disjoint B W) (hd : (B ∪ W).card = 2*m+1)
    (hm : 2 ≤ m) (ht : ∀ i ∈ B, t i = m) (he : balancedRows W t) :
    ((states (completeOn (B ∪ W)) W).card:ℝ) * count (core B W) t ≤
      normal W B.card t * tournament (B ∪ W).card := by
  rw [← sum_pieces,← sum_filled B W,sum_mul,mul_sum]
  exact sum_le_sum (fun _ h => fibre_bound hb hd hm ht he (mem_directed.mp h))

end Schrijver.Transfer
