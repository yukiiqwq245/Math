import Schrijver.RowCompletion

/-! # The intrinsic bound for a balanced choice of row sizes -/
noncomputable section
namespace Schrijver.Transfer
open Real Finset
open scoped Classical

open Loop Rows

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
  {X Y : Row V} {P : Duo V} {a b : ℕ} {r : V → ℕ}
variable {W B : Finset V} {s t : V → ℕ} {m : ℕ}
variable {S T U : Finset V} {d : ℕ}

def pairsIn (W : Finset V) := W.card * (W.card-1) / 2

theorem edges_inside (B W : Finset V) :
    edges (completeOn (B ∪ W)) W = pairsIn W := by
  have he : inducedOn (completeOn (B ∪ W)) W = completeOn W := by
    ext i j
    simp only [on_adj,complete_adj,mem_union]
    tauto
  rw [edges,← induced_flags,he,sum_complete]
  rfl

theorem pairs_double (W : Finset V) : 2*pairsIn W = W.card*(W.card-1) := by
  have he := twice_edges (completeOn (W ∪ W)) W
  have ht : inducedOn (completeOn (W ∪ W)) W = completeOn W := by
    ext i j; simp; tauto
  rwa [edges_inside,← induced_flags,ht,sum_complete] at he

theorem complete_norm (hs : W ⊆ U) (hd : U.card = d+1) :
    Loop.norm (completeOn U) W = (central d:ℝ)^W.card := by
  have he (i) (hi : i ∈ W) : deg (completeOn U) i = d := by
    rw [complete_deg (hs hi),hd,Nat.add_sub_cancel]
  rw [Loop.norm]
  simp only [prod_congr rfl (show ∀ i ∈ W, (central (deg (completeOn U) i):ℝ) =
    (central d:ℝ) from fun i hi => by rw [he i hi]),prod_const]

theorem pieces_lower (hd : (B ∪ W).card = 2*m+1) :
    (central (2*m):ℝ)^W.card ≤
      (2:ℝ)^(pairsIn W) * (states (completeOn (B ∪ W)) W).card := by
  have he := complete_even hd (even_two_mul _)
  rw [← edges_inside B W, state_identity he,complete_norm subset_union_right hd]
  exact le_mul_of_one_le_left (by positivity) (F_ge he _)

theorem core_bound (hb : Disjoint B W) (hd : (B ∪ W).card = 2*m+1)
    (hm : 2 ≤ m) (ht : ∀ i ∈ B, t i = m) (he : balancedRows W t) :
    (central (2*m):ℝ)^W.card * count (core B W) t ≤
      (2:ℝ)^(pairsIn W) * normal W B.card t * tournament (B ∪ W).card := by
  apply le_trans (mul_le_mul_of_nonneg_right (pieces_lower hd) (count_nn _ _))
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (total_bound hb hd hm ht he) (by positivity)

end Schrijver.Transfer
