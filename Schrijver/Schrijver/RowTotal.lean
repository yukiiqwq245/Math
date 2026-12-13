import Schrijver.FibreCounts

/-! # The fixed total of the free row scores -/
noncomputable section
namespace Schrijver.Transfer
open Real Finset
open scoped Classical

open Loop Rows

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
  {X Y : Row V} {P : Duo V} {a b : ℕ} {r : V → ℕ}
variable {W B : Finset V} {s t : V → ℕ} {m : ℕ}
variable {S T U : Finset V} {d : ℕ}

theorem regular_sum (hx : Directs (completeOn U) X) (hd : U.card = 2*m+1) :
    (∑ i ∈ U, (X i).card) = U.card * m := by
  have h := total_directed hx
  rw [sum_complete,← sum_subset (subset_univ U) (f:=fun i => (X i).card)
    (fun i _ hi => by rw [off_c hx hi,card_empty]),hd,Nat.add_sub_cancel] at h
  rw [hd]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [h]
  ring

theorem match_total (hb : Disjoint B W) (hd : (B ∪ W).card = 2*m+1)
    (ht : ∀ i ∈ B, t i = m) (hx : X ∈ scored (core B W) t)
    (hy : Directs (completeOn W) Y) :
    (∑ i ∈ W, (t i + (Y i).card)) = W.card * m := by
  obtain ⟨hx,hs⟩ := mem_scored.mp hx
  have hh := regular_sum (fuse_dir hb hx hy) hd
  have h1 (i) (hi : i ∈ B) : (fuse X Y i).card = m := by
    rw [fuse_count hb hx hy,hs,ht _ hi,off_c hy (disjoint_left.mp hb hi),card_empty,add_zero]
  rw [sum_union hb,sum_congr rfl h1,sum_const,nsmul_eq_mul,Nat.cast_id,
    sum_congr rfl (show ∀ i ∈ W, (fuse X Y i).card = t i + (Y i).card from
      fun _ _ => by rw [fuse_count hb hx hy,hs]),card_union_of_disjoint hb,add_mul] at hh
  exact Nat.add_left_cancel hh

theorem required_match (hb : Disjoint B W) (hd : (B ∪ W).card = 2*m+1)
    (ht : ∀ i ∈ B, t i = m) (hx : X ∈ scored (core B W) t)
    (hy : Directs (completeOn W) Y) (h0 : (pieces B W Y).Nonempty) :
    Match W B.card t (required B W m Y) := by
  refine ⟨?_,?_,pieces_cap hb hd h0⟩
  · have h1 := match_total hb hd ht hx hy
    obtain ⟨Z,hz⟩ := h0
    have h2 (i) (hi : i ∈ W) : required B W m Y i + (Y i).card = m := by
      rw [required,if_pos hi,Nat.sub_add_cancel (pieces_score hb hd hz hi).2]
    have hh := sum_congr rfl h2
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,← h1,sum_add_distrib] at hh
    exact Nat.add_right_cancel hh
  intro i hi
  rw [required,if_neg hi]
  by_cases hi' : i ∈ B
  · rw [if_pos hi',ht i hi']
  have hh : X i = ∅ := eq_empty_of_forall_notMem fun j hj =>
    (show i ∉ B ∪ W by simp [hi,hi']) ((mem_scored.mp hx).1.adj hj).1.1
  rw [if_neg hi',← (mem_scored.mp hx).2,hh,card_empty]

end Schrijver.Transfer
