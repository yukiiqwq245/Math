import Schrijver.Pieces

/-! # Two bounds with the internal tournament fixed -/
noncomputable section
namespace Schrijver.Transfer
open Real Finset
open scoped Classical

open Loop Rows

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
  {X Y : Row V} {P : Duo V} {a b : ℕ} {r : V → ℕ}
variable {W B : Finset V} {s t : V → ℕ} {m : ℕ}
variable {S T U : Finset V} {d : ℕ}

theorem pieces_bound (hb : Disjoint B W) (hd : (B ∪ W).card = 2*m+1) (Y : Row V) :
    ((pieces B W Y).card:ℝ) ≤ normal W B.card (required B W m Y) := by
  let L := fun i : V => if i ∈ W then B.powersetCard (required B W m Y i) else {∅}
  have hs : (pieces B W Y).card ≤ (Fintype.piFinset L).card := by
    apply card_le_card_of_injOn (toB B)
    · intro X hx
      refine Fintype.mem_piFinset.mpr (fun i => ?_)
      by_cases hi : i ∈ W
      · rw [show L i = _ from if_pos hi,mem_powersetCard]
        exact ⟨inter_subset_right,(pieces_score hb hd hx hi).1⟩
      · simp [L,hi,toB,(mem_pieces.mp hx).1.off i hi]
    · intro X hx Z hz he
      funext i
      by_cases hi : i ∈ W
      · rw [(pieces_info hb hx hi).1,(pieces_info hb hz hi).1,he]
      · rw [(mem_pieces.mp hx).1.off i hi,(mem_pieces.mp hz).1.off i hi]
  apply (Nat.cast_le.mpr hs).trans_eq
  rw [Fintype.card_piFinset,Nat.cast_prod,normal,← prod_subset (subset_univ W) (f:=fun i => ((L i).card:ℝ))
    (by intro i _ hi; simp [L,hi])]
  exact prod_congr rfl fun i hi => by simp [L,hi]

omit [Fintype V] in
theorem off_c (hy : Directs (completeOn W) Y) (hi : i ∉ W) : Y i = ∅ :=
  eq_empty_of_forall_notMem (fun _ h => hi (hy.adj h).1)

theorem to_filled (hb : Disjoint B W) (hd : (B ∪ W).card = 2*m+1)
    (hy : Directs (completeOn W) Y) (h0 : (pieces B W Y).Nonempty)
    (hx : X ∈ scored (core B W) (required B W m Y)) :
    fuse X Y ∈ filled B W Y := by
  obtain ⟨hx,hs⟩ := mem_scored.mp hx
  refine mem_filled.mpr ⟨⟨fuse_dir hb hx hy,fun i => ?_⟩,fuse_right hb hx hy⟩
  rw [fuse_count hb hx hy,hs,required]
  by_cases hi : i ∈ W
  · obtain ⟨Z,hz⟩ := h0
    rw [if_pos hi,Nat.sub_add_cancel (pieces_score hb hd hz hi).2,
      complete_deg (mem_union_right B hi),hd,Nat.add_sub_cancel]
  rw [if_neg hi,off_c hy hi,card_empty,add_zero]
  by_cases hi' : i ∈ B
  · rw [if_pos hi',complete_deg (mem_union_left W hi'),hd,Nat.add_sub_cancel]
  rw [if_neg hi',complete_off (show i ∉ B ∪ W by simp [hi,hi']),mul_zero]

theorem filled_bound (hb : Disjoint B W) (hd : (B ∪ W).card = 2*m+1)
    (hy : Directs (completeOn W) Y) (h0 : (pieces B W Y).Nonempty) :
    count (core B W) (required B W m Y) ≤ ((filled B W Y).card:ℝ) := by
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun X => fuse X Y)
    (fun _ hx => to_filled hb hd hy h0 hx) ?_
  intro X hx Z hz he
  change fuse X Y = fuse Z Y at he
  rw [← fuse_left hb (mem_scored.mp hx).1 hy,← fuse_left hb (mem_scored.mp hz).1 hy,he]

end Schrijver.Transfer
