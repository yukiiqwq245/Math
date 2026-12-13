import Schrijver.Aggregate

/-! # Counting edges under deletion -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Transfer Scalar

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S B W T : Finset V}
  {i j u v : V} {X Y Z D : Row V} {d m c : ℕ}


def links (G : SimpleGraph V) (B W : Finset V) :=
  ∑ i ∈ B, ∑ j ∈ W, if G.Adj i j then (1:ℕ) else 0

omit [Fintype V] in
theorem link_symm (G : SimpleGraph V) (B W : Finset V) :
    links G B W = links G W B := by
  rw [links,links,sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [G.adj_comm]

omit [Fintype V] in
theorem link_add (G : SimpleGraph V) (S : Finset V) (hs : Disjoint B W) :
    links G S (B ∪ W) = links G S B + links G S W := by
  simp only [links,sum_union hs,sum_add_distrib]

theorem link_sum (G : SimpleGraph V) (h : B ⊆ S) :
    links G B S = ∑ i ∈ B, size G S i := by
  refine sum_congr rfl fun i hi => ?_
  have hn : near G S i = S.filter (G.Adj i) := by
    ext j
    simp [h hi]
  rw [size,hn,← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]

theorem link_total (G : SimpleGraph V) (S : Finset V) :
    links G S S = 2 * edges G S := by
  rw [link_sum G le_rfl,twice_edges,inside,bits_total]
  exact sum_subset (subset_univ S) (fun i _ hi => by simp [size,near,hi])

theorem edge_split (G : SimpleGraph V) (hs : Disjoint B W) :
    edges G (B ∪ W) + edges G B = edges G W + links G B (B ∪ W) := by
  have hh := link_total G (B ∪ W)
  rw [link_add _ _ hs,link_symm G (B ∪ W) B,link_symm G (B ∪ W) W,
    link_add _ B hs,link_add _ W hs,link_symm G W B,link_total,link_total] at hh
  rw [link_add _ B hs,link_total]
  omega

theorem edge_balance (G : SimpleGraph V) (hs : B ⊆ S) :
    edges G S + edges G B = edges G (S \ B) + ∑ i ∈ B, size G S i := by
  have hh := edge_split (B:=B) (W:=S \ B) G (disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a)
  rwa [union_sdiff_of_subset hs,link_sum _ hs] at hh

end Schrijver.Loop
