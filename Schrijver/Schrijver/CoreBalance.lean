import Schrijver.EdgeSplit

/-! # The powers of two removed by a full block -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Transfer Scalar

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S B W T : Finset V}
  {i j u v : V} {X Y Z D : Row V} {d m c : ℕ}

namespace TwinSet
variable (h : TwinSet G S B W d)
include h

theorem edge_clique : edges G B = pairsIn B := by
  have hk : inducedOn G B = completeOn B := by
    ext i j
    rw [on_adj,complete_adj]
    exact ⟨fun ⟨a,b,e⟩ => ⟨a,b,e.ne⟩,fun ⟨a,b,e⟩ => ⟨a,b,h.clique _ a _ b e⟩⟩
  rw [edges,← induced_flags,hk,sum_complete]
  rfl

theorem size_core (hi : i ∈ B) : size G (B ∪ W) i = d := by
  have hn : near G (B ∪ W) i = nbr G i := by
    ext j
    rw [mem_near,← h.closed_neighbourhood hi]
    simp only [mem_insert,mem_nbr]
    tauto
  rw [size,hn,← deg,h.toBlock.deg_eq hi]

theorem edge_core : edges G (B ∪ W) + pairsIn B = edges G W + B.card*d := by
  have hh := edge_split G h.sep
  rwa [h.edge_clique,link_sum _ subset_union_left,
    sum_congr rfl (fun _ hi => h.size_core hi),sum_const,nsmul_eq_mul,Nat.cast_id] at hh

theorem edge_conservation (he : EvenDegrees G) :
    edges G S + edges G W = edges G (S \ (B ∪ W)) + pairsIn B + ∑ i ∈ W, deg G i := by
  have hh := edge_balance G h.within
  rw [sum_congr rfl (fun _ hi => h.all_full he hi),sum_union h.sep,
    sum_congr rfl (fun _ hi => h.toBlock.deg_eq hi),sum_const,
    nsmul_eq_mul,Nat.cast_id] at hh
  have := h.edge_core
  omega

theorem pairs_sum : pairsIn (B ∪ W) = pairsIn B + pairsIn W + B.card*W.card := by
  have eq (T : Finset V) : 2*pairsIn T + T.card = T.card*T.card := by
    rw [pairs_double]
    cases T.card <;> simp [mul_add]
  have hh := eq (B ∪ W)
  rw [card_union_of_disjoint h.sep] at hh
  nlinarith only [hh,eq B,eq W]

theorem powers (he : EvenDegrees G) (hc : ∀ i ∈ W, deg G i = c) :
    edges G S + edges G W + pairsIn W =
      edges G (S \ (B ∪ W)) + pairsIn (B ∪ W) + (c-B.card)*W.card := by
  obtain ⟨w,hw⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<3) h.size_bound)
  have hl := (h.capacities he hw).2.1.trans_eq (hc w hw)
  have hh := h.edge_conservation he
  rw [sum_congr rfl hc,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm W.card,
    ← Nat.sub_add_cancel hl,add_mul] at hh
  rw [h.pairs_sum]
  omega

theorem norm_out (hc : ∀ i ∈ W, deg G i = c) :
    norm G S = norm G (S \ (B ∪ W)) * ((central d:ℝ)^B.card * (central c:ℝ)^W.card) := by
  rw [norm_split h.within,norm,norm,prod_union h.sep]
  simp only [prod_congr (s₁:=B) rfl (fun _ hi => congrArg (fun x => (central x:ℝ))
      (h.toBlock.deg_eq hi)),prod_congr (s₁:=W) rfl
      (fun i hi => congrArg (fun x => (central x:ℝ)) (hc i hi)),prod_const]

end TwinSet

end Schrijver.Loop
