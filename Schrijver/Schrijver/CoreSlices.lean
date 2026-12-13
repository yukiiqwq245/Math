import Schrijver.BoundaryData

/-! # A uniform count with fixed exterior and inner directions -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Transfer Scalar

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S B W T : Finset V}
  {i j u v : V} {X Y Z D : Row V} {d m c : ℕ}

variable {p : Row V × Row V}

namespace TwinSet
variable (h : TwinSet G S B W d)
include h

theorem project_sizes (he : EvenDegrees G) (hx : X ∈ slice G S B W p)
    (hz : Z ∈ slice G S B W p) (i : V) :
    (project (core B W) X i).card = (project (core B W) Z i).card := by
  have h1 := (mem_slice.mp hx).1
  have h2 := (mem_slice.mp hz).1
  by_cases hi : i ∈ B
  · rw [h.first_scores h1 i hi,h.first_scores h2 i hi]
  by_cases hi' : i ∈ W
  · rw [h.incident_row _ hi',h.incident_row _ hi']
    have h3 := card_sdiff_add_card_inter (X i) B
    have h4 := card_sdiff_add_card_inter (Z i) B
    rw [h.fixed_spare he hx hz hi'] at h3
    have h5 := h1.bal _ (h.row_sub hi')
    have h6 := h2.bal _ (h.row_sub hi')
    omega
  rw [project,project,fixed_outer hx hz (show i ∉ B ∪ W by simp [hi,hi'])]

theorem project_injective (he : EvenDegrees G) (p : Row V × Row V) :
    Set.InjOn (project (core B W)) (↑(slice G S B W p) : Set (Row V)) := by
  intro X hx Z hz hh
  funext i
  have hi := congrFun hh i
  by_cases hb : i ∈ B
  · rwa [h.whole_row (mem_slice.mp hx).1 hb,h.whole_row (mem_slice.mp hz).1 hb] at hi
  by_cases hw : i ∈ W
  · rw [h.incident_row _ hw,h.incident_row _ hw] at hi
    rw [← sdiff_union_inter (X i) B,h.fixed_spare he hx hz hw,hi,sdiff_union_inter]
  exact fixed_outer hx hz (by simp [hb,hw])

theorem slice_bound (he : EvenDegrees G) (hx : X ∈ slice G S B W p) :
    ((slice G S B W p).card:ℝ) ≤
      Transfer.count (core B W) (fun i => (project (core B W) X i).card) := by
  apply Nat.cast_le.mpr
  exact card_le_card_of_injOn _ (fun _ hz => mem_scored.mpr
    ⟨h.project_state (mem_slice.mp hz).1,h.project_sizes he hz hx⟩) (h.project_injective he p)

theorem small_slice (he : EvenDegrees G) (hm : 4 ≤ d)
    (hc : ∀ i ∈ W, deg G i = c) (hu : c ≤ B.card+1) (p : Row V × Row V) :
    (2:ℝ)^((c-B.card)*W.card) * (central d:ℝ)^W.card * (slice G S B W p).card ≤
      (2:ℝ)^(pairsIn W) * (central c:ℝ)^W.card * tournament (d+1) := by
  rcases (slice G S B W p).eq_empty_or_nonempty with hs|⟨X,hx⟩
  · rw [hs,card_empty,Nat.cast_zero,mul_zero]
    positivity
  have hm' : d = 2*(d/2) := by obtain ⟨n,hn⟩ := h.toBlock.even he; omega
  have hd : (B ∪ W).card = 2*(d/2)+1 := by rw [h.order,← hm']
  have hp := (mem_slice.mp hx).1
  have hr : CentralRows W B.card c (fun i => (project (core B W) X i).card) := by
    obtain ⟨w,hw⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<3) h.size_bound)
    refine ⟨(hc w hw) ▸ he w,(h.capacities he hw).2.1.trans_eq (hc w hw),hu,?_⟩
    intro i hi
    rw [← hc i hi]
    exact h.extra_score he hp hi
  have hh := thin_bound h.sep hd (by omega) (h.first_scores hp) hr
  rw [h.order,← hm'] at hh
  exact (mul_le_mul_of_nonneg_left (h.slice_bound he hx) (by positivity)).trans hh

end TwinSet

end Schrijver.Loop
