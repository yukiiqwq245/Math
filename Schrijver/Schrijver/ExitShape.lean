import Schrijver.ExitTotal

/-! # Order, degree and cut restrictions on dense blocks -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}

open Transfer


namespace DenseBlock
variable (h : DenseBlock G S B W d)
include h

theorem cut_le : cutSize G B W ≤ deficit G W d :=
  sum_le_sum fun _ hi => h.outer _ hi

theorem one_bound (he : EvenDegrees G) (hi : i ∈ W) :
    2*(W.card-1)+(d-deg G i) ≤ deficit G W d := by
  have hz := h.large
  have hb : 2*(W.card-1) ≤ ∑ j ∈ W.erase i, (d - deg G j) := by
    rw [← card_erase_of_mem hi,mul_comm,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun _ hj => by
      have := (h.capacities he (mem_erase.mp hj).2).2.2
      omega
  exact (Nat.add_le_add_right hb _).trans_eq (sum_erase_add W _ hi)

theorem individual (he : EvenDegrees G) (hi : i ∈ W) :
    9*(d-deg G i) ≤ 2*d := by
  have := h.total
  have := h.few
  have := (h.capacities he hi).2.1
  have := h.one_bound he hi
  omega

theorem open_or_closed (he : EvenDegrees G) (hc : G.Preconnected) :
    (cutSize G B W = 0 ∧ B ∪ W = univ ∧ S = univ ∧ Fintype.card V = d+1) ∨
    (2 ≤ cutSize G B W ∧ cutSize G B W ≤ deficit G W d ∧
      0 < (exterior G B W).card ∧ (exterior G B W).card ≤ cutSize G B W) := by
  by_cases hz : cutSize G B W = 0
  · exact Or.inl ⟨hz,h.all_of_zero hc hz⟩
  obtain ⟨a,ha⟩ := h.cut_even he
  refine Or.inr ⟨by omega,h.cut_le,?_,card_biUnion_le⟩
  by_contra! h0
  apply hz
  exact sum_eq_zero fun i hi => Nat.eq_zero_of_le_zero ((ext_bound G B hi).trans h0)

theorem core_size : 2*d+3 ≤ 3*B.card := by
  have := h.total
  have := h.narrow
  omega

end DenseBlock

end Schrijver.Loop
