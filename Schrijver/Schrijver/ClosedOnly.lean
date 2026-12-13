import Schrijver.ExteriorMove
import Schrijver.SmallTwins

/-! # A strict reduction to graphs that are nearly complete -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}

/-- A condition involving only the order and the degree sequence. -/
structure NearComplete (G : SimpleGraph V) (d : ℕ) : Prop where
  large : 20 ≤ d
  even : Even d
  order : Fintype.card V = d+1
  missing : 6 ≤ ∑ i, (d-deg G i)
  total : 3*(∑ i, (d-deg G i)) ≤ 2*d
  individual : ∀ i, 9*(d-deg G i) ≤ 2*d
  universal : ∃ i, deg G i = d

theorem DenseBlock.close (h : DenseBlock G S B W d) (he : EvenDegrees G)
    (hc : G.Preconnected) (hz : cutSize G B W = 0) : NearComplete G d := by
  obtain ⟨hu,_,hn⟩ := h.all_of_zero hc hz
  have ht : ∑ i, (d-deg G i) = deficit G W d := by
    rw [← hu,sum_union h.sep,sum_eq_zero (s:=B) (fun i hi => by rw [h.toBlock.deg_eq hi,Nat.sub_self]),
      zero_add]
    rfl
  obtain ⟨v,hv⟩ := h.members
  refine ⟨h.large,h.toBlock.even he,hn,?_,by rw [ht]; exact h.few,?_,v,h.toBlock.deg_eq hv⟩
  · rw [ht]
    have := h.double_le he
    have := h.size_bound
    omega
  · intro i
    rcases mem_union.mp (show i ∈ B ∪ W from hu.symm ▸ mem_univ i) with hi|hi
    · rw [h.toBlock.deg_eq hi,Nat.sub_self]; omega
    · exact h.individual he hi

theorem closed_only (he : EvenDegrees G) (hp : Above G p) (hx : ExactSmall p)
    (hc : G.Preconnected) (hnc : ¬CliqueComponents G) (hs : S.Nonempty)
    (hn : ¬Descends G p S) :
    S = univ ∧ ∃ B W d, DenseBlock G S B W d ∧ B ∪ W = univ ∧ NearComplete G d := by
  obtain ⟨B,W,d,h⟩ := dense_general he hp hx hc hnc hs hn
  have hz : cutSize G B W = 0 := Classical.byContradiction
    fun h0 => hn (Cutset.exterior_move h he hp hc h0)
  obtain ⟨hu,hs',_⟩ := h.all_of_zero hc hz
  exact ⟨hs',B,W,d,h,hu,h.close he hc hz⟩

theorem far_slack (he : EvenDegrees G) (hc : G.Preconnected) (hn : ¬CliqueComponents G)
    (hp : Above G p) (hx : ExactSmall p) (hs : ∀ d, ¬NearComplete G d) :
    0 < slack G p univ := by
  apply strict_descent he hn
  intro S hS
  by_contra hu
  obtain ⟨_,_,_,d,_,_,hd⟩ := closed_only he hp hx hc hn hS hu
  exact hs d hd

end Schrijver.Loop
