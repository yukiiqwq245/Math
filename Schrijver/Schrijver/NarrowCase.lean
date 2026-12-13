import Schrijver.PriceOrder

/-! # The last residual degree sequences have at least five deficient vertices -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}

structure NarrowCase (G : SimpleGraph V) (d : ℕ) : Prop extends NearComplete G d where
  five : 5 ≤ (univ.filter (fun i => deg G i < d)).card
  ten : 10 ≤ ∑ i, (d-deg G i)

theorem DenseBlock.narrow_case (h : DenseBlock G univ B W d) (he : EvenDegrees G)
    (_hu : B ∪ W = univ) (hn : NearComplete G d) (hw : 5 ≤ W.card) : NarrowCase G d := by
  have ht := hn.large
  have hh : W ⊆ univ.filter (fun i => deg G i < d) := by
    intro i hi
    have := (h.capacities he hi).2.2
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  refine ⟨hn,hw.trans (card_le_card hh),?_⟩
  have hl : 10 ≤ deficit G W d := by have := h.double_le he; omega
  exact hl.trans (sum_le_sum_of_subset_of_nonneg (subset_univ W) (fun _ _ _ => Nat.zero_le _))

theorem narrow_slack (he : EvenDegrees G) (hc : G.Preconnected) (hn : ¬CliqueComponents G)
    (hp : Above G p) (hx : ExactSmall p)
    (hm : ∀ d, 20 ≤ d → Even d → price d ≤ p d)
    (hs : ∀ d, ¬NarrowCase G d) : 0 < slack G p univ := by
  apply strict_descent he hn
  intro S hS
  by_contra hu
  obtain ⟨rfl,B,W,d,hb,hall,hd⟩ := closed_only he hp hx hc hn hS hu
  have hh := hd.large
  by_cases hk : W.card ≤ 4
  · have ht := hb.size_bound
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < W.card)
    obtain ⟨_,ha,hb'⟩ := hb.capacities he hi
    have := hb.total
    obtain ⟨k,hk'⟩ := he i
    obtain ⟨m,hm'⟩ := hd.even
    have heq : d-2 = deg G i := by omega
    have hl : price d < p (d-2) :=
      (next_upper hd.even hh).trans_le (by rw [heq]; exact hp i)
    exact hu (hb.exact_thin he hp (by omega) hk (hm _ hh hd.even) hl)
  exact hs d (hb.narrow_case he hall hd (by omega))

end Schrijver.Loop
