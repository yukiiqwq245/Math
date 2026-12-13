import Schrijver.OuterRaw
import Schrijver.OuterGeo

/-! # A row with too many exterior edges gives strict gain -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}


namespace TwinSet
variable (h : TwinSet G S B W d)
include h

theorem missed_le (he : EvenDegrees G) (hi : i ∈ W) (hk : 3*W.card ≤ d) :
    3*(missed G W i).card ≤ d ∧ 3*(opened G S i).card ≤ d := by
  have hh := h.miss_count hi
  have hm : missed G W i ⊆ W := sdiff_subset.trans (erase_subset _ _)
  have h1 := card_le_card hm
  have h2 := (h.capacities he hi).2.2
  have h3 := card_le_card (h.open_subset (i:=i) he)
  omega

theorem outer_move (he : EvenDegrees G) (hp : Above G p)
    (hd : 20 ≤ d) (hb : ∀ i ∈ S, size G S i ≤ d) (hk : 3*W.card ≤ d)
    (hi : i ∈ W) (ho : d-deg G i < (exits G B W i).card) : Descends G p S := by
  obtain ⟨v,hv⟩ := h.members
  have he' := h.toBlock.even he
  have hh := h.miss_count hi
  have hn := h.total
  obtain ⟨h1,h2⟩ := h.missed_le he hi hk
  obtain ⟨hf,ha,hu⟩ := h.capacities he hi
  have h3 := outer_initial he hp (h.row_sub hi) hf hd he' (by omega) h2 hb
  have h4 := (h.next_stage he hv hi).outer he hp hd h1
  have ht : (2:ℝ)*((d:ℝ)-deg G i)+1 ≤ (missed G W i).card := by
    have h0 : 2*d+1 ≤ (missed G W i).card + 2*deg G i := by omega
    have hc : 2*(d:ℝ)+1 ≤ (missed G W i).card + 2*deg G i := by exact_mod_cast h0
    linarith only [hc]
  have hl : (2:ℝ) ≤ (d:ℝ)-deg G i := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (by omega : 2+deg G i ≤ d)
  have h5 := scalar_outer hd he' hl ht
  apply descent_two (v:=v) (h.row_sub hi)
  apply pos_of_mul_pos_right _ (Nat.cast_nonneg (α:=ℝ) d)
  rw [mul_add]
  exact h5.trans_le (add_le_add h3 h4)

end TwinSet

end Schrijver.Loop
