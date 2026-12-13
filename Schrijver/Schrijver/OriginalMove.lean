import Schrijver.OriginalMargin
import Schrijver.OuterMove

/-! # The original two-deletion argument on a graph -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}

theorem original_initial (he : EvenDegrees G) (hp : Above G p)
    (hv : v ∈ S) (hf : Full G S v) (hd : 18 ≤ d) (he' : Even d)
    (ha : 6 ≤ deg G v) (ht : 3*(opened G S v).card ≤ d)
    (hb : ∀ i ∈ S, size G S i ≤ d) :
    -(d:ℝ)*alpha d + ((d:ℝ)-deg G v)*(1/2+(log d-153/100)/d-d*beta d) ≤
      d*gain G p S v := by
  have h0 := full_half he hp hv hf hd he' ht hb
  have h1 := bar_difference ha (le_trans (le_of_eq (Eq.symm hf)) (hb _ hv)) (he v) he'
  rw [alpha]
  linarith only [h1,mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg (α:=ℝ) d)]


/-- With the original constants there is a uniform positive margin,
including degree eighteen without any separate tournament count. -/
theorem TwinSet.original_move (h : TwinSet G S B W d) (he : EvenDegrees G) (hp : Above G p)
    (hd : 18 ≤ d) (hb : ∀ i ∈ S, size G S i ≤ d) (hk : 3*W.card ≤ d)
    (hi : i ∈ W) (ho : d-deg G i < (exits G B W i).card) : Descends G p S := by
  obtain ⟨v,hv⟩ := h.members
  have he' := h.toBlock.even he
  have hh := h.miss_count hi
  have hn := h.total
  obtain ⟨h1,h2⟩ := h.missed_le he hi hk
  obtain ⟨hf,ha,hu⟩ := h.capacities he hi
  have h3 := original_initial he hp (h.row_sub hi) hf hd he' (by omega) h2 hb
  have h4 := (h.next_stage he hv hi).original_outer he hp hd h1
  have ht : (2:ℝ)*((d:ℝ)-deg G i)+1 ≤ (missed G W i).card := by
    have h0 : 2*d+1 ≤ (missed G W i).card + 2*deg G i := by omega
    have hc : 2*(d:ℝ)+1 ≤ (missed G W i).card + 2*deg G i := by exact_mod_cast h0
    linarith only [hc]
  have hl : (2:ℝ) ≤ (d:ℝ)-deg G i := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (by omega : 2+deg G i ≤ d)
  have h5 := scalar_original hd he' hl ht
  apply descent_two (v:=v) (h.row_sub hi)
  apply pos_of_mul_pos_right _ (Nat.cast_nonneg (α:=ℝ) d)
  rw [mul_add]
  exact lt_trans (by norm_num : (0:ℝ) < 1/20) (h5.trans_le (add_le_add h3 h4))

end Schrijver.Loop
