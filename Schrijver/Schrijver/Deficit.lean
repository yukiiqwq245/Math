import Schrijver.PhiMove
import Schrijver.PartialGain

/-! # A necessary upper bound on the sum of all degree deficits -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}


def deficit (G : SimpleGraph V) (W : Finset V) (d : ℕ) :=
  ∑ i ∈ W, (d - deg G i)

namespace TwinSet
variable (h : TwinSet G S B W d)
include h

theorem double_le (he : EvenDegrees G) : 2 * W.card ≤ deficit G W d := by
  have hs := card_pos.mpr h.members
  have hn := h.size_bound
  have ht := h.total
  rw [deficit,mul_comm,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun i hi => by have := (h.capacities he hi).2.2; omega

theorem even_deficit (he : EvenDegrees G) : Even (deficit G W d) := by
  apply Finset.even_sum
  intro i hi
  obtain ⟨m,hm⟩ := h.toBlock.even he
  obtain ⟨k,hk⟩ := he i
  exact ⟨m-k,by omega⟩

theorem deficit_real (he : EvenDegrees G) :
    (deficit G W d:ℝ) = ∑ i ∈ W, ((d:ℝ)-deg G i) := by
  rw [deficit,Nat.cast_sum]
  exact sum_congr rfl fun i hi => Nat.cast_sub ((h.capacities he hi).2.2.trans (Nat.sub_le _ _))

theorem deficit_lower (he : EvenDegrees G) (hd : 20 ≤ d) (hh : d+3 < 3*B.card) :
    (deficit G W d:ℝ) * linePhi d W.card ≤
      (d:ℝ)^2 * ∑ i ∈ W, Q d B.card (deg G i) := by
  have hv := h.total
  have heq : (W.card:ℝ) + B.card = d+1 := by exact_mod_cast hv
  rw [h.deficit_real he,sum_mul,mul_sum]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨_,ha,hu⟩ := h.capacities he hi
  have ht := simple_Q (by omega : 7 ≤ B.card) ha hu (he i) (h.toBlock.even he) (by omega)
  rwa [show (d:ℝ)+1-B.card=W.card by linarith only [heq]] at ht

theorem deficit_move (he : EvenDegrees G) (hp : Above G p)
    (hd : 20 ≤ d) (hh : d+3 < 3*B.card) (hr : 2*d < 3*deficit G W d) :
    Descends G p S := by
  have ht := h.total
  have hr' : 2*(d+1) ≤ 3*deficit G W d := by
    obtain ⟨m,hm⟩ := h.even_deficit he
    omega
  have hu := large_R (show (20:ℝ) ≤ d by exact_mod_cast hd)
    (show 3*(W.card:ℝ) ≤ 2*d by exact_mod_cast (by omega : 3*W.card ≤ 2*d))
    (show 2*((d:ℝ)+1) ≤ 3*deficit G W d by exact_mod_cast hr')
    (by exact_mod_cast h.double_le he)
  have ha := (Profile.bounds (by omega : 16 ≤ d) (h.toBlock.even he)).AV
  have hx : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  apply h.remove he hp (by omega : 1 ≤ B.card) le_rfl
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (d:ℝ))
  linarith only [hu,h.deficit_lower he hd hh,mul_lt_mul_of_pos_left ha hx]

end TwinSet

end Schrijver.Loop
