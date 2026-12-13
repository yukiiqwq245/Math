import Schrijver.Individual
import Schrijver.RadialCost
import Schrijver.ThirdParams
import Schrijver.ExtraZero

/-! # The third vertex has one full neighbour and otherwise three free slots -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}
variable {j : V} {m : Sys V} {r : ℕ} {x : ℝ}

structure Third (G : SimpleGraph V) (S : Finset V) (v j : V) (d : ℕ) : Prop where
  member : v ∈ S
  cap : deg G v = d
  lost : size G S v + 2 = d
  main : j ∈ near G S v
  full : Full G S j
  upper : deg G j ≤ d-2
  others : ∀ i ∈ (near G S v).erase j, deg G i ≤ d ∧ size G S i+2 = deg G i

variable {d : ℕ}
namespace Third
variable (h : Third G S v j d)
include h

theorem special : Special G S v j 3 := by
  refine ⟨h.main,?_,by decide,?_⟩
  · have h1 := q_size h.main
    have h2 : size G S j = deg G j := h.full
    omega
  · intro i hi
    have h1 := q_size (mem_erase.mp hi).2
    have h2 := (h.others _ hi).2
    omega

theorem least (he : EvenDegrees G) : 4 ≤ d := by
  have h1 := nontrivial_deg he h.main
  have h2 := h.upper
  omega

theorem erasure : ((near G S v).erase j).card + 1 = size G S v := by
  have h0 : 0 < size G S v := card_pos.mpr ⟨j,h.main⟩
  rw [card_erase_of_mem h.main,← size]
  omega

theorem point (hi : i ∈ (near G S v).erase j) :
    (size G S v:ℝ)*intensity G S v i/(↑(d-1:ℕ):ℝ) < 1 ∧
    Open.G ((size G S v:ℝ)*intensity G S v i/(↑(d-1:ℕ):ℝ))/size G S v ≤
      Open.pot (↑(d-1:ℕ)) (size G S v)/size G S v + coeff G S i := by
  obtain ⟨h1,h2⟩ := h.others i hi
  have hm := (mem_erase.mp hi).2
  have hs := size_pos hm
  have hl := h.lost
  have ho : ¬Full G S i := by unfold Full; omega
  have hg : size G S i ≤ deg G i - 1 := by omega
  have hz := Open.Z_le_half (show (1:ℝ) ≤ size G S i by exact_mod_cast hs)
    (show (size G S i:ℝ) ≤ (↑(deg G i-1:ℕ):ℝ) by exact_mod_cast hg)
  rw [intensity_formula (a:=deg G i-1) hm (by omega),coeff_open ho]
  refine ⟨?_,Open.vertex hs (by omega) (by omega) hg⟩
  have h3 : (size G S v:ℝ)+1 = (↑(d-1:ℕ):ℝ) := by
    exact_mod_cast (by omega : size G S v+1 = d-1)
  rw [← h3,div_lt_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α:=ℝ) (size G S v)),
    Nat.cast_nonneg (α:=ℝ) (size G S v)]

theorem total (he : EvenDegrees G) :
    (∑ i ∈ (near G S v).erase j, intensity G S v i) ≤
      ((↑(d-1:ℕ):ℝ)-2)^2/(3*↑(d-1:ℕ)) := by
  have hd := h.least he
  have hh (i) (hi : i ∈ (near G S v).erase j) :
      intensity G S v i ≤ ((↑(d-1:ℕ):ℝ)-2)/(3*↑(d-1:ℕ)) := by
    obtain ⟨ha,hb⟩ := h.others i hi
    have hm := (mem_erase.mp hi).2
    have hs := size_pos hm
    rw [intensity_formula (a:=deg G i-1) hm (by omega)]
    exact Deletion.cap_three (by omega) (by omega) hb hs
  have ht := sum_le_sum hh
  rw [sum_const,nsmul_eq_mul] at ht
  have h1 : (((near G S v).erase j).card:ℝ)+2=↑(d-1:ℕ) := by
    have := h.erasure
    have := h.lost
    exact_mod_cast (by omega : ((near G S v).erase j).card+2=d-1)
  rw [show (((near G S v).erase j).card:ℝ) = (↑(d-1:ℕ):ℝ)-2 by linarith only [h1],
    ← mul_div_assoc,← pow_two] at ht
  exact ht

end Third

end Schrijver.Loop
