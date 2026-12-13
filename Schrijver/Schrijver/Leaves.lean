import Schrijver.FullPair

/-! # A maximum ordinary degree of two in a graph with free ends -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}

theorem leaf_cost (he : EvenDegrees G) (hf : Full G S v) (hd : deg G v = 2)
    (hn : (opened G S v).Nonempty) (hl : ∀ i ∈ opened G S v, size G S i < deg G v) :
    cost G S v + log (H (deg G v)) < -((opened G S v).card * beta (deg G v)) := by
  have hm : (opened G S v).card ≤ 2 := (card_le_card (opened_sub G S v)).trans_eq
    ((show size G S v = deg G v from hf).trans hd)
  have ht := card_pos.mpr hn
  by_cases hc : (opened G S v).card = 1
  · refine (single_cost he hf hc).trans_lt ?_
    rw [hc,Nat.cast_one,hd,at_two.2.2.1]
    have h : 2 < (4/3:ℝ)^3 := by norm_num
    have h1 := Real.log_lt_log (by norm_num) h
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith only [h1]
  · have h2 : (opened G S v).card = 2 := by omega
    have hh := cost_subset he (opened_sub G S v) (fun _ hi hn' => opened_else hi hn') hn
    rw [show size G S v = deg G v from hf,Nat.sub_self,zero_add,h2] at hh
    have hz (i : V) (hi : i ∈ opened G S v) :
        log (angular 2 2 (intensity G S v i)) = -log 2 := by
      have hu := (mem_opened.mp hi).1
      have h3 := hl i hi
      have h4 := size_pos hu
      have h5 := nontrivial_deg he hu
      rw [intensity_formula (a:=deg G i-1) hu (by omega),
        show size G S i = 1 by omega,Nat.cast_one,Open.Z_one]
      have h6 := Wtwo (show (0:ℝ) ≤ 0 from le_rfl)
      simp only [W,add_zero,div_one] at h6
      linarith only [h6]
    rw [sum_congr rfl hz,sum_const,nsmul_eq_mul,h2] at hh
    refine hh.trans_lt ?_
    rw [hd,h2,at_two.2.2.1]
    push_cast
    linarith only [log_two_gt_d9]

theorem with_open_two (he : EvenDegrees G) (hp : Above G p) (hv : v ∈ S)
    (hf : Full G S v) (hd : deg G v = 2) (hn : (opened G S v).Nonempty)
    (hm : ∀ i ∈ near G S v, Full G S i → deg G i ≤ deg G v)
    (hl : ∀ i ∈ opened G S v, size G S i < deg G v) : 0 < gain G p S v := by
  have h1 := full_subset he hp hv hf (opened_sub G S v)
    (fun i hi ho => ⟨opened_else hi ho,hm i hi (opened_else hi ho)⟩)
  have h2 := leaf_cost he hf hd hn hl
  have h3 := sum_nonneg (s:=opened G S v) (f:=coeff G S)
    (fun _ hi => coeff_open_nn (mem_opened.mp hi).1 (mem_opened.mp hi).2)
  rw [show alpha (deg G v) = 0 by rw [hd,at_two.1],sum_sub_distrib,sum_const,nsmul_eq_mul] at h1
  linarith only [h1,h2,h3]

end Schrijver.Loop
