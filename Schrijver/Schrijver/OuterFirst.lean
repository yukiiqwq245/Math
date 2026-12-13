import Schrijver.FullDelete
import Schrijver.Stage
import Schrijver.Half

/-! # Deleting a full vertex with at most one third open neighbours -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}


theorem partial_cost_half (he : EvenDegrees G) (hf : Full G S v)
    (hd : 18 ≤ d) (he' : Even d) (ht : 3*(opened G S v).card ≤ d) :
    cost G S v + log (H (deg G v)) ≤ -((opened G S v).card*beta d) := by
  rcases (opened G S v).eq_empty_or_nonempty with hh|hh
  · have hc := all_full_cost he hf
      (fun _ hi => opened_else hi (by simp [hh]))
    simpa only [hh,card_empty,Nat.cast_zero,zero_mul,neg_zero] using hc
  have hc := cost_subset he (opened_sub G S v) (fun _ hi hm => opened_else hi hm) hh
  rw [show size G S v = deg G v from hf,Nat.sub_self,zero_add] at hc
  have ht' : (0:ℝ) < (opened G S v).card := by exact_mod_cast card_pos.mpr hh
  refine hc.trans ((div_le_iff₀ ht').mpr ?_)
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  obtain ⟨h1,h2⟩ := mem_opened.mp hi
  have h3 := open_lt h2
  have h4 := size_pos h1
  rw [intensity_formula (a:=deg G i-1) h1 (by omega)]
  have hh' := half_neighbour hd he' ht h4 (by omega : size G S i ≤ deg G i-1)
  rw [W] at hh'
  linarith only [hh']

theorem full_half (he : EvenDegrees G) (hp : Above G p)
    (hv : v ∈ S) (hf : Full G S v) (hd : 18 ≤ d) (he' : Even d)
    (ht : 3*(opened G S v).card ≤ d) (hb : ∀ i ∈ S, size G S i ≤ d) :
    bar (deg G v) + deg G v * beta d ≤ gain G p S v := by
  have hh := gain_lb hp hv
  rw [term,if_pos (show size G S v = deg G v from hf),potential,Profile.h_val (he v),
    split_coeff] at hh
  have hc := partial_cost_half he hf hd he' ht
  have hu : (intact G S v).card * beta d ≤ ∑ i ∈ intact G S v, coeff G S i := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    obtain ⟨h1,h2⟩ := mem_intact.mp hi
    rw [coeff_full h2]
    exact beta_mono (nontrivial_deg he h1)
      (le_trans (le_of_eq (Eq.symm h2)) (hb _ (mem_near.mp h1).2.1)) (he i) he'
  have hn := sum_nonneg (s:=opened G S v) (f:=coeff G S)
    (fun _ hi => coeff_open_nn (mem_opened.mp hi).1 (mem_opened.mp hi).2)
  have hx : ((opened G S v).card:ℝ) + (intact G S v).card = deg G v := by
    exact_mod_cast (split_card G S v).trans hf
  linarith only [hh,hc,hu,hn,congrArg (fun x : ℝ => x * beta d) hx]

end Schrijver.Loop
