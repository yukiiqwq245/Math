import Schrijver.MissingTriangle
import Schrijver.Prices
import Schrijver.Entry

/-! # Strict comparison for a missing triangle using the two adjacent prices -/
noncomputable section
namespace Schrijver.Triangle
open Real Finset
open scoped Classical

open Loop Scalar
variable {V : Type} [Fintype V] {a b c i j : V} {d : ℕ}
variable {H : SimpleGraph V} {W : Finset V}

def multiplier (d : ℕ) : ℝ := ((d:ℝ)/(d-1))/2

theorem multi_pos (hd : 4 ≤ d) : 0 < multiplier d := by
  have h : 4 ≤ (d:ℝ) := by exact_mod_cast hd
  exact div_pos (div_pos (by linarith) (by linarith)) (by norm_num)

theorem multi_factor (hd : 4 ≤ d) (he : Even d) (hp : price d ≤ price (d-2)) :
    multiplier d * factor d ≤ factor (d-2) := by
  have hh : 4 ≤ (d:ℝ) := by exact_mod_cast hd
  have hp' : 0 < (d:ℝ)-1 := by linarith
  have h1 := (prev_even hd he).2
  have h2 : (↑(d/2:ℕ):ℝ) = (↑((d-2)/2:ℕ):ℝ) + 1 := by
    exact_mod_cast (by omega : d/2 = (d-2)/2 + 1)
  rw [← Real.log_le_log_iff (mul_pos (multi_pos hd) (factor_pos he)) (factor_pos h1),
    log_mul (multi_pos hd).ne' (factor_pos he).ne',factor_log he,factor_log h1,
    scale_log,scale_log,multiplier,log_div (div_pos (by linarith) hp').ne' (by norm_num),h2]
  linarith only [hp,Angle.edge_two hd]

theorem strict_multi (hd : 4 ≤ d) :
    (d:ℝ)+2 < 8*((d:ℝ)-1)*multiplier d^3 := by
  have h : 4 ≤ (d:ℝ) := by exact_mod_cast hd
  have hp : 0 < (d:ℝ)-1 := by linarith
  rw [multiplier]
  field_simp
  linarith

theorem Missing.bound (h : Missing H W) (ht : W.card = 3)
    (hn : Fintype.card V = d+1) (hd : 4 ≤ d) (he : Even d)
    (hp : price d ≤ price (d-2)) : (epsilon H:ℝ) < target H := by
  have ht' : (0:ℝ) < tournament (d+1) := by
    rw [← factor_pow]
    exact pow_pos (factor_pos he) _
  have h0 : (0:ℝ) < 8*((d:ℝ)-1) := by linarith [show 4 ≤ (d:ℝ) by exact_mod_cast hd]
  have h1 : (epsilon H:ℝ) < multiplier d^3*tournament (d+1) := by
    apply lt_of_mul_lt_mul_left _ h0.le
    rw [h.exact_count ht hn (by omega),← mul_assoc]
    exact mul_lt_mul_of_pos_right (strict_multi hd) ht'
  refine h1.trans_le ?_
  have hm : (∏ i : V, (if i ∈ W then multiplier d else 1)) = multiplier d^3 := by
    rw [← prod_filter,show univ.filter (fun i => i ∈ W) = W by ext; simp,prod_const,ht]
  rw [← hm,← factor_pow,← hn,← card_univ,← prod_const (s:=(univ : Finset V)),← prod_mul_distrib,target]
  apply prod_le_prod
  · intro i _
    split
    · exact (mul_pos (multi_pos hd) (factor_pos he)).le
    · rw [one_mul]; exact (factor_pos he).le
  · intro i _
    rw [h.degrees ht hn]
    by_cases hi : i ∈ W
    · rw [if_pos hi,if_pos hi]
      exact multi_factor hd he hp
    · simp [hi]

end Schrijver.Triangle
