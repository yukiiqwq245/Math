import Schrijver.Diagonal
import Schrijver.Slope

/-! # The second direction of the ordinary-degree reduction -/
noncomputable section
namespace Schrijver.Open

theorem cost_grow {D n z : ℝ} (hn : 2 ≤ n) (hd : n ≤ D)
    (hu : z < 1) (hz : Z D n ≤ z) :
    weight (D+2-n) * Z D n / (2*D*(D-1)) ≤ cost (D-1) (n-1) z - cost D n z := by
  let c := Z D n
  let w := weight (D+2-n)
  have hp : 0 < D := by linarith
  have hp' : 0 < D-1 := by linarith
  have hc : 0 ≤ c := Z_nn (by linarith) hd
  have hw : 0 < w := weight_pos (by linarith)
  let f := fun t => cost (D-1) (n-1) t - cost D n t
  have inc : f c ≤ f z := by
    apply LogBounds.from_derivative hz
    intro t ht
    have ht0 : 0 ≤ t := hc.trans ht.1
    have ht1 := ht.2.trans_lt hu
    have h1 : 0 < D-n*t := by nlinarith
    have h2 : 0 < D-1-(n-1)*t := by nlinarith
    exact ⟨_,slope hn hd ht0 ht1,
      div_nonneg (by linarith) (by positivity)⟩
  have lin : f 0 - w/(2*D*(D-1))*0 ≤ f c - w/(2*D*(D-1))*c := by
    apply LogBounds.from_derivative (f := fun t => f t - w/(2*D*(D-1))*t) hc
    intro t ht
    have ht0 := ht.1
    have ht1 := (ht.2.trans hz).trans_lt hu
    have h1 : 0 < D-n*t := by nlinarith
    have h2 : 0 < D-1-(n-1)*t := by nlinarith
    refine ⟨_, (slope hn hd ht0 ht1).sub ((hasDerivAt_id' t).const_mul
      (w/(2*D*(D-1)))),?_⟩
    rw [mul_one,sub_nonneg,div_le_div_iff₀ (by positivity) (by positivity)]
    have he : w*(D-n*t) ≤ D*(1-t) := ratio_slope hn hd ht.2
    have hv : D-1-(n-1)*t ≤ D-1 := by nlinarith
    have hs := mul_le_mul he hv h2.le (mul_nonneg hp.le (by linarith))
    linarith only [hs]
  have h0 : f 0 = 0 := by simp [f,cost]
  change w*c/(2*D*(D-1)) ≤ f z
  rw [← div_mul_eq_mul_div]
  linarith only [h0,lin,inc]

theorem avg_shift {D : ℝ} {m : ℕ} (hm : 1 ≤ (m:ℝ)) (hd : (m:ℝ)+1 ≤ D) :
    avg (D-1) m - avg D (m+1) ≤
      weight (D+2-(m+1)) * Z D (m+1) / (2*D*(D-1)) := by
  let q := D+2-((m:ℝ)+1)
  have hq : 2 ≤ q := by unfold q; linarith
  have hq0 : 0 < q := by linarith
  have hp : 0 < D := by linarith
  have hp' : 0 < D-1 := by linarith
  have hm0 : 0 < (m:ℝ) := by linarith
  have hg := nn (by positivity : 0 ≤ 1/q) ((div_lt_one hq0).mpr (by linarith))
  refine (shift_avg hm hd).trans ((mul_le_mul_of_nonneg_left
    (large_row hm hd) (by positivity : 0 ≤ 2/D)).trans ?_)
  rw [Z, add_sub_cancel_right]
  change 2/D*(G (1/q)*((m:ℝ)-1)/(3*(D-1)^2)) ≤ weight q*(m/(D*q))/(2*D*(D-1))
  have hs : D*((m:ℝ)-1) ≤ m*(D-1) := by linarith
  have h1 := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4*q*G (1/q) by positivity)
  have h2 := mul_le_mul_of_nonneg_right (weight_G hq)
    (show 0 ≤ (m:ℝ)*(D-1) by positivity)
  field_simp
  linarith only [h1,h2]

theorem shift {D z : ℝ} {m : ℕ} (hm : 1 ≤ (m:ℝ)) (hd : (m:ℝ)+1 ≤ D)
    (hu : z < 1) (hz : Z D (m+1) ≤ z) :
    excess D (m+1) z ≤ excess (D-1) m z := by
  have ha := (avg_shift hm hd).trans (cost_grow (by linarith) hd hu hz)
  rw [add_sub_cancel_right] at ha
  rw [excess,excess,Nat.cast_succ]
  linarith only [ha]

end Schrijver.Open
