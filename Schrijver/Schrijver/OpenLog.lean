import Schrijver.LogBounds

/-! # Elementary comparisons for the open-vertex potential

We use two tangent bounds on one logarithm. Their application to a
quotient yields a difference bound with no Bernoulli estimate.
-/
noncomputable section
namespace Schrijver.Open
open Real

def G (x : ℝ) : ℝ := - log (1-x) / 2

@[simp] theorem G_zero : G 0 = 0 := by simp [G]

theorem deriv_G {x : ℝ} (hx : x < 1) :
    HasDerivAt G (1/(2*(1-x))) x := by
  have hp : 0 < 1-x := by linarith
  have hg := ((((hasDerivAt_id' x).const_sub 1).log hp.ne').neg.div_const 2)
  unfold G
  convert! hg using 1
  field_simp

theorem tangent {x y : ℝ} (hx : x < 1) (hy : y < 1) :
    2*(G x-G y) ≤ (x-y)/(1-x) := by
  have hp : 0 < 1-x := by linarith
  have hq : 0 < 1-y := by linarith
  have h := log_le_sub_one_of_pos (div_pos hq hp)
  rw [log_div hq.ne' hp.ne',div_sub_one hp.ne'] at h
  rw [show 1-y-(1-x) = x-y by ring] at h
  unfold G
  linarith

theorem support {x y : ℝ} (hx : x < 1) (hy : y < 1) :
    (x-y)/(1-y) ≤ 2*(G x-G y) := by
  have h := tangent hy hx
  rw [show y-x = -(x-y) by ring,neg_div] at h
  linarith

theorem inc {x y : ℝ} (h : x ≤ y) (hy : y < 1) : G x ≤ G y := by
  have hp : 0 < 1-x := by linarith
  unfold G
  linarith [log_le_log (by linarith : 0 < 1-y) (by linarith : 1-y ≤ 1-x)]

theorem nn {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) : 0 ≤ G x :=
  G_zero ▸ inc hx hu

theorem positive {x : ℝ} (hx : 0 < x) (hu : x < 1) : 0 < G x := by
  have := support hu zero_lt_one
  rw [G_zero,sub_zero,sub_zero,div_one] at this
  linarith

theorem lower {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) : x/(2-x) ≤ G x := by
  have hp : 0 < 1-x := by linarith
  have h := LogBounds.lower (show 1 ≤ (1-x)⁻¹ by rw [one_le_inv₀ hp]; linarith)
  have eq : 2*((1-x)⁻¹-1)/((1-x)⁻¹+1) = 2*(x/(2-x)) := by
    have hu' : 0 < 2-x := by linarith
    field_simp
    ring
  rw [eq,log_inv] at h
  unfold G
  linarith

theorem chord {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y < 1) :
    y*G x ≤ x*G y := by
  have h1 := tangent (h.trans_lt hy) zero_lt_one
  rw [G_zero,sub_zero,sub_zero] at h1
  have h2 := support hy (h.trans_lt hy)
  have h3 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr h)
  have h4 := mul_le_mul_of_nonneg_left h2 hx
  rw [← mul_div_assoc,mul_comm (y-x) x] at h3
  rw [← mul_div_assoc] at h4
  linarith only [h3,h4]

theorem dilate {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : y < 1)
    (_hr : 0 ≤ r) (hv : r ≤ 1) (h : x ≤ r*y) : G x ≤ r*G y := by
  have h1 := h.trans (mul_le_of_le_one_left hy hv)
  rcases hy.eq_or_lt with e|p
  · rw [← e, G_zero,mul_zero]
    rw [← e] at h1
    rw [h1.antisymm hx,G_zero]
  · apply le_of_mul_le_mul_left _ p
    exact (chord hx h1 hu).trans (by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_right h (nn hy hu) |>.trans_eq (by ring))

def F (r x : ℝ) := G x-G (r*x)

theorem difference {r x u : ℝ} (hx : x < 1) (hu : u < 1) (hrx : r*x < 1)
    (hru : r*u < 1) :
    2*(F r x-F r u) = log (((1-u)*(1-r*x))/((1-x)*(1-r*u))) := by
  have a : 0 < 1-x := by linarith
  have b : 0 < 1-u := by linarith
  have c : 0 < 1-r*x := by linarith
  have d : 0 < 1-r*u := by linarith
  rw [log_div (mul_pos b c).ne' (mul_pos a d).ne',log_mul b.ne' c.ne',log_mul a.ne' d.ne']
  unfold F G
  ring

theorem F_upper {r x u : ℝ} (hx : x < 1) (hu : u < 1) (hrx : r*x < 1)
    (hru : r*u < 1) :
    2*(F r x-F r u) ≤ (1-r)*(x-u)/((1-x)*(1-r*u)) := by
  have a : 0 < 1-x := by linarith
  have b : 0 < 1-u := by linarith
  have c : 0 < 1-r*x := by linarith
  have d : 0 < 1-r*u := by linarith
  rw [difference hx hu hrx hru]
  refine (log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [div_sub_one (mul_pos a d).ne']
  exact le_of_eq (by ring)

theorem F_lower {r x u : ℝ} (hx : x < 1) (hu : u < 1) (hrx : r*x < 1)
    (hru : r*u < 1) :
    (1-r)*(x-u)/((1-u)*(1-r*x)) ≤ 2*(F r x-F r u) := by
  have h := F_upper hu hx hru hrx
  rw [show u-x = -(x-u) by ring,mul_neg,neg_div] at h
  linarith only [h]

theorem scaled_lt {r x : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1) (hx : x < 1) : r*x < 1 := by
  rcases hr.eq_or_lt with e|h
  · rw [← e,zero_mul]; norm_num
  exact (mul_lt_of_lt_one_right h hx).trans_le hs

theorem F_inc {x u r : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1) (h : u ≤ x) (hx : x < 1) :
    F r u ≤ F r x := by
  have hu := h.trans_lt hx
  have ha := scaled_lt hr hs hx
  have h0 : 0 ≤ (1-r)*(x-u)/((1-u)*(1-r*x)) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr h))
      (mul_nonneg (sub_nonneg.mpr hu.le) (sub_nonneg.mpr ha.le))
  linarith only [h0,F_lower hx hu ha (scaled_lt hr hs hu)]

end Schrijver.Open
