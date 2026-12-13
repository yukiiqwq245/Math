import Schrijver.Mixed
import Schrijver.FullMono
import Schrijver.Interpolation

/-! # Comparison and interpolation of the ordinary and mixed angular moments -/
noncomputable section
namespace Schrijver.Angle
open Real

theorem sin_le_rad {x : ℝ} (hx : 0 ≤ x) (t : ℝ) : sin t ≤ rad x t := by
  unfold rad
  apply le_sqrt_of_sq_le
  exact le_add_of_nonneg_right (by positivity)

theorem sin_le_blend {s : ℝ} (hu : s ≤ 1) (t : ℝ) : sin t ≤ blend s t := by
  unfold blend
  linarith only [mul_le_mul_of_nonneg_left (sin_le_rad (by norm_num : (0:ℝ) ≤ 1/2) t)
    (sub_nonneg.mpr hu)]

theorem blend_le_rad {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (t : ℝ) :
    blend s t ≤ rad ((1-s)/2) t := by
  let a := rad (1/2) t
  have hy : a^2 = sin t^2+1/2*cos t^2 := sq_sqrt (by positivity)
  have hv : 0 ≤ s*(1-s)*(sin t-a)^2 :=
    mul_nonneg (mul_nonneg hs (sub_nonneg.mpr hu)) (sq_nonneg _)
  apply le_sqrt_of_sq_le
  change (s*sin t + (1-s)*a)^2 ≤ _
  linarith only [hv,congrArg (fun r => (1-s)*r) hy]

def one (_ : ℝ) := (1:ℝ)

theorem plain_hyp {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ t, sin t ≤ f t) :
    MomentHyp one f := by
  refine ⟨continuous_const,hf,fun _ _ => zero_le_one,
    fun t ht => (sin_pos_of_mem_Ioo ht).le.trans (h t),?_⟩
  intro n
  refine (H_pos n).trans_le (mean_mono (by fun_prop) (by unfold one; fun_prop) ?_)
  intro t ht
  rw [one,one_mul]
  exact pow_le_pow_left₀ (sin_pos_of_mem_Ioo ht).le (h t) _

theorem rad_mom (t : ℕ) (x : ℝ) : mom one (rad x) t = angular t t x := by
  unfold angular kernel
  simp [mom,one,rad]

theorem blend_mom {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (n : ℕ) :
    W n ((1-s)/2) ≤ -log (mom one (blend s) n) := by
  have hp := (plain_hyp (blend_cont _) (sin_le_blend hu)).pos n
  rw [W,← rad_mom]
  apply neg_le_neg
  apply log_le_log hp
  have hf := blend_cont s
  have hg := rad_cont ((1-s)/2)
  apply mean_mono (by unfold one; fun_prop) (by unfold one; fun_prop)
  intro t ht
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    ((sin_pos_of_mem_Ioo ht).le.trans (sin_le_blend hu t)) (blend_le_rad hs hu t) _) zero_le_one

theorem W_interpolate {x p q : ℝ} (hx : 0 ≤ x) {a b i : ℕ}
    (ha : p+a*q < W a x) (hb : p+b*q < W b x)
    (hl : a ≤ i) (hr : i ≤ b) : p+i*q < W i x := by
  have hv := plain_hyp (rad_cont x) (sin_le_rad hx)
  simp only [W, ← rad_mom] at ha hb ⊢
  exact interpolate hv ha hb hl hr

theorem blend_interpolate {s p q : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) {b i : ℕ}
    (ha : p+2*q < -log (Deletion.mixture s)) (hb : p+b*q < W b ((1-s)/2))
    (hl : 2 ≤ i) (hr : i ≤ b) : p+i*q < -log (mom one (blend s) i) := by
  have hv := plain_hyp (blend_cont _) (sin_le_blend hu)
  apply interpolate hv _ (hb.trans_le (blend_mom hs hu b)) hl hr
  simpa only [mom,one,one_mul,blend_second,Nat.cast_ofNat] using ha

end Schrijver.Angle
