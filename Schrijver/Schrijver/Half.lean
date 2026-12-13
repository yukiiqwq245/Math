import Schrijver.HalfStep

/-! # The case of an exterior open neighbour in Section 6 -/
noncomputable section
namespace Schrijver.Angle
open Real Scalar Wallis

theorem W_zero (x : ℝ) : W 0 x = 0 := by
  rw [W,← rad_mom,mom]
  simp only [one,pow_zero,mul_one,mean_const,log_one,neg_zero]

theorem W_linear {a b i : ℕ} {x p q : ℝ} (hx : 0 ≤ x)
    (ha : p+a*q ≤ W a x) (hb : p+b*q ≤ W b x)
    (hl : a ≤ i) (hr : i ≤ b) : p+i*q ≤ W i x := by
  by_contra! h
  let k := (p+i*q-W i x)/2
  have h1 : 0 < k := by unfold k; linarith
  have h2 := W_interpolate (p:=p-k) (q:=q) hx
    (by linarith : p-k+a*q < W a x) (by linarith : p-k+b*q < W b x) hl hr
  unfold k at h2
  linarith

theorem decreasing {v u : ℝ} (hu : 18 ≤ u) (hv : u ≤ v) :
    (log v/2+C)/v ≤ (log u/2+C)/u := by
  have hp : 0 < u := by linarith
  have hq : 0 < v := by linarith
  have h0 : 1/2 ≤ log u/2+C := by linarith [(Est.range18 hu).1,Est.C_range.1]
  have hh := (le_div_iff₀ hp).mp (Est.tangent hq hp)
  rw [div_le_div_iff₀ hq hp]
  linarith only [hh,mul_le_mul_of_nonneg_right h0 (sub_nonneg.mpr hv)]

theorem half_aux {t d : ℕ} (hd : 18 ≤ d) (he : Even d)
    (ht : 6 ≤ t) (hb : 3*t ≤ d) : t*beta d < W t (1/2) := by
  have h : 18 ≤ 3*(t:ℝ) := by exact_mod_cast (by omega : 18 ≤ 3*t)
  have hp : 0 < (t:ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hq : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hb' : 3*(t:ℝ) ≤ d := by exact_mod_cast hb
  have hu : beta d < (log d/2+C)/d :=
    (lt_div_iff₀ hq).mpr (by linarith [Profile.upper_B hd he])
  calc
    _ < (t:ℝ)*((log (3*t)/2+C)/(3*t)) :=
      mul_lt_mul_of_pos_left (hu.trans_le (decreasing h hb')) hp
    _ = log (3*(t:ℝ))/6 + C/3 := by field_simp; ring
    _ < _ := half_large ht

theorem half {t d : ℕ} (hd : 18 ≤ d) (he : Even d) (hb : 3*t ≤ d) :
    t*beta d ≤ W t (1/2) := by
  rcases le_total 6 t with h|h
  · exact (half_aux hd he h hb).le
  · have hh := half_aux hd he (le_refl 6) (by omega)
    have h0 := W_linear (a:=0) (b:=6) (p:=0) (q:=beta d)
      (by norm_num : (0:ℝ) ≤ 1/2) (by simp [W_zero]) (by simpa using hh.le) (Nat.zero_le t) h
    simpa only [zero_add] using h0

theorem W_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (t : ℕ) : W t y ≤ W t x := by
  rw [W,W]
  apply neg_le_neg
  apply log_le_log (angular_pos le_rfl hx)
  rw [← rad_mom,← rad_mom]
  have hx1 := rad_cont x
  have hy1 := rad_cont y
  apply mean_mono (by unfold one; fun_prop) (by unfold one; fun_prop)
  intro s _
  unfold rad one
  gcongr

theorem half_neighbour {d t B s : ℕ} (hd : 18 ≤ d) (he : Even d) (ht : 3*t ≤ d)
    (hs : 1 ≤ s) (hb : s ≤ B) : t*beta d ≤ W t (Open.Z B s) := by
  have h0 : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have h1 : (s:ℝ) ≤ B := by exact_mod_cast hb
  exact (half hd he ht).trans (W_mono (Open.Z_nn h0 h1) (Open.Z_le_half h0 h1) _)

end Schrijver.Angle
