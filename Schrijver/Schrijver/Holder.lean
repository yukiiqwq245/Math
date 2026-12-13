import Schrijver.Interpolation

/-! # A finite-factor Holder inequality for angular integrals -/
noncomputable section
namespace Schrijver.Angle
open Real Finset
open scoped Classical

variable {ι : Type} {N : Finset ι} {z : ι → ℝ} {p : ℝ}

theorem log_amgm (hp : 0 < p) (hz : ∀ i ∈ N, 0 < z i)
    (h : (N.card:ℝ)*log p = ∑ i ∈ N, log (z i)) :
    (N.card:ℝ)*p ≤ ∑ i ∈ N, z i := by
  have hh (i : ι) (hi : i ∈ N) :
      p*(log (z i)-log p) ≤ z i - p := by
    have hu := log_le_sub_one_of_pos (div_pos (hz i hi) hp)
    rw [log_div (hz _ hi).ne' hp.ne',div_sub_one hp.ne',le_div_iff₀ hp] at hu
    linarith only [hu]
  have he := sum_le_sum hh
  rw [← mul_sum,sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    ← h,sub_self,mul_zero] at he
  exact sub_nonneg.mp he

theorem norm_point {w : ℝ} {a M : ι → ℝ} (hn : N.Nonempty)
    (hw : 0 < w) (ha : ∀ i ∈ N, 0 < a i) (hm : ∀ i ∈ N, 0 < M i) :
    (N.card:ℝ)*((w*∏ i ∈ N, a i)/exp ((∑ i ∈ N, log (M i))/N.card)) ≤
    ∑ i ∈ N, (w*a i^N.card)/(M i) := by
  have ht : 0 < (N.card:ℝ) := by exact_mod_cast card_pos.mpr hn
  have hp := prod_pos ha
  refine log_amgm (by positivity) (fun i hi => div_pos (mul_pos hw (pow_pos (ha i hi) _)) (hm _ hi)) ?_
  have h (i : ι) (hi : i ∈ N) :
      log (w*a i^N.card/M i) = log w+(N.card:ℝ)*log (a i)-log (M i) := by
    rw [log_div (mul_pos hw (pow_pos (ha i hi) _)).ne' (hm i hi).ne',
      log_mul hw.ne' (pow_pos (ha i hi) _).ne',log_pow]
  rw [log_div (by positivity) (by positivity),log_exp,log_mul hw.ne' hp.ne',
    log_prod (fun i hi => (ha i hi).ne'),sum_congr rfl h,sum_sub_distrib,
    sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  field_simp

theorem mean_div {f : ℝ → ℝ} (c : ℝ) :
    mean (fun x => f x / c) = mean f / c := by
  simp only [div_eq_inv_mul,mean_mul]

theorem holder {w : ℝ → ℝ} {f : ι → ℝ → ℝ} (hn : N.Nonempty)
    (hc : Continuous w) (hw : ∀ x ∈ Set.Ioo 0 π, 0 < w x)
    (hf : ∀ i, Continuous (f i))
    (hp : ∀ i ∈ N, ∀ x ∈ Set.Ioo 0 π, 0 < f i x)
    (hm : ∀ i ∈ N, 0 < mom w (f i) N.card) :
    mean (fun x => w x * ∏ i ∈ N, f i x) ≤
      exp ((∑ i ∈ N, log (mom w (f i) N.card))/N.card) := by
  let M (i : ι) := mom w (f i) N.card
  let b := exp ((∑ i ∈ N, log (M i))/N.card)
  have hb : 0 < b := exp_pos _
  have ht : 0 < (N.card:ℝ) := by exact_mod_cast card_pos.mpr hn
  have hh (i : ι) :
      Continuous (fun x => w x*(f i x)^N.card / M i) :=
    (hc.mul ((hf i).pow _)).div_const _
  have hu : Continuous (fun x => (N.card:ℝ)*((w x*∏ i ∈ N, f i x)/b)) :=
    continuous_const.mul ((hc.mul (continuous_finsetProd _ (fun i _ => hf i))).div_const _)
  have h := mean_mono hu (continuous_finsetSum _ (fun i _ => hh i))
    (fun x hx => norm_point hn (hw x hx) (fun i hi => hp i hi x hx) hm)
  rw [mean_mul,mean_div,mean_sum _ _ hh] at h
  have h1 (i : ι) (hi : i ∈ N) : mean (fun x => w x*(f i x)^N.card/M i) = 1 := by
    rw [mean_div]
    exact div_self (hm i hi).ne'
  rw [sum_congr rfl h1,sum_const,nsmul_eq_mul,mul_one] at h
  exact (div_le_one hb).mp (le_of_mul_le_mul_left (by simpa only [mul_one] using h) ht)

end Schrijver.Angle
