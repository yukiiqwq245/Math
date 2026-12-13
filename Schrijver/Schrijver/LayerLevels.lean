import Schrijver.LevelLength

/-! # Layer cake on the half-period and convexity of logarithmic slices -/
noncomputable section
namespace Schrijver.Marginal
open Real Finset
open scoped Classical

open MeasureTheory
open scoped ENNReal
open Schrijver.Circular

variable {f g h : ℝ → ℝ} {a b t x y A B C : ℝ}

def MixBound (a b x y t : ℝ) :=
  0 < x → 0 < y → 0 < t ∧ a * log x + b * log y ≤ log t

def Slice (f : ℝ → ℝ) := ∀ (x y a b : ℝ), 0 < a → 0 < b → a+b = 1 →
  MixBound a b (f x) (f y) (f (a*x+b*y))

structure Test (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  nn : ∀ x, 0 ≤ f x
  bd : ∃ M, ∀ x, f x ≤ M

def highSet (f : ℝ → ℝ) (t : ℝ) := {x | t ≤ f x} ∩ interval

def amount (f : ℝ → ℝ) (t : ℝ) := uniform.real {x | t ≤ f x}

theorem Test.int (hf : Test f) : Integrable f uniform := by
  obtain ⟨M,hM⟩ := hf.bd
  refine Integrable.of_bound hf.meas.aestronglyMeasurable M (Filter.Eventually.of_forall ?_)
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (hf.nn x)]
  exact hM x

theorem volume_amount (hf : Measurable f) (t : ℝ) :
    amount f t = volume.real (highSet f t) / π := by
  rw [amount,Measure.real_def,uniform,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply (measurableSet_le measurable_const hf),ENNReal.toReal_mul,
    ENNReal.toReal_inv,ENNReal.toReal_ofReal pi_pos.le,div_eq_inv_mul]
  rfl

theorem amount_int (f : ℝ → ℝ) :
    Integrable (amount f) (volume.restrict (Set.Ioo 0 1)) := by
  have hm : Antitone (amount f) :=
    fun _ _ h => measureReal_mono (fun _ hu => h.trans hu)
  apply Integrable.of_bound hm.measurable.aestronglyMeasurable 1
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ amount f t from measureReal_nonneg)]
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

theorem Test.layers (hf : Test f) (hh : ∀ x ∈ interval, f x ≤ 1) :
    (∫ x, f x ∂uniform) = ∫ t in Set.Ioo (0:ℝ) 1, amount f t := by
  rw [hf.int.integral_eq_integral_Ioc_meas_le (M:=1)
    (Filter.Eventually.of_forall hf.nn) (by
      filter_upwards [ae_uniform] with x hx
      exact hh x hx),Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rfl

theorem blend_lower (ha : 0 < a) (hb : 0 < b) (he : a+b = 1)
    (ht : 0 < t) (hx : t ≤ x) (hy : t ≤ y) (hh : MixBound a b x y C) :
    t ≤ C := by
  obtain ⟨hp,hq⟩ := hh (ht.trans_le hx) (ht.trans_le hy)
  apply (log_le_log_iff ht hp).mp
  exact le_trans (by rw [← add_mul,he,one_mul]) ((add_le_add
    (mul_le_mul_of_nonneg_left (log_le_log ht hx) ha.le)
    (mul_le_mul_of_nonneg_left (log_le_log ht hy) hb.le)).trans hq)

theorem level_convex (hf : Slice f) (ht : 0 < t) : Convex ℝ (highSet f t) := by
  intro x hx y hy a b ha hb he
  rcases ha.eq_or_lt with ha|ha
  · subst a
    rw [zero_add] at he
    simpa [he] using hy
  rcases hb.eq_or_lt with hb|hb
  · subst b
    rw [add_zero] at he
    simpa [he] using hx
  exact ⟨blend_lower ha hb he ht hx.1 hy.1 (hf _ _ _ _ ha hb he),
    blend_mem hx.2 hy.2 ha.le hb.le he⟩

end Schrijver.Marginal
