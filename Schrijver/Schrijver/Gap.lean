import Schrijver.TurnIntegral

/-! # A one-dimensional bound for the cost of an extreme pair -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


def gapWeight (b : ℕ) (linked : Prop) (t : ℝ) :=
  (if linked then |cos t| else 1) * (1 - |cos t|)^b

theorem gapWeight_nn (b : ℕ) (p : Prop) (t : ℝ) : 0 ≤ gapWeight b p t :=
  mul_nonneg (by split <;> positivity) (pow_nonneg (sub_nonneg.mpr (abs_cos_le_one _)) _)

theorem gapWeight_le (b : ℕ) (p : Prop) (t : ℝ) : gapWeight b p t ≤ 1 := by
  have hh : 0 ≤ 1 - |cos t| := sub_nonneg.mpr (abs_cos_le_one _)
  unfold gapWeight
  exact mul_le_one₀ (by split; exact abs_cos_le_one _; exact le_rfl) (pow_nonneg hh _)
    (pow_le_one₀ hh (sub_le_self _ (abs_nonneg _)))

theorem gapWeight_cont (b : ℕ) (p : Prop) : Continuous (gapWeight b p) := by
  unfold gapWeight
  split <;> fun_prop

theorem gapWeight_period (b : ℕ) (p : Prop) : Function.Periodic (gapWeight b p) π := by
  intro x
  simp [gapWeight,cos_add_pi]

theorem even_average {g : ℝ → ℝ} (hg : Continuous g) (he : ∀ x, g (-x) = g x) :
    (∫ t, g t ∂uniform) = 2/π * (∫ t in (0:ℝ)..π/2, g t) := by
  have hh := intervalIntegral.integral_comp_neg (a:=0) (b:=π/2) g
  simp_rw [he,neg_zero] at hh
  rw [integral_uniform,← intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable _ 0) (hg.intervalIntegrable 0 _),← hh]
  ring

def area (b : ℕ) (t : ℝ) := sin t * (1 - cos t)^b

theorem area_integral (b : ℕ) : (∫ t in (0:ℝ)..π/2, area b t) = 1/((b:ℝ)+1) := by
  let p := fun t => (1-cos t)^(b+1) / ((b:ℝ)+1)
  have h (t : ℝ) : HasDerivAt p (area b t) t := by
    have hd := ((((hasDerivAt_cos t).const_sub 1).pow (b+1)).div_const ((b:ℝ)+1))
    unfold p area
    convert! hd using 1
    rw [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    ((show Continuous (area b) by unfold area; fun_prop).intervalIntegrable _ _)]
  simp [p]

theorem area_edge (b : ℕ) :
    (∫ t in (0:ℝ)..π/2, cos t * area b t) =
    1 / (((b:ℝ)+1) * (b+2)) := by
  have he (t : ℝ) : cos t*area b t = area b t-area (b+1) t := by
    unfold area
    rw [pow_succ]
    ring
  have h (k : ℕ) : Continuous (area k) := by unfold area; fun_prop
  simp_rw [he]
  rw [intervalIntegral.integral_sub ((h _).intervalIntegrable _ _) ((h _).intervalIntegrable _ _),
    area_integral,area_integral,Nat.cast_succ]
  field_simp
  ring

def gapCost (b : ℕ) (p : Prop) :=
  2/π * (if p then 1 / ((b:ℝ)*(b+1)) else 1/b)

theorem gapCost_nn (b : ℕ) (p : Prop) : 0 ≤ gapCost b p := by
  unfold gapCost
  split <;> positivity

theorem gapWeight_bound (b : ℕ) (p : Prop) {t : ℝ} (ht : t ∈ Set.Icc 0 (π/2)) :
    gapWeight (b+1) p t ≤ (if p then cos t else 1) * area b t := by
  have hc := cos_nonneg_of_mem_Icc (x:=t) ⟨by linarith [ht.1,pi_pos],ht.2⟩
  have hs := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2,pi_pos])
  have h : 1 - cos t ≤ sin t := by nlinarith [sin_sq_add_cos_sq t,mul_nonneg hs hc]
  rw [gapWeight,abs_of_nonneg hc,pow_succ',area]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h
    (pow_nonneg (sub_nonneg.mpr (cos_le_one _)) _)) (by split <;> positivity)

theorem gapWeight_mean {b : ℕ} (hb : 0 < b) (p : Prop) :
    (∫ t, gapWeight b p t ∂uniform) ≤ gapCost b p := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  have hg := gapWeight_cont (k+1) p
  have hh : Continuous (fun t => (if p then cos t else 1)*area k t) := by
    unfold area
    split <;> fun_prop
  rw [even_average hg (fun x => by simp [gapWeight]),gapCost]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (intervalIntegral.integral_mono_on (by linarith [pi_pos] : (0:ℝ) ≤ π/2)
    (hg.intervalIntegrable _ _) (hh.intervalIntegrable _ _) (fun _ => gapWeight_bound k p)) ?_
  by_cases hp : p
  · simp only [if_pos hp,area_edge,Nat.cast_succ]
    rw [show (k:ℝ)+1+1 = k+2 by ring]
  · simp only [if_neg hp,one_mul,area_integral,Nat.cast_succ,le_refl]

end Schrijver.Circular
