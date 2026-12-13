import Schrijver.Central
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The normalized angular integral and its mixed moments

Angles have been translated by π/2. Thus sin on [0,π] is the
nonnegative cosine of the paper. Only even powers of cos occur.
-/
noncomputable section
namespace Schrijver.Angle
open Real Finset MeasureTheory
open Binomial

def mean (f : ℝ → ℝ) : ℝ := (∫ t in (0:ℝ)..π, f t) / π
def H (d : ℕ) : ℝ := mean fun t => sin t ^ d
def mixed (p j : ℕ) : ℝ := mean fun t => sin t ^ p * cos t ^ (2*j)

theorem mean_const (a : ℝ) : mean (fun _ => a) = a := by
  simp [mean,intervalIntegral.integral_const,smul_eq_mul,pi_ne_zero]

theorem mean_mul (a : ℝ) (f : ℝ → ℝ) :
    mean (fun t => a*f t) = a*mean f := by
  rw [mean,mean,intervalIntegral.integral_const_mul,mul_div_assoc]

theorem mean_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    mean (fun t => f t - g t) = mean f - mean g := by
  rw [mean,mean,mean,intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _),sub_div]

theorem mean_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    mean (fun t => f t + g t) = mean f + mean g := by
  rw [mean,mean,mean,intervalIntegral.integral_add (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _),add_div]

theorem mean_sum {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) :
    mean (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, mean (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mean_const]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    rw [mean_add (hf i) (continuous_finsetSum _ (fun j _ => hf j)),ih]

theorem mean_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ Set.Ioo 0 π, f x ≤ g x) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on_of_le_Ioo pi_pos.le
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) h) pi_pos.le

@[simp] theorem H_zero : H 0 = 1 := by simp [H,mean_const]

theorem H_pos (d : ℕ) : 0 < H d :=
  div_pos (integral_sin_pow_pos _) pi_pos

theorem H_step (d : ℕ) : H (d+2) = ((d:ℝ)+1)/(d+2:ℝ)*H d := by
  rw [H,mean,H,mean,integral_sin_pow]
  simp only [sin_zero,sin_pi,zero_pow (Nat.succ_ne_zero d),zero_mul,sub_zero,
    zero_div,zero_add,mul_div_assoc]

theorem H_even (m : ℕ) : H (2*m) = c m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,H_step,ih]
    push_cast
    rw [div_mul_eq_mul_div,div_eq_iff (by positivity)]
    linarith only [c_step m]

theorem H_one : H 1 = 2/π := by
  norm_num [H,mean,integral_sin]

theorem H_two : H 2 = 1/2 := by
  rw [show 2 = 0+2 by rfl,H_step,H_zero]
  norm_num

@[simp] theorem mixed_zero (p : ℕ) : mixed p 0 = H p := by simp [mixed,H]

theorem mixed_step (p j : ℕ) :
    ((p:ℝ)+1)*mixed p (j+1) = (2*(j:ℝ)+1)*mixed (p+2) j := by
  let f := fun t : ℝ => sin t ^ (p+1) * cos t ^ (2*j+1)
  let a := fun t : ℝ => ((p:ℝ)+1)*(sin t^p * cos t^(2*(j+1)))
  let b := fun t : ℝ => (2*(j:ℝ)+1)*(sin t^(p+2) * cos t^(2*j))
  have h1 : Continuous a := by unfold a; fun_prop
  have h2 : Continuous b := by unfold b; fun_prop
  have h : ∀ x ∈ Set.uIcc 0 π, HasDerivAt f (a x-b x) x := by
    intro x _
    have hh := ((hasDerivAt_sin x).pow (p+1)).mul ((hasDerivAt_cos x).pow (2*j+1))
    unfold f a b
    convert! hh using 1
    simp only [Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
      Nat.cast_ofNat,Nat.mul_succ,pow_add,pow_one]
    ring
  have he : mean (fun t => a t - b t) = 0 := by
    rw [mean, intervalIntegral.integral_eq_sub_of_hasDerivAt h ((h1.sub h2).intervalIntegrable _ _)]
    simp [f]
  rw [mean_sub h1 h2] at he
  unfold a b at he
  rw [mean_mul,mean_mul] at he
  exact sub_eq_zero.mp he

end Schrijver.Angle
