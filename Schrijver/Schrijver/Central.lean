import Schrijver.Scalar
import Mathlib.Data.Nat.Choose.Central

/-! # Two bounds for a truncated binomial series

Both bounds are for finite polynomials. They follow from the same
first order differential identity, including its boundary term.
-/
noncomputable section
namespace Schrijver.Binomial
open Finset Real Scalar

def c (j : ℕ) : ℝ := (h (2*j) : ℝ)

theorem c_eq (j : ℕ) : c j = (j.centralBinom : ℝ) / 4^j := by
  simp only [c,h,Nat.mul_div_cancel_left _ (by norm_num : 0 < 2),
    ← Nat.centralBinom_eq_two_mul_choose, pow_mul, Rat.cast_div,Rat.cast_natCast,
    Rat.cast_pow,Rat.cast_ofNat]
  norm_num

@[simp] theorem c_zero : c 0 = 1 := by norm_num [c_eq,Nat.centralBinom]
theorem c_pos (j : ℕ) : 0 < c j := by
  rw [c_eq]
  exact div_pos (by exact_mod_cast Nat.centralBinom_pos j) (by positivity)

theorem c_step (j : ℕ) :
    2 * (j+1 : ℝ) * c (j+1) = (2*(j:ℝ)+1)*c j := by
  have h : ((j:ℝ)+1) * ((j+1).centralBinom : ℝ) = 2*(2*(j:ℝ)+1)*j.centralBinom :=
    by exact_mod_cast Nat.succ_mul_centralBinom_succ j
  rw [c_eq,c_eq,pow_succ]
  field_simp
  linarith

def S (m : ℕ) (z : ℝ) := ∑ j ∈ range (m+1), c j * z^j
def J (m : ℕ) (z : ℝ) := ∑ j ∈ range (m+1), (j:ℝ) * c j * z^j

theorem S_pos (m : ℕ) {z : ℝ} (hz : 0 ≤ z) : 0 < S m z := by
  apply sum_pos'
  · intro i _
    exact mul_nonneg (c_pos _).le (pow_nonneg hz _)
  · exact ⟨0,by simp,by simp⟩

theorem poly (m : ℕ) (z : ℝ) :
    ∃ u : ℝ, HasDerivAt (S m) u z ∧ J m z = z*u ∧
      2*(1-z)*u = S m z - (2*(m:ℝ)+1)*c m*z^m := by
  induction m with
  | zero =>
    refine ⟨0,?_,by simp [J],by simp [S]⟩
    rw [show S 0 = fun _ => (1:ℝ) by funext x; simp [S]]
    exact hasDerivAt_const _ _
  | succ m ih =>
    obtain ⟨u,hu,hj,he⟩ := ih
    have hs : S (m+1) = fun t => S m t + c (m+1)*t^(m+1) := by
      funext t
      rw [S,S,sum_range_succ]
    have hd := hu.add (((hasDerivAt_id' z).pow (m+1)).const_mul (c (m+1)))
    rw [hs]
    refine ⟨_,hd,?_,?_⟩
    · unfold J at hj
      rw [J,sum_range_succ,hj]
      simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ]
      ring
    · simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ]
      linear_combination he + z^m * c_step m

theorem normalized (m : ℕ) {z : ℝ} (hz : 0 ≤ z) (hu : z < 1) :
    √(1-z) * S m z ≤ 1 := by
  let f (x : ℝ) := (x-1) * (S m x)^2
  have hf : f 0 ≤ f z := by
    apply LogBounds.from_derivative hz
    intro x hx
    obtain ⟨u,hd,_,he⟩ := poly m x
    have hh := ((hasDerivAt_id' x).sub_const 1).mul (hd.pow 2)
    refine ⟨_,hh,?_⟩
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one,Pi.pow_apply]
    have hs := S_pos m hx.1
    have hh0 := c_pos m
    have hx0 := hx.1
    have eq : 1*S m x ^ 2 + (x-1)*(2*S m x*u) =
        S m x * ((2*(m:ℝ)+1)*c m*x^m) := by
      linear_combination -S m x * he
    rw [eq]
    positivity
  have hs : S m 0 = 1 := by
    unfold S
    rw [sum_eq_single_of_mem 0 (by simp)]
    · simp
    · intro b _ hb
      rw [zero_pow hb,mul_zero]
  dsimp only [f] at hf
  rw [hs] at hf
  have hx : 0 < 1-z := by linarith
  have he : (√(1-z) * S m z)^2 ≤ 1 := by
    rw [mul_pow,sq_sqrt hx.le]
    linarith
  nlinarith

theorem moment (m : ℕ) {z : ℝ} (hz : 0 ≤ z) (hu : z < 1) :
    √(1-z) * J m z ≤ z/(2*(1-z)) := by
  obtain ⟨u,_,hj,he⟩ := poly m z
  have h0 : 0 < 1-z := by linarith
  have hc := c_pos m
  have hh : 2*(1-z)*u ≤ S m z := by
    rw [he]
    exact sub_le_self _ (by positivity)
  rw [hj,le_div_iff₀ (by positivity)]
  calc
    _ = z * (√(1-z)*(2*(1-z)*u)) := by ring
    _ ≤ z * 1 := by
      apply mul_le_mul_of_nonneg_left _ hz
      exact (mul_le_mul_of_nonneg_left hh (sqrt_nonneg _)).trans (normalized m hz hu)
    _ = z := by ring

end Schrijver.Binomial
