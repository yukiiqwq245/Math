import Schrijver.Central

/-! # A polynomial majorant for half-integer powers

For n odd the last coefficient has a positive residual in the
differential identity. For n even the residual vanishes.
-/
noncomputable section
namespace Schrijver.Binomial
open Real Finset

def w (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | j+1 => w n j * ((n:ℝ)-2*j)/(2*((j:ℝ)+1))

def T (n m : ℕ) (x : ℝ) := ∑ j ∈ range (m+1), w n j*x^j

theorem w_step (n j : ℕ) :
    2*((j:ℝ)+1)*w n (j+1) = ((n:ℝ)-2*j)*w n j := by
  rw [w]
  field_simp

theorem w_nn {n m : ℕ} (hm : 2*m ≤ n+1) : 0 ≤ w n m := by
  induction m with
  | zero => simp [w]
  | succ j ih =>
    have ht := ih (by omega)
    have hz : 0 ≤ (n:ℝ)-2*j := sub_nonneg.mpr (by exact_mod_cast (by omega : 2*j ≤ n))
    rw [w]
    positivity

theorem T_nn {n m : ℕ} (hm : 2*m ≤ n+1) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ T n m x := by
  apply sum_nonneg
  intro i hi
  have h := mem_range.mp hi
  exact mul_nonneg (w_nn (by omega)) (by positivity)

theorem differential (n m : ℕ) (x : ℝ) :
    ∃ u : ℝ, HasDerivAt (T n m) u x ∧
      2*(1+x)*u = n*T n m x + (2*(m:ℝ)-n)*w n m*x^m := by
  induction m with
  | zero =>
    refine ⟨0,?_,?_⟩
    · rw [show T n 0 = fun _ => (1:ℝ) by funext z; simp [T,w]]
      exact hasDerivAt_const _ _
    · simp [T,w]
  | succ j ih =>
    obtain ⟨u,hu,he⟩ := ih
    have hs : T n (j+1) = fun t => T n j t + w n (j+1)*t^(j+1) := by
      funext t
      rw [T,T,sum_range_succ]
    rw [hs]
    refine ⟨_,hu.add (((hasDerivAt_id' x).pow (j+1)).const_mul (w n (j+1))),?_⟩
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ]
    linear_combination he + x^j * w_step n j

theorem T_zero (n m : ℕ) : T n m 0 = 1 := by
  unfold T
  rw [sum_eq_single_of_mem 0 (by simp)]
  · simp [w]
  · intro b _ hb
    rw [zero_pow hb,mul_zero]

theorem majorant {n m : ℕ} (hn : 1 ≤ n) (ha : n ≤ 2*m) (hb : 2*m ≤ n+1)
    {z : ℝ} (hz : 0 ≤ z) :
    (√(1+z))^n ≤ T n m z := by
  let f (x : ℝ) := (T n m x)^2/(1+x)^n
  have hf : f 0 ≤ f z := by
    apply LogBounds.from_derivative hz
    intro x hx
    have hp := hx.1
    have hx0 : 0 < 1+x := by positivity
    obtain ⟨u,hu,he⟩ := differential n m x
    have hd := (hu.pow 2).div (((hasDerivAt_id' x).const_add 1).pow n)
      (pow_ne_zero _ hx0.ne')
    refine ⟨_,hd,?_⟩
    simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
    apply div_nonneg _ (sq_nonneg _)
    have hm : 0 ≤ 2*(m:ℝ)-n := sub_nonneg.mpr (by exact_mod_cast ha)
    have hw := w_nn hb
    have ht := T_nn hb hp
    rw [show (1+x)^n = (1+x)^(n-1)*(1+x) by rw [← pow_succ,Nat.sub_add_cancel hn]]
    have hpos : 0 ≤ T n m x * ((2*(m:ℝ)-n)*w n m*x^m) * (1+x)^(n-1) := by positivity
    linarith only [hpos,congrArg (fun t => T n m x * t * (1+x)^(n-1)) he]
  simp only [f,T_zero,one_pow,add_zero,div_one] at hf
  rw [le_div_iff₀ (by positivity),one_mul] at hf
  apply (pow_le_pow_iff_left₀ (by positivity) (T_nn hb hz) (by decide : 2 ≠ 0)).mp
  rw [← pow_mul,mul_comm,pow_mul,sq_sqrt (by positivity)]
  exact hf

end Schrijver.Binomial
