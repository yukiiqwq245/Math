import Schrijver.FullIntegral

/-! # A one-sided differential inequality for the full-vertex polynomial -/
noncomputable section
namespace Schrijver.Angle
open Real Binomial Finset

def D (m : ℕ) : ℝ := 2*(m:ℝ)-1
def loss (m j : ℕ) : ℝ := 2*D m*j+2*m
def part (m k : ℕ) (x : ℝ) := ∑ j ∈ range (k+1), coeff m j*x^j

theorem balance {m j : ℕ} (hj : j < m) :
    (2*((m:ℝ)-j)-1)*
      (2*D m*((j:ℝ)+1)*coeff m (j+1) - loss m j*coeff m j) =
      4*j*m*coeff m j := by
  let a := m-(j+1)
  have ha : m-j = a+1 := by unfold a; omega
  have he : (m:ℝ)-j = a+1 := by
    rw [← Nat.cast_sub hj.le,ha,Nat.cast_add,Nat.cast_one]
  have h1 : 2*((j:ℝ)+1)*(2*(a:ℝ)+1)*coeff m (j+1) =
      (2*(j:ℝ)+1)*2*((a:ℝ)+1)*coeff m j := by
    rw [coeff, coeff,ha]
    change 2*((j:ℝ)+1)*(2*(a:ℝ)+1)*(c (j+1)*c a) = _
    linear_combination ((2*(a:ℝ)+1)*c a)*c_step j - ((2*(j:ℝ)+1)*c j)*c_step a
  rw [show (a:ℝ) = m-j-1 by linarith] at h1
  unfold loss D
  linear_combination (2*(m:ℝ)-1)*h1

theorem loss_le {m j : ℕ} (hj : j < m) :
    loss m j*coeff m j ≤ 2*D m*((j:ℝ)+1)*coeff m (j+1) := by
  have h : (j:ℝ)+1 ≤ m := by exact_mod_cast hj
  have hp : 0 < 2*((m:ℝ)-j)-1 := by linarith
  apply le_of_mul_le_mul_left _ hp
  have hb := balance hj
  rw [mul_sub] at hb
  exact sub_nonneg.mp (hb.symm ▸ mul_nonneg
    (show 0 ≤ 4*(j:ℝ)*m by positivity) (coeff_pos _ _).le)

theorem part_step (m k : ℕ) : part m (k+1) = fun x => part m k x + coeff m (k+1)*x^(k+1) := by
  funext t; rw [part,part,sum_range_succ]

theorem part_deriv {m k : ℕ} (hk : k ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    ∃ u, HasDerivAt (part m k) u x ∧
    2*m*part m k x ≤ 2*D m*(1-x)*u + loss m k*coeff m k*x^k := by
  induction k with
  | zero =>
    refine ⟨0,?_,?_⟩
    · rw [show part m 0 = fun _ => coeff m 0 by funext t; simp [part]]
      exact hasDerivAt_const _ _
    · simp [part,loss]
  | succ k ih =>
    obtain ⟨u,hu,he⟩ := ih (by omega)
    rw [part_step]
    refine ⟨_,hu.add (((hasDerivAt_id' x).pow (k+1)).const_mul (coeff m (k+1))),?_⟩
    have hh := mul_le_mul_of_nonneg_right (loss_le hk) (pow_nonneg hx k)
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ,loss] at he hh ⊢
    linarith only [he,hh]

theorem last_coeff (k : ℕ) :
    D (k+1)*coeff (k+1) k = ((k:ℝ)+1)*coeff (k+1) (k+1) := by
  rw [coeff,coeff,Nat.sub_self,c_zero,show k+1-k = 1 by omega]
  have hc : c 1 = 1/2 := by
    have := c_step 0
    norm_num at this
    linarith
  rw [hc,D,Nat.cast_add,Nat.cast_one]
  linarith only [c_step k]

theorem derivative_bound {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x)
    (hu : x ≤ ((m:ℝ)-1)/D m) :
    ∃ u, HasDerivAt (kernelPoly m) u x ∧
    2*m*kernelPoly m x ≤ 2*D m*(1-x)*u := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hd : 0 < D (k+1) := by unfold D; push_cast; linarith
  have ht : D (k+1)*x ≤ (k:ℝ) := by
    rw [Nat.cast_succ,add_sub_cancel_right,le_div_iff₀ hd,mul_comm] at hu
    exact hu
  have h1 := balance (show k < k+1 by omega)
  rw [Nat.cast_add,Nat.cast_one,show 2*((k:ℝ)+1-k)-1 = 1 by ring,one_mul] at h1
  have h2 : loss (k+1) (k+1) = 4*((k:ℝ)+1)^2 := by unfold loss D; push_cast; ring
  have hl : loss (k+1) (k+1)*coeff (k+1) (k+1)*x ≤
      2*D (k+1)*((k:ℝ)+1)*coeff (k+1) (k+1) - loss (k+1) k*coeff (k+1) k := by
    rw [h1,h2]
    apply le_of_mul_le_mul_left _ hd
    have hp := coeff_pos (k+1) (k+1)
    linarith only [mul_le_mul_of_nonneg_right ht
      (show 0 ≤ 4*((k:ℝ)+1)^2*coeff (k+1) (k+1) by positivity),
      congrArg (fun t => 4*(k:ℝ)*(k+1)*t) (last_coeff k)]
  obtain ⟨u,hu',he⟩ := part_deriv (Nat.le_succ k) hx
  change ∃ u, HasDerivAt (part (k+1) (k+1)) u x ∧
    2*(↑(k+1:ℕ):ℝ)*part (k+1) (k+1) x ≤ _
  rw [part_step]
  refine ⟨_,hu'.add (((hasDerivAt_id' x).pow (k+1)).const_mul (coeff (k+1) (k+1))),?_⟩
  have hh := mul_le_mul_of_nonneg_right hl (pow_nonneg hx k)
  simp only [loss,Nat.cast_succ,Nat.add_sub_cancel,pow_succ,D] at he hh ⊢
  linarith only [he,hh]

end Schrijver.Angle
