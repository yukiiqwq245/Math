import Schrijver.Strict
import Schrijver.Mass

/-! # Identifying the mixed polynomial with the actual integral -/
noncomputable section
namespace Schrijver.Angle
open Real Binomial Finset

def coeff (m j : ℕ) := c j*c (m-j)
def kernelPoly (m : ℕ) (x : ℝ) := ∑ j ∈ range (m+1), coeff m j*x^j

theorem coeff_pos (m j : ℕ) : 0 < coeff m j := mul_pos (c_pos _) (c_pos _)

theorem choose_mixed {m j : ℕ} (hj : j ≤ m) :
    (m.choose j : ℝ)*mixed (2*(m-j)) j = coeff m j := by
  induction j with
  | zero => simp [coeff,H_even]
  | succ j ih =>
    have hj' : j ≤ m := by omega
    let a := m-(j+1)
    have ha : m-j = a+1 := by unfold a; omega
    have hb : ((m.choose (j+1)):ℝ) = (m.choose j:ℝ)*((a:ℝ)+1)/(j+1:ℝ) := by
      rw [eq_div_iff (by positivity)]
      exact_mod_cast (show m.choose (j+1)*(j+1) = m.choose j*(a+1) by
        rw [Nat.choose_succ_right_eq,ha])
    have hm : mixed (2*a) (j+1) =
        (2*(j:ℝ)+1)*mixed (2*(m-j)) j/(2*(a:ℝ)+1) := by
      rw [eq_div_iff (by positivity),mul_comm,ha,Nat.mul_succ]
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using mixed_step (2*a) j
    change _ * mixed (2*a) (j+1) = c (j+1)*c a
    rw [hb,hm]
    calc
      _ = ((m.choose j:ℝ)*mixed (2*(m-j)) j) *
          (((a:ℝ)+1)*(2*j+1)/(((j:ℝ)+1)*(2*a+1))) := by field_simp
      _ = _ := by
        rw [ih hj',coeff,ha]
        field_simp
        linear_combination (c j*(2*(j:ℝ)+1)/2) * c_step a -
          (c a*(2*(a:ℝ)+1)/2)*c_step j

theorem full_kernel (m : ℕ) {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    kernel (2*m) (2*m) x t =
      ∑ j ∈ range (m+1), ((m.choose j:ℝ)*x^j) * (sin t^(2*(m-j))*cos t^(2*j)) := by
  rw [kernel,Nat.sub_self,pow_zero,one_mul,pow_mul,sq_sqrt (by positivity)]
  rw [add_comm, add_pow]
  apply sum_congr rfl
  intro j _
  rw [mul_pow,← pow_mul,← pow_mul]
  ring

theorem full_integral (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    angular (2*m) (2*m) x = kernelPoly m x := by
  let f := fun (j : ℕ) (t : ℝ) => ((m.choose j:ℝ)*x^j) * (sin t^(2*(m-j))*cos t^(2*j))
  have hf : ∀ j, Continuous (f j) := by intro j; unfold f; fun_prop
  have he : kernel (2*m) (2*m) x = fun t => ∑ j ∈ range (m+1), f j t :=
    funext (full_kernel m hx)
  rw [angular,he,mean_sum _ f hf,kernelPoly]
  apply sum_congr rfl
  intro j hj
  unfold f
  rw [mean_mul,← choose_mixed (Nat.le_of_lt_succ (mem_range.mp hj)),mixed]
  ring

theorem end_integral (m : ℕ) (hz : 0 ≤ (Scalar.z (2*m):ℝ)) :
    angular (2*m) (2*m) (Scalar.z (2*m)) = H (2*m) * Scalar.I (2*m) := by
  rw [full_integral m hz,H_even,polynomial m _ rfl,kernelPoly,mul_sum]
  apply sum_congr rfl
  intro j _
  have hp := c_pos m
  unfold coeff
  field_simp

end Schrijver.Angle
