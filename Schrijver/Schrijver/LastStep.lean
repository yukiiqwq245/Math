import Schrijver.Decompose
import Schrijver.Diagonal

/-! # The last difference of the open potentials -/
noncomputable section
namespace Schrijver.Profile
open Real Scalar Finset

theorem T_nonneg {d : ℕ} (hp : 1 ≤ d) : 0 ≤ openSum d := by
  obtain ⟨D,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [openSum_eq]
  exact Open.tot_nonneg le_rfl

theorem totals_monotone (D : ℕ) : Open.tot D D ≤ Open.tot (D+1:ℝ) (D+1) := by
  rw [Open.tot,Open.tot,sum_range_succ',Nat.cast_zero,zero_add,Open.row_one,add_zero]
  apply sum_le_sum
  intro j hj
  have hl : (j:ℝ)+1 ≤ D := by exact_mod_cast mem_range.mp hj
  have hd : (j:ℝ)+1+1 ≤ D+1 := by linarith
  have h := (Open.diagonal_arg (by simp : 1 ≤ (j:ℝ)+1) hl (le_refl ((D:ℝ)+1))).1
  rw [add_sub_cancel_right] at h
  push_cast
  exact Open.inc h (Open.arg_lt (by linarith) hd)

theorem T_mono {d a : ℕ} (ha : 1 ≤ a) (h : a ≤ d) : openSum a ≤ openSum d := by
  induction d,h using Nat.le_induction with
  | base => exact le_rfl
  | succ d hd ih =>
    refine ih.trans ?_
    obtain ⟨D,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    rw [openSum_eq,openSum_eq,Nat.cast_succ]
    exact totals_monotone D

theorem T_upper' {d : ℕ} (hd : 18 ≤ d) :
    openSum d ≤ log d/2-3/4 + (log d/2+623/1000)/((d:ℝ)-1) := by
  obtain ⟨D,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [Nat.cast_succ,add_sub_cancel_right]
  exact T_upper (by omega)

theorem T_small {d : ℕ} (hd : 18 ≤ d) :
    openSum d / ((d:ℝ)-1) < 1/20 ∧ openSum d < log d/2 := by
  have h : 18 ≤ (d:ℝ) := by exact_mod_cast hd
  have hp : 0 < (d:ℝ)-1 := by linarith
  have hh : log (18:ℝ) < 29/10 := by
    have ht := _root_.Schrijver.Bound.log_lt
      (by decide +kernel : (Box.automatic 18).hi < 29/10)
    push_cast at ht
    exact ht
  have hx := Est.tangent (by linarith : 0 < (d:ℝ)) (by norm_num : (0:ℝ) < 18)
  have hu : (log d/2+623/1000)/((d:ℝ)-1) ≤ 1/8 := by
    rw [div_le_iff₀ hp]
    linarith
  rw [div_lt_iff₀ hp]
  constructor <;> linarith only [h,hx,hh,hu,T_upper' hd]

theorem r_formula {d : ℕ} (hd : 2 ≤ d) :
    let u := 2*((d:ℝ)-1)/d
    d*smallR d = log u/u - openSum d/((d:ℝ)-1) := by
  have h : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have hp : 0 < (d:ℝ)-1 := by linarith
  have hp' : 0 < (d:ℝ) := by linarith
  dsimp only [smallR]
  field_simp

theorem r_core {u : ℝ} (hl : 17/9 ≤ u) (hu : u ≤ 2) :
    1/3 < log u/u ∧ log u/u < 35/100 := by
  have hp : 0 < u := by linarith
  have hlo := Est.support hp (by norm_num : (0:ℝ) < 2)
  have hhi := Est.tangent hp (by norm_num : (0:ℝ) < 2)
  rw [div_le_iff₀ hp] at hlo
  rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor
  · have hs : (69:ℝ)/100 < log 2 := by linarith [log_two_gt_d9]
    nlinarith only [hlo,mul_lt_mul_of_pos_right hs hp,hl,
      mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  · linarith only [hhi,hu,log_two_lt_d9]

theorem r_bounds {d : ℕ} (hd : 18 ≤ d) :
    17/60 < d*smallR d ∧ d*smallR d < 35/100 := by
  have h : 18 ≤ (d:ℝ) := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) := by linarith
  let u := 2*((d:ℝ)-1)/d
  have hl : 17/9 ≤ u := (le_div_iff₀ hp).mpr (by linarith)
  have hu : u ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
  have ht : 0 ≤ openSum d / ((d:ℝ)-1) :=
    div_nonneg (T_nonneg (by omega)) (by linarith)
  rw [r_formula (by omega : 2 ≤ d)]
  change 17/60 < log u/u - _ ∧ log u/u - _ < 35/100
  constructor <;> linarith only [ht,(T_small hd).1,(r_core hl hu).1,(r_core hl hu).2]

end Schrijver.Profile
