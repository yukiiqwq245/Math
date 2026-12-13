import Schrijver.Comparison

/-! # Strict cost estimates for open neighbours -/
noncomputable section
namespace Schrijver.Open
open Finset Real

theorem pot_pos {D : ℝ} {n : ℕ} (hn : 2 ≤ n) (hd : (n:ℝ) ≤ D) :
    0 < pot D n := by
  apply div_pos _ (by positivity)
  apply sum_pos'
  · intro j hj
    have hj1 : (j:ℝ)+1 ≤ n := by exact_mod_cast mem_range.mp hj
    exact row_nn (by simp) (hj1.trans hd)
  · have ht : 2 ≤ (n:ℝ) := by exact_mod_cast hn
    have hp : 0 < D := by linarith
    refine ⟨1,mem_range.mpr hn,?_⟩
    push_cast
    rw [row]
    apply positive _ (arg_lt (by norm_num) (by linarith))
    rw [arg_eq]
    norm_num
    positivity

@[simp] theorem step_one (B : ℝ) : step B 1 = 0 := by
  simp [step,pot]

theorem step_nn {B : ℝ} {s : ℕ} (hs : 1 ≤ s) (hb : (s:ℝ) ≤ B) :
    0 ≤ step B s := by
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hi : tot B s ≤ s * row B s := by
    unfold tot
    calc
      _ ≤ ∑ _i ∈ range s, row B s :=
        sum_le_sum fun i hi => row_inc (by simp) (by exact_mod_cast mem_range.mp hi) hb
      _ = _ := by simp
  have hh := row_nn hs' hb
  have ht : pot B s ≤ row B s := by
    rw [pot,div_le_iff₀ (by positivity)]
    linarith
  rw [← diag B hs, excess, avg_alt, cost, ← arg]
  exact sub_nonneg.mpr (div_le_div_of_nonneg_right ht (by positivity))

end Schrijver.Open

namespace Schrijver.Angle
open Real

theorem angular_zero {n d : ℕ} (hd : n ≤ d) : angular d n 0 = H d := by
  have eq : ∀ x ∈ Set.Ioo 0 π, kernel d n 0 x = sin x^d := by
    intro x hx
    rw [factor_kernel hd hx]
    simp
  exact le_antisymm
    (mean_mono (kernel_cont _ _ _) (by fun_prop) (fun x hx => (eq x hx).le))
    (mean_mono (by fun_prop) (kernel_cont _ _ _) (fun x hx => (eq x hx).ge))

theorem comparison_strict {s n D B : ℕ} (hs : 1 ≤ s) (hn : s ≤ n) (hd : n ≤ D)
    (hb : s ≤ B) (hn' : 2 ≤ n) :
    log (angular (D+1) n (Open.Z B s)/H (D+1))/n <
      Open.pot D n / n + Open.step B s := by
  rcases hs.eq_or_lt with e|h
  · subst s
    have hh := Open.pot_pos hn' (by exact_mod_cast hd : (n:ℝ) ≤ D)
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [Nat.cast_one,Open.Z_one,angular_zero (by omega),Open.step_one,
      div_self (H_pos _).ne',log_one,zero_div,add_zero]
    exact div_pos hh hn0
  · exact (comparison hs hn hd hb).2 h

end Schrijver.Angle
