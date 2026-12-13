import Schrijver.Angular

/-! # The strict angular bound and its combination with the open-vertex lemma -/
noncomputable section
namespace Schrijver.Angle
open Binomial Real Finset

theorem normalized_lt (m : ℕ) {x : ℝ} (hx : 0 < x) (hu : x < 1) :
    √(1-x) * S m x < 1 := by
  have h : S m x < S (m+1) x := by
    conv_rhs => rw [S,sum_range_succ]
    rw [S]
    exact lt_add_of_pos_right _ (mul_pos (c_pos _) (by positivity))
  exact (mul_lt_mul_of_pos_left h (sqrt_pos_of_pos (by linarith : 0 < 1-x))).trans_le
    (normalized _ hx.le hu)

theorem log_bound {d n : ℕ} (hn : 1 ≤ n) (hd : n < d) {z : ℝ} (hz : 0 ≤ z)
    (hu : z < 1) :
    log (angular d n z/H d) ≤ Open.G (n*z/((d:ℝ)-1)) ∧
    (0 < z → log (angular d n z/H d) < Open.G (n*z/((d:ℝ)-1))) := by
  let m := (n+1)/2
  let x := (n:ℝ)*z/((d:ℝ)-1)
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hd1 : (n:ℝ) ≤ (d:ℝ)-1 := by
    have h : (n:ℝ)+1 ≤ d := by exact_mod_cast hd
    linarith
  have hdp : 0 < (d:ℝ)-1 := by linarith
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x < 1 := (Open.scale_le hn1 hd1 hz).trans_lt hu
  have hs : 0 < 1-x := by linarith
  have hS : 0 < √(1-x) := by positivity
  have hp := H_pos d
  have hat := angular_pos hd.le hz
  have hb : angular d n z/H d ≤ S m x := by
    rw [div_le_iff₀ hp,mul_comm]
    exact angular_le hn hd (by unfold m; omega) (by unfold m; omega) hz
  have hm := mul_le_mul_of_nonneg_left hb hS.le
  let a := √(1-x)*(angular d n z/H d)
  have ha : 0 < a := by unfold a; positivity
  have he : log a = -Open.G x + log (angular d n z/H d) := by
    unfold a Open.G
    rw [log_mul hS.ne' (div_pos hat hp).ne',log_sqrt hs.le]
    ring
  change log _ ≤ Open.G x ∧ (0 < z → log _ < Open.G x)
  constructor
  · have hh : a ≤ 1 := hm.trans (normalized m hx hx')
    linarith only [he, log_nonpos ha.le hh]
  · intro hz'
    have hh : a < 1 := hm.trans_lt (normalized_lt m
      (by unfold x; exact div_pos (mul_pos (by linarith) hz') hdp) hx')
    linarith only [he, log_neg ha hh]

theorem comparison {s n D B : ℕ} (hs : 1 ≤ s) (hn : s ≤ n) (hd : n ≤ D) (hb : s ≤ B) :
    log (angular (D+1) n (Open.Z B s)/H (D+1))/n ≤
      Open.pot D n / n + Open.step B s ∧
    (1 < s → log (angular (D+1) n (Open.Z B s)/H (D+1))/n <
      Open.pot D n / n + Open.step B s) := by
  have hs1 : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hs.trans hn
  have hb1 : (s:ℝ) ≤ B := by exact_mod_cast hb
  have hv := Open.vertex hs hn hd hb
  have hm := log_bound (hs.trans hn) (Nat.lt_succ_of_le hd)
    (Open.Z_nn hs1 hb1) ((Open.Z_le_half hs1 hb1).trans_lt (by norm_num))
  rw [Nat.cast_succ,add_sub_cancel_right] at hm
  refine ⟨(div_le_div_of_nonneg_right hm.1 hn0.le).trans hv,?_⟩
  intro h
  have hh : 1 < (s:ℝ) := by exact_mod_cast h
  have hz : 0 < Open.Z B s :=
    div_pos (by linarith) (mul_pos (by linarith) (by linarith))
  exact (div_lt_div_of_pos_right (hm.2 hz) hn0).trans_le hv

end Schrijver.Angle
