import Schrijver.CircleMarked

/-! # Sine and tangent moments under the trial measure -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


open Schrijver.Angle (H mixed mixed_step mixed_factor mixed_zero mean_add)

def sineM (m : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => ((2*(j:ℝ)+1)/(m+3+2*j))*sineM m j

def tanM (m : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => ((2*(j:ℝ)+1)/(m-2*j))*tanM m j

theorem mixed_split (p j : ℕ) :
    mixed (p+2) j + mixed p (j+1) = mixed p j := by
  unfold mixed
  rw [← mean_add (by fun_prop) (by fun_prop)]
  congr 1
  ext t
  rw [pow_add,Nat.mul_succ,pow_add]
  linear_combination (sin t^p * cos t^(2*j)) * sin_sq_add_cos_sq t

theorem sine_mixed (m j : ℕ) : mixed (m+1) j = H (m+1)*sineM m j := by
  induction j with
  | zero => simp [sineM]
  | succ j ih =>
    have h1 := mixed_step (m+1) j
    have h2 := mixed_split (m+1) j
    push_cast at h1
    rw [sineM,mul_comm (H _),mul_assoc,mul_comm _ (H _),← ih,
      div_mul_eq_mul_div,eq_div_iff (by positivity)]
    linear_combination h1 + (2*(j:ℝ)+1)*h2

theorem tan_mixed {m j : ℕ} (hh : 2*j ≤ m+1) :
    mixed (m+1-2*j) j = H (m+1)*tanM m j := by
  induction j with
  | zero => simp [tanM]
  | succ j ih =>
    rw [mixed_factor hh,ih (by omega),tanM,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    ring

theorem sine_avg (hi : i ∈ S) (j : ℕ) :
    Avg S (fun x => (sin (x i)^2)^j) (sineM S.card j) := by
  have h := marked_moment (S:=S) (T:={i}) (f:=fun t => (sin t^2)^j)
    (singleton_subset_iff.mpr hi) (fun t _ => by rw [pow_mul]) (sine_mixed S.card j)
  simpa only [prod_singleton,card_singleton,pow_one] using h

theorem tan_avg (hi : i ∈ S) (hj : j ∈ S) (hn : i ≠ j) {k : ℕ} (hk : 2*k ≤ S.card+1) :
    Avg S (fun x => burden x i j ^ k) (tanM S.card k ^ 2) := by
  have h := marked_moment (S:=S) (T:={i,j}) (f:=fun t => (tan t^2)^k)
    (insert_subset hi (singleton_subset_iff.mpr hj)) (fun t ht => by
      have hp := cos_pos_of_mem_Ioo ht
      rw [← pow_mul,tan_eq_sin_div_cos,div_pow,
        show cos t ^ (S.card+1) = cos t ^ (S.card+1-2*k) * cos t ^ (2*k) by
          rw [← pow_add,Nat.sub_add_cancel hk]]
      field_simp) (tan_mixed hk)
  simpa only [prod_insert (show i ∉ ({j}: Finset V) by simpa using hn),prod_singleton,
    card_pair hn,burden,mul_pow] using h

end Schrijver.Circular
