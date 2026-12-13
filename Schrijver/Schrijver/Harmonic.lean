import Schrijver.Block
import Schrijver.Delete

/-! # Two harmonic sums with a finite starting value

The correction H_D - log(D+1) + 1/(2(D+1)) is trapped by
two opposite monotone sequences. Euler's constant is not used.
-/
noncomputable section
namespace Schrijver.Harmonic
open Real Finset Scalar

def H (D : ℕ) : ℝ := ∑ i ∈ range D, 1/((i:ℝ)+1)
def Q (D : ℕ) : ℝ := ∑ i ∈ range D, 1/((i:ℝ)+1)^2
def corr (D : ℕ) : ℝ := H D - log ((D:ℝ)+1) + 1/(2*(D+1:ℝ))
def cap (D : ℕ) : ℝ := corr D + 1/(8*((D:ℝ)+1)^2)

theorem H_eq (D : ℕ) : H D = (harmonic D:ℝ) := by
  rw [harmonic,Binomial.range_cast,H]
  push_cast
  rfl

theorem H_add (D : ℕ) : H (D+1) = H D + 1/((D:ℝ)+1) := by
  rw [H,H,sum_range_succ]

theorem Q_add (D : ℕ) : Q (D+1) = Q D + 1/((D:ℝ)+1)^2 := by
  rw [Q,Q,sum_range_succ]

theorem harmonic_step {u : ℝ} (hu : 0 < u) :
    0 ≤ 1/u - log ((u+1)/u) + 1/(2*(u+1)) - 1/(2*u) ∧
    1/u - log ((u+1)/u) + 1/(2*(u+1)) - 1/(2*u) ≤ 1/(8*u^2) - 1/(8*(u+1)^2) := by
  have hr : 1 ≤ (u+1)/u := by rw [le_div_iff₀ hu]; linarith
  have ha := Deletion.trapezoid hr
  have hb := LogBounds.lower hr
  have he : 1/u + 1/(2*(u+1)) - 1/(2*u) = ((u+1)/u-1/((u+1)/u))/2 := by
    field_simp
    ring
  have hs : 2*((u+1)/u-1)/((u+1)/u+1) = 2/(2*u+1) := by
    field_simp
    ring
  rw [hs] at hb
  have hh : 1/u-2/(2*u+1)+1/(2*(u+1))-1/(2*u) ≤ 1/(8*u^2)-1/(8*(u+1)^2) := by
    field_simp
    ring_nf
    linarith
  constructor <;> linarith only [ha,hb,he,hh]

theorem corr_inc : Monotone corr := by
  apply monotone_nat_of_le_succ
  intro D
  have h := (harmonic_step (by positivity : 0 < (D:ℝ)+1)).1
  rw [log_div (by positivity) (by positivity)] at h
  rw [corr,corr,H_add,Nat.cast_add,Nat.cast_one]
  linarith only [h]

theorem cap_dec : Antitone cap := by
  apply antitone_nat_of_succ_le
  intro D
  have h := (harmonic_step (by positivity : 0 < (D:ℝ)+1)).2
  rw [log_div (by positivity) (by positivity)] at h
  rw [cap,cap,corr,corr,H_add,Nat.cast_add,Nat.cast_one]
  linarith only [h]

theorem corr_17 : 576/1000 < corr 17 ∧ cap 17 < 578/1000 := by
  have hu : (harmonic 17:ℝ) = 42142223/12252240 := by
    rw [show harmonic 17 = 42142223/12252240 by decide +kernel]
    push_cast
    rfl
  have h1 : (289037:ℝ)/100000 < log 18 := by
    have h : (↑((289037:ℚ)/100000):ℝ) < log (↑(18:ℚ):ℝ) :=
      Bound.lt_log (by decide +kernel)
    push_cast at h
    exact h
  have h2 : log 18 < (289038:ℝ)/100000 := by
    have h : log (↑(18:ℚ):ℝ) < (↑((289038:ℚ)/100000):ℝ) :=
      Bound.log_lt (by decide +kernel)
    push_cast at h
    exact h
  unfold cap corr
  rw [H_eq,hu]
  norm_num
  constructor <;> linarith

theorem harmonic_bounds {D : ℕ} (hD : 17 ≤ D) :
    576/1000 < corr D ∧ corr D < 578/1000 ∧ 34/10 < H D := by
  have hup : corr D ≤ cap D := le_add_of_nonneg_right (by positivity)
  have hh : Monotone H := monotone_nat_of_le_succ (fun i => by
    rw [H_add]; exact le_add_of_nonneg_right (by positivity))
  refine ⟨corr_17.1.trans_le (corr_inc hD),
    (hup.trans (cap_dec hD)).trans_lt corr_17.2,lt_of_lt_of_le ?_ (hh hD)⟩
  rw [H_eq]
  have hs := (Rat.cast_lt (K:=ℝ)).mpr (by decide +kernel : (34:ℚ)/10 < harmonic 17)
  push_cast at hs
  exact hs

theorem Q_bounds {D : ℕ} (hd : 7 ≤ D) : 3/2 < Q D ∧ Q D < 17/10 := by
  have hh : 3/2 < Q D ∧ Q D + 1/(D:ℝ) < 17/10 := by
    induction D,hd using Nat.le_induction with
    | base => norm_num [Q,sum_range_succ]
    | succ m hm ih =>
      have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
      have he : 1/((m:ℝ)+1)^2 + 1/((m:ℝ)+1) ≤ 1/(m:ℝ) := by
        field_simp
        nlinarith
      rw [Q_add,Nat.cast_succ]
      exact ⟨ih.1.trans_le (le_add_of_nonneg_right (by positivity)),by linarith only [he,ih.2]⟩
  exact ⟨hh.1,lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hh.2⟩

end Schrijver.Harmonic
