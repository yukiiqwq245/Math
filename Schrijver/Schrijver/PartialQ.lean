import Schrijver.Gain
import Schrijver.Block

/-! # The correction for a partial deletion of a maximum clique -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle
variable {d a j : ℕ}

/-- The contribution of a vertex of capacity d after j incident edges
have been lost. The full value is the lower comparison price. -/
def leftPrice (d j : ℕ) := term potential d (d-j)

def change (d j : ℕ) := leftPrice d j - leftPrice d (j+1)

def corr (d a : ℕ) : ℝ := ((d:ℝ)-a)/(2*((d:ℝ)-1)^2*((a:ℝ)-1))

def savings (t : ℕ) : ℝ := ∑ j ∈ range t, (j:ℝ)/(j+1)
def recovered (d t : ℕ) := potential d - leftPrice d t
def Q (d t a : ℕ) := recovered a t - recovered d t + corr d a*savings t

theorem left_zero (d : ℕ) : leftPrice d 0 = potential d := by simp [leftPrice,term]

theorem left_open (d : ℕ) (hd : 1 ≤ d) (hj : 1 ≤ j) :
    leftPrice d j = Open.pot (↑(d-1:ℕ)) (d-j) := by
  rw [leftPrice,term,if_neg (by omega : d-j ≠ d)]

theorem change_zero (hd : 1 ≤ d) : change d 0 = beta d := by
  rw [change,left_zero,left_open d hd (by omega)]
  obtain ⟨D,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  simp only [zero_add]
  exact beta_pot D

theorem change_open (hd : 1 ≤ d) (hj : 1 ≤ j) :
    change d j = Open.step (↑(d-1:ℕ)) (d-j) := by
  rw [change,left_open d hd hj,left_open d hd (by omega),Open.step,Nat.sub_sub]

theorem q_zero (d a : ℕ) : Q d 0 a = 0 := by
  simp [Q,savings,recovered,left_zero]

theorem q_succ (d a j : ℕ) :
    Q d (j+1) a = Q d j a + (change a j-change d j+corr d a*(j:ℝ)/(j+1)) := by
  unfold Q recovered change savings
  rw [sum_range_succ]
  ring

theorem q_one (hd : 1 ≤ d) (ha : 1 ≤ a) : Q d 1 a = beta a - beta d := by
  rw [q_succ d a 0,q_zero,change_zero hd,change_zero ha]
  simp

theorem all_eq (d j : ℕ) : change d j - change d j + corr d d*(j:ℝ)/(j+1) = 0 := by
  simp [corr]

theorem savings_harmonic (t : ℕ) : savings t = (t:ℝ) - Scalar.harmonic t := by
  induction t with
  | zero => simp [savings,Scalar.harmonic]
  | succ t ih =>
    have hh : Scalar.harmonic (t+1) = Scalar.harmonic t + 1/((t:ℚ)+1) := by
      simp only [Scalar.harmonic,List.range_succ,List.map_append,List.sum_append,List.map_cons,
        List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    rw [savings,sum_range_succ,← savings,ih,hh]
    push_cast
    field_simp
    ring

end Schrijver.Loop
