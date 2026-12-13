import Schrijver.Peak
import Schrijver.Down
import Schrijver.Shift

/-! # The open-vertex lemma, equation (8)

All four indices are natural numbers with no parity condition.
The right side attains the bound at the diagonal.
-/
noncomputable section
namespace Schrijver.Open

theorem maximize {s n D B : ℕ} (hs : 1 ≤ s) (hn : s ≤ n) (hd : n ≤ D) (hb : s ≤ B) :
    excess D n (Z B s) ≤ step B s := by
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hb' : (s:ℝ) ≤ B := by exact_mod_cast hb
  have hz := Z_nn hs' hb'
  have hu := (Z_le_half hs' hb').trans_lt (by norm_num : (1:ℝ)/2 < 1)
  induction n, hn using Nat.le_induction generalizing D with
  | base => exact peak hs hd hb
  | succ n h ih =>
    have hn0 : 1 ≤ (n:ℝ) := by exact_mod_cast hs.trans h
    have hd' : (n:ℝ)+1 ≤ D := by exact_mod_cast hd
    rcases le_total (Z B s) (Z D (n+1)) with he|he
    · exact (down hn0 hd' hz he).trans (ih (by omega))
    · have hh := shift hn0 hd' hu he
      rw [show (D:ℝ)-1 = ((D-1:ℕ):ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ D),Nat.cast_one]] at hh
      exact hh.trans (ih (by omega))

theorem vertex {s n D B : ℕ} (hs : 1 ≤ s) (hn : s ≤ n) (hd : n ≤ D) (hb : s ≤ B) :
    G (n*Z B s/D)/n ≤ pot D n/n + step B s := by
  have h := maximize hs hn hd hb
  rw [excess,avg_alt,cost] at h
  linarith only [h]

theorem sharp_vertex {n D : ℕ} (hn : 1 ≤ n) :
    G (n*Z D n/D)/n = pot D n/n + step D n := by
  have h := diag D hn
  rw [excess,avg_alt,cost] at h
  linarith only [h]

end Schrijver.Open
