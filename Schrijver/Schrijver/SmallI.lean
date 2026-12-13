import Schrijver.CliqueRecur

/-! # Starting the absolute integral recurrence with the bound one -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


variable {a b k l u z : V}

theorem small_scale {r : ℝ} (h : 3 ≤ r) (hu : r ≤ 5) : 1 ≤ scale r * 30 := by
  have hp : 0 < r := by linarith
  have hb : log r ≤ 161/100 := by
    have ht := _root_.Schrijver.Bound.log_lt (by decide +kernel : (Box.automatic 5).hi < 161/100)
    push_cast at ht
    exact (log_le_log hp hu).trans ht.le
  have hl : (34:ℝ)/10 < log 30 := by
    have ht := _root_.Schrijver.Bound.lt_log (by decide +kernel : (34:ℚ)/10 < (Box.automatic 30).lo)
    push_cast at ht
    exact ht
  rw [← log_le_log_iff one_pos (mul_pos (scale_pos _) (by norm_num)),log_one,
    log_mul (scale_pos _).ne' (by norm_num),scale,log_exp,baseLog]
  linarith only [hl,mul_le_mul_of_nonneg_left hb (show 0 ≤ r/2-1 by linarith),
    mul_le_mul_of_nonneg_left Est.C_range.2.le (show 0 ≤ r-1 by linarith),hu]

theorem small_I (h : 3 ≤ S.card) (hu : S.card ≤ 5) : I ⊤ S ≤ scale S.card * 30 :=
  (Ione _ _).trans (small_scale (by exact_mod_cast h) (by exact_mod_cast hu))

theorem uniform_I (h : 3 ≤ S.card) : I ⊤ S ≤ scale S.card * 40 := by
  generalize hx : S.card = n at *
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    subst n
    by_cases h5 : S.card ≤ 5
    · exact (small_I h h5).trans (mul_le_mul_of_nonneg_left (by norm_num) (scale_pos _).le)
    let b := S.card-3
    have he : S.card = b+3 := by unfold b; omega
    have hb : 3 ≤ b := by omega
    have hb' : 3 ≤ (b:ℝ) := by exact_mod_cast hb
    have hq : (3/2:ℝ)^2 ≤ b := by linarith
    by_cases hh : b ≤ 5
    · refine clique_recur (A:=30) he hb (by norm_num) hq (by norm_num) ?_ ?_
      · intro U hu
        rw [← hu]; exact small_I (by omega) (by omega)
      · have ht := tail_anti (show (0:ℝ) < 3/2 from by norm_num) hb
        norm_num [tailRate] at ht ⊢
        linarith only [ht]
    · refine clique_recur (A:=40) he hb (by norm_num) hq (by norm_num) ?_ ?_
      · intro U hu
        rw [← hu]
        apply ih U.card (by omega) <;> first | rfl | omega
      · have ht := tail_anti (show (0:ℝ) < 3/2 from by norm_num) (by omega : 6 ≤ b)
        norm_num [tailRate] at ht ⊢
        linarith only [ht]

end Schrijver.Circular
