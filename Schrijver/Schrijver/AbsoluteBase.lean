import Schrijver.UniformI

/-! # An absolute clique bound from order nine -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}



variable {k o : V} {a b t r : ℝ}


variable {W : Finset V} {l u w : ℝ} {H : SimpleGraph V}

variable {N D E L : ℝ} {e : ℕ}

variable {g : ℕ}


theorem three_I (h : S.card = 3) : I ⊤ S ≤ scale S.card * 3 := by
  apply (Ione _ _).trans
  rw [h,Nat.cast_ofNat,← log_le_log_iff one_pos (mul_pos (scale_pos _) (by norm_num)),log_one,
    log_mul (scale_pos _).ne' (by norm_num),scale,log_exp,baseLog]
  have hh := _root_.Schrijver.Bound.lt_log (by decide +kernel : (1:ℚ) < (Box.automatic 3).lo)
  push_cast at hh
  linarith only [hh,Est.C_range.2]

theorem four_I (h : S.card = 4) : I ⊤ S ≤ scale S.card * 8 := by
  apply (Ione _ _).trans
  rw [h,Nat.cast_ofNat,← log_le_log_iff one_pos (mul_pos (scale_pos _) (by norm_num)),log_one,
    log_mul (scale_pos _).ne' (by norm_num),scale,log_exp,baseLog,
    show (4:ℝ) = 2^2 by norm_num,show (8:ℝ) = 2^3 by norm_num,log_pow,log_pow]
  push_cast
  linarith only [log_two_gt_d9,Est.C_range.2]

theorem fixed6 (h : S.card = 6) : I ⊤ S ≤ scale S.card * (9/2) := by
  refine clique_recur (m:=3) (q:=17/10) (A:=3) h (by decide) (by norm_num)
    (by norm_num) (by norm_num) ?_ (by norm_num [tailRate])
  intro U hu
  rw [← hu]
  exact three_I hu

theorem fixed7 (h : S.card = 7) : I ⊤ S ≤ scale S.card * (11/2) := by
  refine clique_recur (m:=4) (q:=2) (A:=8) h (by decide) (by norm_num)
    (by norm_num) (by norm_num) ?_ (by norm_num [tailRate])
  intro U hu
  rw [← hu]
  exact four_I hu

theorem fixed8 (h : S.card = 8) : I ⊤ S ≤ scale S.card * (10) := by
  refine clique_recur (m:=5) (q:=11/5) (A:=30) h (by decide) (by norm_num)
    (by norm_num) (by norm_num) ?_ (by norm_num [tailRate])
  intro U hu
  rw [← hu]
  exact small_I (by omega) (by omega)

theorem fixed9 (h : S.card = 9) : I ⊤ S ≤ scale S.card * (9/5) := by
  refine clique_recur (m:=6) (q:=12/5) (A:=9/2) h (by decide) (by norm_num)
    (by norm_num) (by norm_num) ?_ (by norm_num [tailRate])
  intro U hu
  rw [← hu]
  exact fixed6 hu

theorem fixed10 (h : S.card = 10) : I ⊤ S ≤ scale S.card * (9/5) := by
  refine clique_recur (m:=7) (q:=5/2) (A:=11/2) h (by decide) (by norm_num)
    (by norm_num) (by norm_num) ?_ (by norm_num [tailRate])
  intro U hu
  rw [← hu]
  exact fixed7 hu

theorem fixed11 (h : S.card = 11) : I ⊤ S ≤ scale S.card * (9/5) := by
  refine clique_recur (m:=8) (q:=14/5) (A:=10) h (by decide) (by norm_num)
    (by norm_num) (by norm_num) ?_ (by norm_num [tailRate])
  intro U hu
  simpa only [hu] using fixed8 hu

theorem clique_base (h : 9 ≤ S.card) : I ⊤ S ≤ scale S.card * (9/5) := by
  by_cases h' : 12 ≤ S.card
  · exact (twelve_I h').trans (mul_le_mul_of_nonneg_left (by norm_num) (scale_pos _).le)
  rcases (by omega : S.card = 9 ∨ S.card = 10 ∨ S.card = 11) with hu|hu|hu
  · exact fixed9 hu
  · exact fixed10 hu
  · exact fixed11 hu

end Schrijver.Circular
