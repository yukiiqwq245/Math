import Schrijver.SmallI

/-! # Three iterations of the complete graph recurrence -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


variable {a b k l u z : V}

theorem nine_I (h : 9 ≤ S.card) : I ⊤ S ≤ scale S.card * (11) := by
  let b := S.card-3
  have he : S.card = b+3 := by unfold b; omega
  have hb : 6 ≤ b := by omega
  have hb' : 6 ≤ (b:ℝ) := by exact_mod_cast hb
  have hq : (3/2:ℝ)^2 ≤ b := by linarith
  refine clique_recur (A:=40) he (by omega) (by norm_num) hq (by norm_num) ?_ ?_
  · intro U hu
    rw [← hu]; exact uniform_I (by omega)
  · have ht := tail_anti (show (0:ℝ) < 3/2 from by norm_num) hb
    norm_num [tailRate] at ht ⊢
    linarith only [ht]

theorem twelve_I (h : 12 ≤ S.card) : I ⊤ S ≤ scale S.card * (5/4) := by
  let b := S.card-3
  have he : S.card = b+3 := by unfold b; omega
  have hb : 9 ≤ b := by omega
  have hb' : 9 ≤ (b:ℝ) := by exact_mod_cast hb
  have hq : (3:ℝ)^2 ≤ b := by linarith
  refine clique_recur (A:=11) he (by omega) (by norm_num) hq (by norm_num) ?_ ?_
  · intro U hu
    rw [← hu]; exact nine_I (by omega)
  · have ht := tail_anti (show (0:ℝ) < 3 from by norm_num) hb
    norm_num [tailRate] at ht ⊢
    linarith only [ht]

theorem fifteen_I (h : 15 ≤ S.card) : I ⊤ S ≤ scale S.card * (101/100) := by
  let b := S.card-3
  have he : S.card = b+3 := by unfold b; omega
  have hb : 12 ≤ b := by omega
  have hb' : 12 ≤ (b:ℝ) := by exact_mod_cast hb
  have hq : (3:ℝ)^2 ≤ b := by linarith
  refine clique_recur (A:=5/4) he (by omega) (by norm_num) hq (by norm_num) ?_ ?_
  · intro U hu
    rw [← hu]; exact twelve_I (by omega)
  · have ht := tail_anti (show (0:ℝ) < 3 from by norm_num) hb
    norm_num [tailRate] at ht ⊢
    linarith only [ht]

end Schrijver.Circular
