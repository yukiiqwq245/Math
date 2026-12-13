import Schrijver.LastError
import Schrijver.ShortResidual
import Schrijver.TwoRates

/-! # The outside contribution for the entire residual range -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


open Marginal
variable {k o : V} {a b t r : ℝ}


variable {W : Finset V} {l u w : ℝ} {H : SimpleGraph V}

variable {N D E L : ℝ} {e : ℕ}

variable {g : ℕ}

variable {b : ℕ} {p : V × V} {A q : ℝ}


theorem Sparse.after_three (h : Sparse G S W g)
    (hd : 20 ≤ d) (he : Even d) (hg : g = d/3) (hb : b+g = d)
    (hn : S.card + 3 = d+1) :
    I G S ≤ scale S.card * (39/20 + stepCost (b-3) g (15/4)*2^g) := by
  obtain ⟨u,hu⟩ := he
  obtain ⟨o,ho,hw⟩ := h.exists_outer (by omega)
  have hsize : 11*g ≤ 4*S.card := by
    by_cases h8 : 8 ≤ g
    · omega
    by_cases h20 : d = 20 <;> omega
  have hh := h.one_short (by omega) (by omega) hsize ho hw
  have hl : 18 ≤ (S.card:ℝ) := by exact_mod_cast (by omega : 18 ≤ S.card)
  have ht := h.outer_step (b:=b-3) (q:=15/4) (A:=(2:ℝ)^g)
    ho hw (by omega) (by omega) (by omega) (by positivity) (by norm_num) (by linarith)
    (by
      intro U hU hN
      exact (h.smaller hU).cover_I (by omega) (by omega) (by omega))
  rw [mul_add]
  exact (I_estimate G S o).trans (add_le_add hh ht)

theorem total_outside (G : SimpleGraph V) (S W : Finset V) (o : V) (d : ℕ) :
    OuterGoal G S W o d := by
  intro hd he hn ho hw h
  let g := d/3
  let b := d-g
  have hb : b+g = d := by unfold b g; omega
  have h1 : 0 < b-3 := by unfold b g; omega
  have h2 : 6 ≤ g := by unfold g; omega
  have hp := cost_nn h1 (by norm_num : (0:ℝ) < 15/4) g
  have hl : 21 ≤ (S.card:ℝ) := by exact_mod_cast (by omega : 21 ≤ S.card)
  have hh := h.outer_step (b:=b) (q:=4) (A:=39/20+stepCost (b-3) g (15/4)*2^g)
    ho hw h2 (by omega) (by omega) (by positivity) (by norm_num) (by linarith)
    (by
      intro U hU hN
      exact (h.smaller hU).after_three hd he rfl hb (by omega))
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (scale_pos _).le)
  have ht := two_rates hd he rfl hb
  have hx : (S.card:ℝ) = (b:ℝ)+g+1 := by rw [hn,← hb]; push_cast; rfl
  have hpos : 0 < (S.card:ℝ) := by linarith
  rw [le_div_iff₀ (pow_pos hpos _),hx,mul_comm,← mul_assoc]
  exact ht

end Schrijver.Circular
