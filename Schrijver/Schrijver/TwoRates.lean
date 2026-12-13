import Schrijver.ErrorScale
import Schrijver.PowerDecay

/-! # The two successive rates for every odd order at least twenty-one -/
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


theorem step_early (hb : 16 ≤ b) (hg : 2*g ≤ b) :
    ((b:ℝ)+g+1)^2 * stepCost b g 4 ≤ 2/5 := by
  have hh : 16 ≤ (b:ℝ) := by exact_mod_cast hb
  have he : 2*(g:ℝ) ≤ b := by exact_mod_cast hg
  have hn : (b:ℝ)+g+1 ≤ 25/16*b := by linarith
  have hw := weight_small hh (Nat.cast_nonneg (α:=ℝ) g) he
  have hc := step_lite (by omega : 13 ≤ b) (by omega : 2*g ≤ b+3)
    (by norm_num : (0:ℝ) < 4) (by norm_num) hw
  have ht := mul_le_mul (pow_le_pow_left₀ (by positivity) hn 2) hc
    (cost_nn (by omega) (by norm_num) _) (by positivity)
  linarith only [ht,cubic_decay hb]

theorem step_late (hb : 13 ≤ b) (hg : 2*g ≤ b+3) :
    stepCost b g (15/4) * 2^g ≤ 3/2 := by
  have hh : 13 ≤ (b:ℝ) := by exact_mod_cast hb
  have he : 2*(g:ℝ) ≤ b+3 := by exact_mod_cast hg
  have hw := weight_late hh (Nat.cast_nonneg (α:=ℝ) g) he
  have hc := step_lite hb hg (by norm_num : (0:ℝ) < 15/4) (by norm_num) hw
  linarith only [mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ) ≤ 2^g),late_decay hb hg]

theorem two_rates (hd : 20 ≤ d) (he : Even d) (hg : g = d/3) (hb : b+g = d) :
    ((b:ℝ)+g+1)^2 * stepCost b g 4 * (39/20 + stepCost (b-3) g (15/4)*2^g) ≤ 31/20 := by
  obtain ⟨r,hr⟩ := he
  by_cases hh : 16 ≤ b
  · have h1 := step_early hh (by omega : 2*g ≤ b)
    have h2 := step_late (by omega : 13 ≤ b-3) (by omega : 2*g ≤ b-3+3)
    refine (mul_le_mul h1 (add_le_add (le_refl ((39:ℝ)/20)) h2) ?_ (by norm_num)).trans
      (by norm_num)
    have := cost_nn (by omega : 0 < b-3) (by norm_num : (0:ℝ) < 15/4) g
    positivity
  have h0 : d = 20 ∨ d = 22 := by
    have hx : d < 24 := by omega
    omega
  rcases h0 with h0|h0
  · rw [show b = 14 by omega,show g = 6 by omega]
    norm_num [stepCost,weightSum,unitCost]
  · rw [show b = 15 by omega,show g = 7 by omega]
    norm_num [stepCost,weightSum,unitCost]

end Schrijver.Circular
