import Schrijver.RadiusControl
import Schrijver.Estimates

/-! # A telescoping bound using only the missing degrees -/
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


def surcharge (D E L : ℝ) := (3/4+E/(2*L))*(1+1/D)

def bill (N E L : ℝ) :=
  (log N - log (N-E))/2 + surcharge (N-E) E L * (1/(N-E)-1/N)

def graphBill (G : SimpleGraph V) (S : Finset V) (l : ℝ) :=
  ∑ i ∈ S, bill S.card (gaps G S i) l

theorem bill_zero (N L : ℝ) : bill N 0 L = 0 := by simp [bill]

theorem surcharge_step (hd : 0 < D) (he : 1 ≤ E) (hl : 0 < L) :
    surcharge (D+1) (E-1) L ≤ surcharge D E L := by
  unfold surcharge
  have h0 : 0 ≤ E-1 := sub_nonneg.mpr he
  exact mul_le_mul (by gcongr; linarith) (by gcongr; linarith) (by positivity) (by positivity)

theorem step_log (hd : 0 < D) (E : ℝ) (hl : 0 < L) :
    (1/D + (1+E/L)/D^2)/2 ≤
    (log (D+1) - log D)/2 + surcharge D E L * (1/D-1/(D+1)) := by
  have hh := Est.quadratic (show 0 ≤ 1/D by positivity)
  rw [show 1+1/D = (D+1)/D by field_simp,log_div (by positivity) hd.ne'] at hh
  suffices h : (1/D + (1+E/L)/D^2)/2 =
      (1/D-(1/D)^2/2)/2 + surcharge D E L * (1/D-1/(D+1)) by
    rw [h]; linarith only [hh]
  unfold surcharge
  field_simp
  ring

theorem bill_step (hl : 0 < L) (he : 1 ≤ E) (hd : 0 < N-E) :
    (1/(N-E)+(1+E/L)/(N-E)^2)/2 + bill N (E-1) L ≤ bill N E L := by
  have ht : 0 ≤ 1/(N-E+1)-1/N := by
    apply sub_nonneg.mpr
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  rw [bill,bill,show N-(E-1) = N-E+1 by ring]
  linarith only [mul_le_mul_of_nonneg_right (surcharge_step hd he hl) ht,step_log hd E hl]

omit [Fintype V] in
theorem bill_gap (hl : 0 < l) (hi : i ∈ S) (hj : j ∈ lost G S i) :
    edgePart S.card (gaps G S i) l / 2 + bill S.card ((gaps G S i-1:ℕ):ℝ) l ≤
      bill S.card (gaps G S i) l := by
  have he : 1 ≤ gaps G S i := card_pos.mpr ⟨j,hj⟩
  rw [Nat.cast_sub he,Nat.cast_one]
  exact bill_step hl (by exact_mod_cast he) (diagAt_pos G hi)

end Schrijver.Circular
