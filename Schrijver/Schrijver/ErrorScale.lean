import Schrijver.AnchoredError

/-! # Rescaling the anchored error after a triple deletion -/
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


def stepCost (b g : ℕ) (q : ℝ) :=
  9*((b:ℝ)+g-2)^2/q * unitCost b * weightSum b g

theorem cost_nn (hb : 0 < b) (hq : 0 < q) (g : ℕ) : 0 ≤ stepCost b g q := by
  have hh := weight_nn (show 1 ≤ (b:ℝ) by exact_mod_cast hb) (Nat.cast_nonneg (α:=ℝ) g)
  unfold stepCost unitCost; positivity

theorem Sparse.outer_step (h : Sparse G S W g) (ho : o ∈ S) (hw : o ∉ W)
    (hg : 6 ≤ g) (hb : S.card = b+g+1) (hb' : 0 < b) (ha : 0 ≤ A)
    (hq : 0 < q) (hq' : q^2 ≤ (S.card:ℝ)-3)
    (hi : ∀ U ⊆ S, U.card+3 = S.card → I G U ≤ scale U.card * A) :
    costOutside G S o ≤ scale S.card * (stepCost b g q * A) := by
  let N := (S.card:ℝ)-3
  have he (U : Finset V) (hu : U.card + 3 = S.card) : (U.card:ℝ) = N := by
    unfold N; rw [← hu,Nat.cast_add,Nat.cast_ofNat,add_sub_cancel_right]
  have hp : 0 ≤ scale N * A := mul_nonneg (scale_pos _).le ha
  have h1 := h.outer_sum ho hw hg hb hb' hp (fun U hu ht => by
    have hh := hi U hu ht; rw [he U ht] at hh; exact hh)
  have h2 : 3 ≤ N := by
    have hh : (6:ℝ) ≤ S.card := by exact_mod_cast (by omega : 6 ≤ S.card)
    unfold N; linarith
  have h3 : N = (b:ℝ)+g-2 := by unfold N; rw [hb]; push_cast; ring
  have hh := ratio_nine h2 hq hq'
  rw [show N+3 = S.card by unfold N; ring] at hh
  have hw' := weight_nn (show 1 ≤ (b:ℝ) by exact_mod_cast hb') (Nat.cast_nonneg (α:=ℝ) g)
  refine h1.trans ?_
  rw [stepCost,← h3]
  refine le_trans (b:=((9*N^2/q*scale S.card)*A*unitCost b*weightSum b g)) ?_ (le_of_eq (by ring))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh ha)
      (by unfold unitCost; positivity)) hw'

theorem weight_small (hn : 16 ≤ N) (he : 0 ≤ E) (he' : 2*E ≤ N) :
    weightSum N E ≤ 5/4*N^2 := by
  have hp : 0 < N := by linarith
  have hx : E ≤ N/2 := by linarith
  refine le_trans (b:=weightSum N (N/2)) ?_ ?_
  · unfold weightSum; gcongr
  · unfold weightSum; nlinarith

theorem weight_late (hn : 13 ≤ N) (he : 0 ≤ E) (he' : 2*E ≤ N+3) :
    weightSum N E ≤ 8/5*N^2 := by
  have hp : 0 < N := by linarith
  have hx : E ≤ 8/13*N := by linarith
  refine le_trans (b:=weightSum N (8/13*N)) ?_ ?_
  · unfold weightSum; gcongr
  · unfold weightSum; nlinarith

theorem step_lite (hb : 13 ≤ b) (hg : 2*g ≤ b+3) (hq : 0 < q) (_ha : 0 ≤ A)
    (hw : weightSum b g ≤ A*(b:ℝ)^2) :
    stepCost b g q ≤ (9*(3/2)^2/q*(16/25)^2*A) * ((b:ℝ)*(1/2)^b) := by
  have hB : 13 ≤ (b:ℝ) := by exact_mod_cast hb
  have hp : 0 < (b:ℝ) := by linarith
  have hG : 2*(g:ℝ) ≤ b+3 := by exact_mod_cast hg
  have hG' : 0 ≤ (g:ℝ) := Nat.cast_nonneg _
  have hw' := weight_nn (by linarith : 1 ≤ (b:ℝ)) hG'
  have hn : 0 ≤ (b:ℝ)+g-2 := by linarith
  have ht : (b:ℝ)+g-2 ≤ 3/2*b := by linarith
  unfold stepCost unitCost
  calc
    _ ≤ 9*(3/2*(b:ℝ))^2/q * ((1/2)^b*(16/25)^2/((b:ℝ)^2*b)) * (A*(b:ℝ)^2) := by
      gcongr; linarith
    _ = _ := by field_simp

end Schrijver.Circular
