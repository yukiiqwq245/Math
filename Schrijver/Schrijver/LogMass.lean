import Schrijver.ConfinedSets

/-! # Exact logarithms of the orientation count and target -/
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

open Scalar


def priceSum (G : SimpleGraph V) := ∑ i, logProb (deg G i)

theorem log_slack (he : EvenDegrees G) :
    priceSum G - log (signed G) = log (target G) - log (epsilon G) := by
  rw [← slack_formula he,slack,budget_univ,signed_log he,priceSum]
  simp only [price,sum_sub_distrib]
  ring

theorem signed_to_strict (he : EvenDegrees G) (h : signed G < exp (priceSum G)) :
    (epsilon G:ℝ) < target G := by
  apply (Real.log_lt_log_iff (eps_pos he) (target_pos he)).mp
  have hh := log_lt_log (signed_pos he) h
  rw [log_exp] at hh
  exact sub_pos.mp ((log_slack he) ▸ sub_pos.mpr hh)

theorem top_price (he : Even d) (ho : Fintype.card V = d+1) :
    log (signed (⊤ : SimpleGraph V)) = (Fintype.card V:ℝ)*logProb d := by
  have hh : EvenDegrees (⊤ : SimpleGraph V) := by
    intro i; rw [deg_complete,ho,Nat.add_sub_cancel]; exact he
  have hc : CliqueComponents (⊤ : SimpleGraph V) := fun _ _ _ hn => hn
  have hs := log_slack hh
  rw [equality_of_cliques hh hc,sub_self] at hs
  rw [← sub_eq_zero.mp hs,priceSum]
  simp only [deg_complete,ho,Nat.add_sub_cancel,sum_const,card_univ,nsmul_eq_mul]

theorem compare_log (he : EvenDegrees G) (hn : NarrowCase G d)
    (hl : 2*((d:ℝ)+1) ≤ 3*L) :
    graphBill G univ L + (27/10)/((Fintype.card V:ℝ)^2) +
      log (signed (⊤ : SimpleGraph V)) ≤ priceSum G := by
  have ho := hn.order
  have h1 (i : V) : deg G i ≤ d := by have := deg_lt G i; omega
  have h2 := sum_le_sum (s:=univ) (fun i _ =>
    per_vertex_gain hn.large hn.even (h1 i) (he i) (hn.individual i) hl)
  rw [sum_add_distrib,← sum_div,← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at h2
  have h3 : (10:ℝ) ≤ ∑ i, ((d-deg G i:ℕ):ℝ) := by exact_mod_cast hn.ten
  have h4 : (27/10:ℝ)/((d:ℝ)+1)^2 ≤
      27/100*(∑ i, ((d-deg G i:ℕ):ℝ))/((d:ℝ)+1)^2 :=
    div_le_div_of_nonneg_right (by linarith only [h3]) (sq_nonneg _)
  rw [top_price hn.even ho,priceSum,graphBill,card_univ]
  simp only [gaps_all ho,ho,Nat.cast_add,Nat.cast_one] at h2 ⊢
  linarith only [h2,h4]

end Schrijver.Circular
