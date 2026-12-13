import Schrijver.Threshold

/-! # The only remaining inequality in the near-complete case -/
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


def OuterGoal (G : SimpleGraph V) (S W : Finset V) (o : V) (d : ℕ) :=
  20 ≤ d → Even d → S.card = d+1 → o ∈ S → o ∉ W →
  Sparse G S W (d/3) →
  costOutside G S o ≤ scale S.card * ((31/20)/(S.card:ℝ)^2)

theorem strict_of_outer (he : EvenDegrees G) (hn : NarrowCase G d)
    (hout : ∀ o, OuterGoal G univ (rare G d) o d) : (epsilon G:ℝ) < target G := by
  obtain ⟨o,ho⟩ := hn.universal
  have hm : o ∉ rare G d := by simp [rare,ho]
  have hs := narrow_sparse he hn
  have hd := hn.large
  have hr := hn.order
  have hc : (univ:Finset V).card = d+1 := by rw [card_univ,hr]
  have ht : 21 ≤ Fintype.card V := by omega
  have ht' : 21 ≤ (univ:Finset V).card := by omega
  have hh : EvenDegrees (⊤ : SimpleGraph V) := by
    intro i; rw [deg_complete,hr,Nat.add_sub_cancel]; exact hn.even
  let L : ℝ := (Fintype.card V:ℝ) - (rare G d).card
  have hl : 2*((d:ℝ)+1) ≤ 3*L := by
    have hsmall : 3*(rare G d).card ≤ d := by have := hs.small; omega
    have he' : 3*((rare G d).card:ℝ) ≤ d := by exact_mod_cast hsmall
    unfold L
    rw [hr,Nat.cast_add,Nat.cast_one]
    linarith
  have hp : 0 < L := by linarith [show (0:ℝ) ≤ d by positivity]
  have hJ := J_confined hs.confined hp (by rw [card_univ]) (mem_univ o) hm
  have ha := (signed_estimate hh o).trans
    (add_le_add le_rfl (outside_clique (mem_univ o) ht'))
  have hb := (I_estimate G univ o).trans (add_le_add
    (hJ.trans (mul_le_mul_of_nonneg_left ha (exp_pos _).le))
    (hout o hd hn.even hc (mem_univ o) hm hs))
  rw [card_univ] at hb
  have hn' : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr (by omega)
  exact signed_to_strict he ((signed_le_I G).trans_lt
    (absorb_cost hn' (scale_pos _) (signed_pos hh) (graphBill_nn (by omega) hp)
      (compare_log he hn hl) (signed_clique_lower hh ht) hb))

end Schrijver.Circular
