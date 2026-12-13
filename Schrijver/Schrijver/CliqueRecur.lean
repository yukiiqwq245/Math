import Schrijver.CliqueCost

/-! # A uniform comparison principle for complete-graph tails -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


variable {a b k l u z : V}

theorem tail_anti {q : ℝ} (hq : 0 < q) : Antitone (fun b => tailRate b q) := by
  apply antitone_nat_of_succ_le
  intro b
  rw [tailRate,tailRate,Nat.cast_succ,pow_succ,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  field_simp
  linarith only [Nat.cast_nonneg (α:=ℝ) b]

theorem clique_recur_cost {q A : ℝ} (hi : i ∈ S) (hs : S.card = m+3)
    (hm : 3 ≤ m) (hp : 0 < q) (hq : q^2 ≤ (m:ℝ)) (ha : 0 ≤ A)
    (h : ∀ U : Finset V, U.card = m → I ⊤ U ≤ scale m * A) :
    costOutside ⊤ S i ≤ scale S.card * (A * tailRate m q) := by
  have hh := clique_cost hi hs (by omega) h
  rw [hs,Nat.cast_add,Nat.cast_ofNat]
  exact hh.trans (by
    rw [mul_right_comm (scale m),mul_comm A,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (rate_bound hm hp hq) ha)

theorem clique_recur {q A B : ℝ} (hs : S.card = m+3)
    (hm : 3 ≤ m) (hp : 0 < q) (hq : q^2 ≤ (m:ℝ)) (ha : 0 ≤ A)
    (h : ∀ U : Finset V, U.card = m → I ⊤ U ≤ scale m * A)
    (hb : 1 + A * tailRate m q ≤ B) :
    I ⊤ S ≤ scale S.card * B := by
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < S.card)
  refine (I_estimate ⊤ S i).trans ((add_le_add (J_upper hi)
    (clique_recur_cost hi hs hm hp hq ha h)).trans ?_)
  exact by linarith only [mul_le_mul_of_nonneg_left hb (scale_pos (S.card:ℝ)).le]

end Schrijver.Circular
