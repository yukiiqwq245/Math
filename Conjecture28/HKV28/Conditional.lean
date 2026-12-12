import HKV28.Frequencies

open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

open Polynomial Filter Topology
open scoped ComplexConjugate

open HKV.Types HKV.Path
namespace Calib
variable {E A S : Type} [Fintype E] [Fintype A] [Fintype S]
    [DecidableEq E] [DecidableEq A] [DecidableEq S] {G : Net E A} (c : Calib G)

abbrev Fitted (G : Net E A) (a : S → A) := {π : Wiring E S // G.Fit π a}

variable {k : ℕ} {a : S → A}

lemma fit_count (ha : hist a = c.countA k) :
    (∏ e, nways S (hist (X G a e))) * Fintype.card (Fitted G a) =
      Fintype.card (Wiring E S) := by
  let u : Fitted G a ≃ ((e : E) → {π : Perm S // ∀ s, Y G a e (π s) = X G a e s}) :=
    { toFun := fun π e => ⟨π.val e,fun s => Fin.ext (π.property e s)⟩
      invFun := fun v => ⟨fun e => (v e).val, fun e s => congrArg Fin.val ((v e).property s)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr u,Fintype.card_pi,← prod_mul_distrib]
  unfold Wiring
  rw [Fintype.card_pi]
  apply prod_congr rfl
  intro e _
  rw [count_maps,if_pos (c.marginals e ha),Fintype.card_perm]
  exact word_count S _ (hist_sum (X G a e))

lemma v_match (e : E) (ha : hist a = c.countA k) :
    (∏ s, c.v e (G.y e (a s))) = ∏ s, c.v e (G.x e (a s)) := by
  let f := fun i : Fin (G.q e+1) => c.v e i
  change (∏ s, f (Y G a e s)) = ∏ s, f (X G a e s)
  rw [group_prod,group_prod,c.marginals e ha]

lemma one_cancel (e : E) (ha : hist a = c.countA k) :
    (∏ s, c.u e (G.x e (a s)) * c.v e (G.y e (a s))) *
      mon (c.pe e) (hist (X G a e)) = ∏ s, bin (G.q e) (G.x e (a s)) := by
  rw [prod_mul_distrib,c.v_match e ha,← group_prod,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro s _
  change c.u _ _ * c.v _ _ * c.px e (G.x e (a s)) = _
  rw [← c.balance e _ (G.bx e (a s))]
  ring

lemma pay_cancel (ha : hist a = c.countA k) :
    G.pay a * (∏ e, mon (c.pe e) (hist (X G a e))) = mon c.pa (c.countA k) := by
  have hx : (∏ s, c.pa (a s)) = mon c.pa (c.countA k) := by rw [group_prod,ha]
  have hn : 0 < ∏ s, ∏ e, bin (G.q e) (G.x e (a s)) :=
    prod_pos fun s _ => prod_pos fun e _ => bin_pos (G.bx _ _)
  rw [Net.pay,← hx]
  simp only [Net.contribution,c.weights,prod_div_distrib,prod_mul_distrib]
  rw [div_mul_eq_mul_div,div_eq_iff hn.ne']
  rw [Finset.prod_comm (f:=fun s e => c.u e (G.x e (a s))),
    Finset.prod_comm (f:=fun s e => c.v e (G.y e (a s))),
    Finset.prod_comm (f:=fun s e => bin (G.q e) (G.x e (a s)))]
  rw [mul_assoc,← prod_mul_distrib,← prod_mul_distrib]
  rw [← prod_div_distrib]
  apply congrArg (fun z => (∏ s, c.pa (a s)) * z)
  apply prod_congr rfl
  intro e _
  simpa only [prod_mul_distrib] using c.one_cancel e ha

theorem fitted_lower [Nonempty S] (ha : hist a = c.countA k) :
    (Fintype.card (Wiring E S):ℝ) * mon c.pa (c.countA k) ≤
      (Fintype.card (Fitted G a):ℝ) * G.pay a := by
  have hu (e : E) := upper S (hist (X G a e)) (c.pe e)
    (fun i => (c.pe_pos e i).le) (c.pe_sum e ha)
  have hn : (∏ e, (nways S (hist (X G a e)):ℝ) * mon (c.pe e) (hist (X G a e))) ≤ 1 :=
    prod_le_one (fun e _ => mul_nonneg (by positivity)
      (prod_nonneg fun i _ => pow_nonneg (c.pe_pos _ i).le _)) (fun e _ => hu e)
  have hp := mul_le_of_le_one_right
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Fitted G a))) (G.pay_pos a).le) hn
  rw [← c.fit_count ha,← c.pay_cancel ha,Nat.cast_mul,Nat.cast_prod]
  rw [prod_mul_distrib] at hp
  exact le_trans (le_of_eq (by ring)) hp

end Calib
end HKV
