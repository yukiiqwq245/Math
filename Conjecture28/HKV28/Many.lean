import HKV28.Surgery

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

def cost (E : Type) [Fintype E] [DecidableEq E] (L : ℕ) : ℝ :=
  (Fintype.card E:ℝ) * sizeW E L + 1

lemma cost_pos (E : Type) [Fintype E] [DecidableEq E] (L : ℕ) : 0 < cost E L := by
  unfold cost
  positivity

variable [Nonempty S] {k L : ℕ} {a : S → A} {δ : ℝ}

def ok (π : Wiring E S) (L : ℕ) (δ : ℝ) : ℝ :=
  if sparsity π L ≤ δ then 1 else 0

omit [Nonempty S] in
lemma ok_nn (π : Wiring E S) (L : ℕ) (δ : ℝ) : 0 ≤ ok π L δ := by
  unfold ok; split <;> norm_num

lemma half (ha : hist a = c.countA k) (hc : 2 * cost E L ≤ δ * ((k-L:ℕ):ℝ)) :
    (Fintype.card (Fitted G a):ℝ) ≤ 2 * ∑ π : Fitted G a, ok π.val L δ := by
  let C := cost E L * sheets S
  have hN := sheets_pos S
  have hC : 0 < C := mul_pos (cost_pos E L) hN
  have hp (π : Fitted G a) : 2*C ≤
      (bad π.val L).card * ((k-L:ℕ):ℝ) + 2*C*ok π.val L δ := by
    unfold ok
    split
    · rw [mul_one]; exact le_add_of_nonneg_left (by positivity)
    · next h =>
      rw [mul_zero,add_zero]
      have hh := (lt_div_iff₀ hN).mp (lt_of_not_ge h)
      unfold C
      linarith only [mul_le_mul_of_nonneg_right hc hN.le,
        mul_le_mul_of_nonneg_right hh.le (Nat.cast_nonneg (α:=ℝ) (k-L))]
  have hh := sum_le_sum (s:=univ) (fun π _ => hp π)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,← mul_sum] at hh
  have hk : (∑ π : Fitted G a, (bad π.val L).card * ((k-L:ℕ):ℝ)) ≤
      (Fintype.card E:ℝ) * Fintype.card S * ((sizeW E L:ℝ) * Fintype.card (Fitted G a)) := by
    exact_mod_cast c.short_bound a ha L
  have hu : (∑ π : Fitted G a, (bad π.val L).card * ((k-L:ℕ):ℝ)) ≤
      (Fintype.card (Fitted G a):ℝ) * C := by
    refine hk.trans ?_
    unfold C cost sheets
    unfold sheets at hN
    linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Fitted G a))) hN.le]
  apply le_of_mul_le_mul_right _ hC
  linarith only [hh,hu]

omit [Fintype A] [DecidableEq A] [Nonempty S] in
lemma sum_ok (a : S → A) (L : ℕ) (δ : ℝ) :
    (∑ π : Fitted G a, ok π.val L δ) * G.pay a =
    ∑ π : Wiring E S, ok π L δ * (if G.Fit π a then G.pay a else 0) := by
  simp only [mul_ite,mul_zero]
  rw [sum_if,sum_mul]

lemma one_type_lower (ha : hist a = c.countA k) (hc : 2 * cost E L ≤ δ * ((k-L:ℕ):ℝ)) :
    (Fintype.card (Wiring E S):ℝ) * mon c.pa (c.countA k) ≤
      2 * ∑ π : Wiring E S, ok π L δ * (if G.Fit π a then G.pay a else 0) := by
  rw [← sum_ok,← mul_assoc]
  exact (c.fitted_lower ha).trans (mul_le_mul_of_nonneg_right (c.half ha hc) (G.pay_pos _).le)

theorem type_mass (_hs : Fintype.card S = c.D * k) (hc : 2 * cost E L ≤ δ * ((k-L:ℕ):ℝ)) :
    (Fintype.card (Wiring E S):ℝ) * ((nways S (c.countA k):ℝ) * mon c.pa (c.countA k)) ≤
      2 * ∑ π : Wiring E S, ok π L δ * G.Zt π 1 := by
  have ha (a : S → A) :
      (if hist a = c.countA k then
        (Fintype.card (Wiring E S):ℝ) * mon c.pa (c.countA k) else 0) ≤
      2 * ∑ π : Wiring E S, ok π L δ * (if G.Fit π a then G.pay a else 0) := by
    split
    · next h => exact c.one_type_lower h hc
    · apply mul_nonneg (by norm_num)
      apply sum_nonneg
      intro π _
      apply mul_nonneg (ok_nn _ _ _)
      split
      · exact (G.pay_pos _).le
      · exact le_rfl
  have hh := sum_le_sum (s:=univ) (fun a _ => ha a)
  rw [sum_if,sum_const,card_univ,nsmul_eq_mul,← mul_sum,Finset.sum_comm] at hh
  simp_rw [Net.hard_sum]
  rw [mul_left_comm]
  simpa only [Finset.mul_sum] using! hh

def loss (A S : Type) [Fintype A] [Fintype S] : ℝ := 2 * ((Fintype.card S:ℝ)+1)^Fintype.card A

lemma loss_pos (A S : Type) [Fintype A] [Fintype S] : 0 < loss A S := by
  unfold loss
  positivity

theorem abundant (hs : Fintype.card S = c.D * k) (hc : 2 * cost E L ≤ δ * ((k-L:ℕ):ℝ)) :
    ∃ π : Wiring E S, sparsity π L ≤ δ ∧ 1 ≤ loss A S * G.Zt π 1 := by
  have hb := lower (S:=S) (c.countA k) ((c.count_total k).trans hs.symm)
  rw [← c.pa_eq hs] at hb
  have hh : (Fintype.card (Wiring E S):ℝ) ≤
      ∑ π : Wiring E S, loss A S * (ok π L δ * G.Zt π 1) := by
    rw [← mul_sum,loss]
    have hm := c.type_mass hs hc
    have hk := mul_le_mul_of_nonneg_left hm
      (show 0 ≤ ((Fintype.card S:ℝ)+1)^Fintype.card A by positivity)
    linarith only [hk,mul_le_mul_of_nonneg_left hb
      (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Wiring E S)))]
  by_contra! h
  have hx (π : Wiring E S) : loss A S * (ok π L δ * G.Zt π 1) < 1 := by
    unfold ok
    split
    · next hp => simpa only [one_mul] using h π hp
    · simp
  have hi := sum_lt_sum_of_nonempty (univ_nonempty (α:=Wiring E S)) (fun π _ => hx π)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one] at hi
  exact hi.not_ge hh

end Calib
end HKV
