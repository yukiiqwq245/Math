import Schrijver.CoreBound

/-! # The exact row comparison with zero or one remaining edge -/
noncomputable section
namespace Schrijver.Transfer
open Real Finset
open scoped Classical

open Loop Rows

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
  {X Y : Row V} {P : Duo V} {a b : ℕ} {r : V → ℕ}
variable {W B : Finset V} {s t : V → ℕ} {m : ℕ}
variable {S T U : Finset V} {d : ℕ}
variable {c l : ℕ}

theorem choose_short (hc : Even c) (hl : l ≤ c) (hu : c ≤ l+1)
    (h1 : a ≤ c/2) (h2 : c/2 ≤ a+(c-l)) :
    2^(c-l)*l.choose a = central c := by
  unfold central
  by_cases he : c = l
  · have ha : a = c/2 := by omega
    simp [ha,he]
  obtain ⟨m,hm⟩ := hc
  obtain ⟨j,hj⟩ : ∃ j, m = j+1 := ⟨m-1,by omega⟩
  have h : l = j+(j+1) := by omega
  have heq : l.choose j = l.choose (j+1) := Nat.choose_symm_of_eq_add h
  have he' : c = l+1 := by omega
  rw [show c-l = 1 by omega,show c/2 = j+1 by omega,he',Nat.choose_succ_succ,heq,pow_one,
    two_mul]
  rcases (show a = j ∨ a = j+1 by omega) with rfl|rfl
  · rw [heq]
  · rfl

structure CentralRows (W : Finset V) (l c : ℕ) (t : V → ℕ) : Prop where
  even : Even c
  low : l ≤ c
  high : c ≤ l+1
  range : ∀ i ∈ W, t i ≤ c/2 ∧ c/2 ≤ t i+(c-l)

omit [Fintype V] in
theorem CentralRows.balanced (h : CentralRows W l c t) : balancedRows W t := by
  intro i hi j hj
  have h1 := (h.range i hi).1
  have h2 := (h.range j hj).2
  have h3 := h.high
  omega

omit [Fintype V] in
theorem CentralRows.eval (h : CentralRows W l c t) :
    (2:ℝ)^((c-l)*W.card) * normal W l t = (central c:ℝ)^W.card := by
  rw [normal,pow_mul,← prod_const,← prod_mul_distrib,← prod_const]
  apply prod_congr rfl
  intro i hi
  exact_mod_cast choose_short h.even h.low h.high (h.range i hi).1 (h.range i hi).2

theorem thin_bound (hb : Disjoint B W) (hd : (B ∪ W).card = 2*m+1)
    (hm : 2 ≤ m) (ht : ∀ i ∈ B, t i = m) (he : CentralRows W B.card c t) :
    (2:ℝ)^((c-B.card)*W.card) * (central (2*m):ℝ)^W.card * count (core B W) t ≤
      (2:ℝ)^(pairsIn W) * (central c:ℝ)^W.card * tournament (B ∪ W).card := by
  rw [← he.eval]
  linarith only [mul_le_mul_of_nonneg_left (core_bound hb hd hm ht he.balanced)
    (show 0 ≤ (2:ℝ)^((c-B.card)*W.card) by positivity)]

end Schrijver.Transfer
