import HKV28.Lifts

open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

/-! Elementary polynomial-loss bounds for probabilities of exact empirical types. -/
namespace Types

lemma mode_factor (k j : ℕ) : k.factorial * k^j ≤ j.factorial * k^k := by
  rcases le_total k j with h|h
  · induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      rw [Nat.factorial_succ,pow_succ,← mul_assoc,mul_assoc (j+1),mul_comm (j+1)]
      exact Nat.mul_le_mul ih (by omega)
  · induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj ih =>
      rw [Nat.factorial_succ,pow_succ,← mul_assoc,mul_assoc (j+1),mul_comm (j+1)] at ih
      exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ hj).trans ih) (by omega)

variable (S : Type) {A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]

def nways (h : A → ℕ) := Fintype.card {a : S → A // hist a = h}
def mon {R : Type} [CommMonoid R] (p : A → R) (h : A → ℕ) := ∏ i, p i ^ h i

theorem mode_count (h j : A → ℕ) (ht : ∑ i, h i = Fintype.card S)
    (jt : ∑ i, j i = Fintype.card S) :
    nways S j * mon h j ≤ nways S h * mon h h := by
  have hp := prod_le_prod' (s:=univ) (fun i _ => mode_factor (h i) (j i))
  rw [prod_mul_distrib,prod_mul_distrib] at hp
  have hh : nways S h * ∏ i, (h i).factorial = (Fintype.card S).factorial :=
    word_count S h ht
  have hj : nways S j * ∏ i, (j i).factorial = (Fintype.card S).factorial :=
    word_count S j jt
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos (Fintype.card S))
  calc
    _ = (nways S j * nways S h) * ((∏ i, (h i).factorial) * (∏ i, h i^j i)) := by
      rw [← hh]; unfold mon; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hp
    _ = _ := by rw [← hj]; unfold mon; ring

variable {S}

omit [DecidableEq S] in
theorem group_prod {R : Type} [CommMonoid R] (a : S → A) (p : A → R) :
    (∏ i, p (a i)) = mon p (hist a) := by
  rw [← Fintype.prod_fiberwise a (fun i => p (a i))]
  apply prod_congr rfl
  intro x _
  calc
    _ = ∏ _ : {i // a i = x}, p x := by
      apply prod_congr rfl
      intro i _
      rw [i.property]
    _ = _ := by simp [hist]

def short (a : S → A) (i : A) : Fin (Fintype.card S+1) :=
  ⟨hist a i,Nat.lt_succ_of_le (hist_le _ _)⟩

omit [DecidableEq S] [Fintype A] in
lemma short_eq (a : S → A) (v : A → Fin (Fintype.card S+1)) :
    short a = v ↔ hist a = fun i => (v i).val :=
  ⟨fun h => by subst v; rfl,
   fun h => funext fun i => Fin.ext (congrFun h i)⟩

lemma fiber_le (h : A → ℕ) (ht : ∑ i, h i = Fintype.card S)
    (v : A → Fin (Fintype.card S+1)) :
    (∑ a : {a : S → A // short a = v}, ∏ i, h (a.val i)) ≤ nways S h * mon h h := by
  let j := fun i => (v i).val
  have hr (a : {a : S → A // short a = v}) : (∏ i, h (a.val i)) = mon h j := by
    rw [group_prod,(short_eq _ _).mp a.property]
  simp_rw [hr]
  rw [sum_const,card_univ,smul_eq_mul,
    Fintype.card_congr (Equiv.subtypeEquivRight (fun a : S → A => short_eq a v))]
  change nways S j * mon h j ≤ _
  by_cases jt : ∑ i, j i = Fintype.card S
  · exact mode_count S h j ht jt
  · have hz : nways S j = 0 := Fintype.card_eq_zero_iff.mpr
      ⟨fun a => jt (by rw [← a.property,hist_sum])⟩
    simp [hz]

theorem nat_lower (h : A → ℕ) (ht : ∑ i, h i = Fintype.card S) :
    Fintype.card S ^ Fintype.card S ≤ (Fintype.card S+1) ^ Fintype.card A *
      (nways S h * mon h h) := by
  have he := Fintype.prod_sum (fun _ : S => h)
  simp only [ht,prod_const,card_univ] at he
  rw [he,← Fintype.sum_fiberwise short]
  refine (sum_le_sum fun v _ => fiber_le h ht v).trans ?_
  simp

def prob (S : Type) [Fintype S] (h : A → ℕ) (i : A) := (h i:ℝ)/Fintype.card S

theorem lower [Nonempty S] (h : A → ℕ) (ht : ∑ i, h i = Fintype.card S) :
    1 ≤ ((Fintype.card S:ℝ)+1)^Fintype.card A * ((nways S h:ℝ) * mon (prob S h) h) := by
  have hN : 0 < (Fintype.card S:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have he : mon (prob S h) h = ((mon h h:ℕ):ℝ) / (Fintype.card S:ℝ)^Fintype.card S := by
    simp [mon,prob,div_pow,prod_div_distrib,prod_pow_eq_pow_sum,ht]
  rw [he,← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast nat_lower h ht

theorem upper (S : Type) [Fintype S] [DecidableEq S] (h : A → ℕ)
    (p : A → ℝ) (hn : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) :
    (nways S h:ℝ) * mon p h ≤ 1 := by
  have he := Fintype.prod_sum (fun _ : S => p)
  simp only [ht,prod_const,card_univ,one_pow] at he
  have hh (a : S → A) : (if hist a = h then mon p h else 0) ≤ ∏ i, p (a i) := by
    split
    · next ha => rw [group_prod,ha]
    · exact prod_nonneg fun _ _ => hn _
  have hs := sum_le_sum (s:=univ) (fun a _ => hh a)
  rw [sum_if,sum_const,card_univ,nsmul_eq_mul,← he] at hs
  exact hs

end Types
end HKV
