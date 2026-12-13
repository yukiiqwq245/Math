import Schrijver.BalanceMarks

/-! # Comparing the weighted numbers of opposite transfers -/
noncomputable section
namespace Schrijver.Rows
open Real Finset
open scoped Classical

variable {V : Type} {S : Finset V} {P : Duo V} {a b : ℕ} {x y : V}

variable {Z : Duo V → ℝ}

def Smooth (S : Finset V) (a b : ℕ) (Z : Duo V → ℝ) :=
  ∀ P ∈ family S a b, ∀ z ∈ source S P, Z P ≤ Z (send P z)

theorem send_weight (h : P ∈ family S a b) {z : V × V} (hz : z ∈ source S P) :
    ((left (send P z)).card:ℝ) = rem a P := by
  have h2 := (source_iff.mp hz).1.2
  have hn : z.1 ∉ left P := fun he => (mem_sdiff.mp he).2 h2
  rw [left_send hz,card_insert_of_notMem hn,Nat.cast_succ,left_real h,rem]
  ring

theorem empty_real (h : P ∈ family S a b) :
    ((emptyAt S P).card:ℝ) = S.card - a - b + (both P).card := by
  obtain ⟨⟨hl,ha⟩,hr,hb⟩ := mem_family.mp h
  have h1 : ((emptyAt S P).card:ℝ) + (P.1 ∪ P.2).card = S.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (union_subset hl hr)
  have h2 : ((P.1 ∪ P.2).card:ℝ) + (both P).card = a + (b:ℝ) := by
    rw [← ha,← hb,both]
    exact_mod_cast card_union_add_card_inter P.1 P.2
  linarith only [h1,h2]

theorem smooth_bound (hz : Smooth S a b Z) (hn : ∀ P, 0 ≤ Z P) :
    (∑ P ∈ family S a b,
      ((both P).card:ℝ) * (emptyAt S P).card * (Z P / rem a P)) ≤
      ∑ P ∈ family S a b, (right P).card * Z P := by
  have h1 := marked_sum_le (family S a b) (family S a b) (source S) target
    (fun P => Z P / rem a P) (fun P => Z P / (left P).card)
    send back (fun _ h _ hx => send_in h hx) (fun _ h _ hx => back_in h hx)
    (fun _ _ _ hx => back_send hx) (fun _ _ _ hx => send_back hx) (by
      intro P hp z hz'
      rw [send_weight hp hz']
      exact div_le_div_of_nonneg_right (hz P hp z hz') (rem_pos hp).le)
  simp only [source,target,card_product,Nat.cast_mul] at h1
  refine h1.trans (sum_le_sum (fun P _ => ?_))
  by_cases hh : (left P).card = 0
  · simp only [hh,Nat.cast_zero,zero_mul]
    exact mul_nonneg (by positivity) (hn P)
  · have hq : ((left P).card:ℝ) ≠ 0 := by exact_mod_cast hh
    exact le_of_eq (by field_simp)

end Schrijver.Rows
