import Schrijver.Marked

/-! # The first transfer identity and the upper comparison -/
noncomputable section
namespace Schrijver.Rows
open Real Finset
open scoped Classical

variable {V : Type} {S : Finset V} {P : Duo V} {a b : ℕ} {x y : V}

variable {Z : Duo V → ℝ}

def Exchange (S : Finset V) (a b : ℕ) (Z : Duo V → ℝ) :=
  ∀ P ∈ family S a (b+1), ∀ x ∈ right P, Z P = Z (spread P x)

def rem (a : ℕ) (P : Duo V) : ℝ := (a:ℝ) + 1 - (both P).card

theorem rem_eq (h : P ∈ family S (a+1) b) : rem a P = (left P).card := by
  rw [left_real h,rem,Nat.cast_succ]

theorem rem_pos (h : P ∈ family S a b) : 0 < rem a P := by
  have h0 : 0 ≤ ((left P).card:ℝ) := by positivity
  rw [left_real h] at h0
  rw [rem]
  linarith

theorem rem_pos' (hab : b ≤ a) (h : P ∈ family S (a+1) b) : 0 < rem a P := by
  rw [rem_eq h]
  have := left_sum h
  have := right_sum h
  exact_mod_cast (show 0 < (left P).card by omega)

theorem spread_sum (hab : b ≤ a) (hz : Exchange S a b Z) :
    mass S (a+1) b Z =
      ∑ P ∈ family S a (b+1), (right P).card * (Z P / rem a P) := by
  let f := fun P => Z P / rem a P
  have h1 (P) (hp : P ∈ family S a (b+1)) (x) (hx : x ∈ right P) :
      f P = f (spread P x) := by
    simp only [f,rem,both_spread hx,← hz P hp x hx]
  have h2 (P) (hp : P ∈ family S (a+1) b) (x) (hx : x ∈ left P) :
      f P = f (reduceAt P x) := by
    obtain ⟨h,h'⟩ := shift_back hp hx
    have hh := h1 _ h _ h'
    rw [shift_right_inv hx] at hh
    exact hh.symm
  have he : (∑ P ∈ family S a (b+1), (right P).card * f P) =
      ∑ P ∈ family S (a+1) b, (left P).card * f P := by
    apply le_antisymm
    · exact marked_sum_le _ _ _ _ _ _ spread reduceAt
        (fun _ h _ hx => shift_in h hx) (fun _ h _ hx => shift_back h hx)
        (fun _ _ _ hx => shift_left_inv hx) (fun _ _ _ hx => shift_right_inv hx)
        (fun P h x hx => (h1 P h x hx).le)
    · exact marked_sum_le _ _ _ _ _ _ reduceAt spread
        (fun _ h _ hx => shift_back h hx) (fun _ h _ hx => shift_in h hx)
        (fun _ _ _ hx => shift_right_inv hx) (fun _ _ _ hx => shift_left_inv hx)
        (fun P h x hx => (h2 P h x hx).le)
  rw [show (∑ P ∈ family S a (b+1), (right P).card * (Z P / rem a P)) = _ from he]
  refine sum_congr rfl fun P h => ?_
  dsimp only [f]
  rw [← rem_eq h,mul_div_cancel₀ _ (rem_pos' hab h).ne']

theorem spread_le (hab : b ≤ a) (hz : Exchange S a b Z) (hn : ∀ P, 0 ≤ Z P) :
    mass S (a+1) b Z ≤ mass S a (b+1) Z := by
  rw [spread_sum hab hz]
  apply sum_le_sum
  intro P h
  have hp := rem_pos h
  have hh : ((right P).card:ℝ) ≤ rem a P := by
    rw [right_real h,rem,Nat.cast_succ]
    linarith only [show (b:ℝ) ≤ a by exact_mod_cast hab]
  calc
    _ ≤ rem a P * (Z P / rem a P) := mul_le_mul_of_nonneg_right hh (div_nonneg (hn _) hp.le)
    _ = Z P := mul_div_cancel₀ _ hp.ne'

end Schrijver.Rows
