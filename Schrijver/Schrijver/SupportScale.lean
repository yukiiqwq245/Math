import Schrijver.ConfinedSets

/-! # The scale loss when retaining the universal clique -/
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


theorem support_polynomial (hg : E = 6 ∨ E = 7 ∨ 8 ≤ E)
    (h1 : 2*E+3 ≤ N) (h2 : 3*E-5 ≤ N) :
    (N-2)*E*(2*N-E) ≤ 4*N*(N-E)*(69/100*E-3/5) := by
  rw [← sub_nonneg]
  rcases hg with rfl|rfl|hg
  · obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le h1
    ring_nf
    positivity
  · obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le h1
    ring_nf
    positivity
  · obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le h2
    obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hg
    ring_nf
    positivity

theorem support_log (hg : E = 6 ∨ E = 7 ∨ 8 ≤ E)
    (h1 : 2*E+3 ≤ N) (h2 : 3*E-5 ≤ N) :
    (N/2-1)*(log N-log (N-E)) ≤ 69/100*E-3/5 := by
  have hp : 6 ≤ E := by rcases hg with h|h|h <;> linarith
  have hn : 0 < N := by linarith
  have hd : 0 < N-E := by linarith
  have hh := half_log (show 1 ≤ N/(N-E) from (one_le_div hd).mpr (by linarith))
  rw [log_div hn.ne' hd.ne'] at hh
  refine (mul_le_mul_of_nonneg_left hh (show 0 ≤ N/2-1 by linarith)).trans ?_
  field_simp
  linarith only [support_polynomial hg h1 h2]

theorem cover_scale (hg : 6 ≤ g) (h1 : 2*g+3 ≤ m+g) (h2 : 3*g ≤ m+g+5) :
    Angle.H m ^ g * (scale m * (9/5)) ≤ scale ((m:ℝ)+g) * 2^g := by
  have hm : 1 ≤ m := by omega
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hh := (Wallis.rough hm).2
  unfold Wallis.chi at hh
  have ht : (g:ℝ) = 6 ∨ (g:ℝ) = 7 ∨ 8 ≤ (g:ℝ) := by
    exact_mod_cast (by omega : g = 6 ∨ g = 7 ∨ 8 ≤ g)
  have hu : 3*(g:ℝ) ≤ m+g+5 := by exact_mod_cast h2
  have he := support_log ht (by exact_mod_cast h1 : 2*(g:ℝ)+3 ≤ m+g) (by linarith)
  rw [add_sub_cancel_right] at he
  have hl := _root_.Schrijver.Bound.log_lt
    (by decide +kernel : (Box.automatic (9/5)).hi < 3/5)
  push_cast at hl
  have hH := Angle.H_pos m
  have hs := scale_pos (m:ℝ)
  have hs' := scale_pos ((m:ℝ)+g)
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,scale,scale,log_exp,log_exp,baseLog,baseLog]
  linarith only [he,hl,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) g),
    mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9] : (69:ℝ)/100 ≤ log 2)
      (Nat.cast_nonneg (α:=ℝ) g)]

end Schrijver.Circular
