import Schrijver.AffineCharge

/-! # Translation and scaling give an effective resistance estimate -/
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


theorem centered_charge (hi : i ∈ S)
    (h : ∀ x : V → ℝ, 2*(x i-x j) ≤ grounded G S x + r) (x : V → ℝ) (u : ℝ) :
    2*(u*(x i-x j)) ≤ u^2 * energy G S x + r := by
  let c := (∑ k ∈ S, x k) / (S.card:ℝ)
  let y := fun k => u*(x k-c)
  have hc : (S.card:ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr ⟨i,hi⟩)).ne'
  have hy : ∑ k ∈ S, y k = 0 := by
    simp only [y,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,c,mul_div_cancel₀ _ hc,
      sub_self,mul_zero]
  have he : energy G S y = u^2 * energy G S x := by
    rw [energy,energy,mul_sum]
    exact sum_congr rfl fun _ _ => by unfold y; ring
  have hh := h y
  rw [grounded,he,hy,zero_pow (by decide : 2 ≠ 0),add_zero] at hh
  simpa only [y,← mul_sub,sub_sub_sub_cancel_right] using hh

theorem control_of_charge (hr : 0 < r) (hi : i ∈ S)
    (h : ∀ x : V → ℝ, 2*(x i-x j) ≤ grounded G S x + r) : Controls G S i j r := by
  intro x
  have hn : 0 ≤ energy G S x := sum_nonneg fun _ _ => sq_nonneg _
  by_cases hx : x i-x j = 0
  · rw [hx,zero_pow (by decide : 2 ≠ 0)]; exact mul_nonneg hr.le hn
  have hh := centered_charge hi h x (r/(x i-x j))
  rw [div_mul_cancel₀ _ hx,div_pow,div_mul_eq_mul_div] at hh
  have ht : r ≤ r^2 * energy G S x / (x i-x j)^2 := by linarith only [hh]
  apply le_of_mul_le_mul_left _ hr
  linarith only [(le_div_iff₀ (sq_pos_of_ne_zero hx)).mp ht]

theorem edge_control (h : Confined G S W) (hl : 0 < l) (hs : l ≤ S.card - (W.card:ℝ))
    (ho : o ∈ S) (hio : i ≠ o) (hjo : j ≠ o)
    (hi : i ∈ S) (hj : j ∈ S) (hji : j ≠ i) (ha : ¬G.Adj i j) :
    exp (-(edgeRadius G S i j l)/2) * J G S o ≤ J (fill G i j) S o
      := by
  have hp := add_pos (edgePart_pos hl G hi) (edgePart_pos hl G hj)
  exact fill_integral hp ho hi hj hio hji hjo ha
    (control_of_charge hp hi (affine_charge h hl hs hi hj hji ha))

end Schrijver.Circular
