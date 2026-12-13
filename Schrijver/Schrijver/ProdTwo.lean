import Schrijver.Model

/-! # A product form of the two-term Cauchy inequality -/
noncomputable section
namespace Schrijver.Patterns
open Real Finset
open scoped Classical

theorem cauchy_two {a b c A B C : ℝ}
    (hc : 0 ≤ c) (hC : 0 ≤ C) (h : c^2 = a^2+b^2) (h' : C^2 = A^2+B^2) :
    a*A+b*B ≤ c*C := by
  have hs : (a*A+b*B)^2 ≤ (c*C)^2 := by
    rw [mul_pow,h,h']
    linarith only [sq_nonneg (a*B-b*A)]
  nlinarith only [hs,mul_nonneg hc hC]

theorem cauchy_prod {α : Type} {s : Finset α} {a b c : α → ℝ}
    (hs : 1 < s.card) (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hc : ∀ i ∈ s, 0 ≤ c i) (he : ∀ i ∈ s, (c i)^2 = (a i)^2+(b i)^2) :
    (∏ i ∈ s, a i)+(∏ i ∈ s, b i) ≤ ∏ i ∈ s, c i := by
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hs
  have hsub : ({x,y} : Finset α) ⊆ s := by
    intro i hi
    rcases mem_insert.mp hi with rfl|h
    · exact hx
    · rwa [mem_singleton.mp h]
  have hh := cauchy_two (hc x hx) (hc y hy) (he x hx) (he y hy)
  let r := s \ {x,y}
  have hr : r ⊆ s := sdiff_subset
  have hx0 := prod_le_prod (s:=r) (f:=a) (g:=c) (fun i hi => ha i (hr hi))
    (fun i hi => by nlinarith only [he i (hr hi),hc i (hr hi),sq_nonneg (b i)])
  have hy0 := prod_le_prod (s:=r) (f:=b) (g:=c) (fun i hi => hb i (hr hi))
    (fun i hi => by nlinarith only [he i (hr hi),hc i (hr hi),sq_nonneg (a i)])
  rw [← prod_sdiff (f:=a) hsub,← prod_sdiff (f:=b) hsub,← prod_sdiff (f:=c) hsub]
  simp only [prod_pair hxy]
  linarith only [mul_le_mul_of_nonneg_right hx0 (mul_nonneg (ha x hx) (ha y hy)),
    mul_le_mul_of_nonneg_right hy0 (mul_nonneg (hb x hx) (hb y hy)),
    mul_le_mul_of_nonneg_left hh (prod_nonneg (s:=r) (fun i hi => hc i (hr hi)))]

end Schrijver.Patterns
