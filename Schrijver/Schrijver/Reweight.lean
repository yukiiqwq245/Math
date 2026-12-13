import Schrijver.Partners

/-! # The norm bound with a single exceptional group -/
noncomputable section
namespace Schrijver.Patterns
open Real Finset
open scoped Classical

variable {α ι : Type} {P : Finset (Finset α)} {U A : Finset α} {g : α → ι}
  {w : α → ℝ} {e f : α} {a b : ℝ}

theorem pair_cost {x y c : ℝ} (hb : 0 ≤ b) (ha : b ≤ a)
    (hc : 1 ≤ c) (hx : x^2 = 1+a*b) (hy : y^2 = c^2+a*b-b^2) :
    x*y ≤ (1+a*b-b^2/2)*c := by
  have h := mul_nonneg (show 0 ≤ c^2-1 by nlinarith) (mul_nonneg (sub_nonneg.mpr ha) hb)
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hc)
  linarith only [sq_nonneg (c*x-y),congrArg (fun z => c^2*z) hx,hy,h]

theorem loc_left (he : e ∈ U) (hs : ∀ x ∈ U, g x = g e → x = e)
    (h1 : 0 ≤ w e) (h2 : 0 ≤ w f) :
    loc g U (evenWeights w e f) (g e)^2 = 1+w e*w f := by
  have hu : (U.filter (fun x => g x = g e)) = {e} := by
    ext x
    rw [mem_filter,mem_singleton]
    exact ⟨fun h => hs _ h.1 h.2,by rintro rfl; exact ⟨he,rfl⟩⟩
  rw [loc_sq,hu,sum_singleton,evenWeights,if_pos (Or.inl rfl),sq_sqrt (mul_nonneg h1 h2)]

theorem loc_right (hf : f ∈ U) (hne : g e ≠ g f)
    (h1 : 0 ≤ w e) (h2 : 0 ≤ w f) :
    loc g U (evenWeights w e f) (g f)^2 = loc g U w (g f)^2+w e*w f-w f^2 := by
  have ht : f ∈ U.filter (fun x => g x = g f) := mem_filter.mpr ⟨hf,rfl⟩
  have hh : (∑ x ∈ (U.filter (fun x => g x = g f)).erase f, evenWeights w e f x^2) =
      ∑ x ∈ (U.filter (fun x => g x = g f)).erase f, w x^2 := by
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨h,hu⟩ := mem_erase.mp hx
    have hn : x ≠ e := by rintro rfl; exact hne (mem_filter.mp hu).2
    rw [evenWeights,if_neg (not_or.mpr ⟨hn,h⟩)]
  rw [loc_sq,loc_sq,← add_sum_erase _ _ ht,← add_sum_erase _ (fun x => w x^2) ht,hh]
  rw [evenWeights,if_pos (Or.inr rfl),sq_sqrt (mul_nonneg h1 h2)]
  ring

theorem loc_rest {i : ι} (he : i ≠ g e) (hf : i ≠ g f) :
    loc g U (evenWeights w e f) i = loc g U w i := by
  rw [loc,loc]
  congr 2
  apply sum_congr rfl
  intro x hx
  have hi := (mem_filter.mp hx).2
  have hn : ¬(x=e ∨ x=f) := by
    rintro (rfl|rfl)
    · exact he hi.symm
    · exact hf hi.symm
  rw [evenWeights,if_neg hn]

end Schrijver.Patterns
