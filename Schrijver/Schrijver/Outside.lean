import Schrijver.Dark

/-! # Bounding the discarded configurations by obstructing triangles -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


variable {a b k l u z : V}

theorem high_pair (hj : j ∈ S) (hk : k ∈ S) (hne : j ≠ k) :
    (j,k) ∈ web S ∨ (k,j) ∈ web S := by
  have hh : Fintype.equivFin V j ≠ Fintype.equivFin V k :=
    fun h => hne ((Fintype.equivFin V).injective h)
  rcases lt_or_gt_of_ne hh with h|h
  · exact Or.inl (mem_filter.mpr ⟨mem_product.mpr ⟨hj,hk⟩,h⟩)
  · exact Or.inr (mem_filter.mpr ⟨mem_product.mpr ⟨hk,hj⟩,h⟩)

theorem short_or_bad (i : V) (hx : ∀ j ∈ S, x j ∈ interval) (hi : x i = 0)
    (hs : ¬short S x) :
    ∃ a ∈ web (S.erase i), tri x i a.1 a.2 ≤ 0 := by
  unfold short at hs
  push Not at hs
  obtain ⟨j,hj,k,hk,h⟩ := hs
  have hn : j ≠ k := by
    rintro rfl
    rw [sub_self,abs_zero] at h
    linarith [pi_pos]
  have hc : cos (x j-x k) ≤ 0 :=
    le_of_not_gt fun hh => h.not_gt (gap_quarter (hx j hj) (hx k hk) hh)
  have hp (a : V) (ha : a ∈ S) : 0 < cos (x i-x a) := by
    rw [hi,zero_sub,cos_neg]; exact cos_pos_of_mem_Ioo (hx a ha)
  have hji : j ≠ i := fun he => hc.not_gt (he.symm ▸ hp k hk)
  have hki : k ≠ i := by
    rintro rfl
    rw [← neg_sub,cos_neg] at hc
    exact hc.not_gt (hp j hj)
  have ht : tri x i j k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
    (mul_pos (hp _ hj) (hp _ hk)).le hc
  rcases high_pair (mem_erase.mpr ⟨hji,hj⟩) (mem_erase.mpr ⟨hki,hk⟩) hn with hw|hw
  · exact ⟨_,hw,ht⟩
  exact ⟨_,hw,(tri_swap x i k j).trans_le ht⟩

def costOutside (G : SimpleGraph V) (S : Finset V) (i : V) :=
  ∑ a ∈ web (S.erase i), part G S i a.1 a.2

def errorAt (G : SimpleGraph V) (S : Finset V) (i : V) (x : V → ℝ) :=
  ∑ a ∈ web (S.erase i), dark G S i a.1 a.2 (Function.update x i 0)

theorem short_abs (G : SimpleGraph V) (S : Finset V) (i : V)
    (hx : ∀ j, x j ∈ interval) :
    |form G S (Function.update x i 0)| ≤ headMass G S i x + errorAt G S i x ∧
    headMass G S i x ≤ form G S (Function.update x i 0) + errorAt G S i x := by
  let y := Function.update x i 0
  have hn : 0 ≤ errorAt G S i x := sum_nonneg fun _ _ => dark_nonneg _ _ _ _ _ _
  rw [head_eq]
  by_cases hs : short S y
  · rw [if_pos hs,abs_of_pos (form_positive G hs)]
    exact ⟨le_add_of_nonneg_right hn,le_add_of_nonneg_right hn⟩
  have hy (j) (_ : j ∈ S) : y j ∈ interval := by
    by_cases hj : j = i
    · subst j; rw [show y i = 0 from Function.update_self _ _ _]
      exact ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
    simpa only [y,Function.update_of_ne hj] using hx j
  obtain ⟨a,ha,hh⟩ := short_or_bad i hy (Function.update_self _ _ _) hs
  have hu : |form G S y| ≤ errorAt G S i x := by
    have hh' : dark G S i a.1 a.2 y = |form G S y| := if_pos hh
    rw [← hh']
    change dark G S i a.1 a.2 y ≤ (∑ p ∈ web (S.erase i), dark G S i p.1 p.2 y)
    exact Finset.single_le_sum (f:=fun p : V × V => dark G S i p.1 p.2 y)
      (fun p _ => dark_nonneg G S i p.1 p.2 y) ha
  rw [if_neg hs,zero_add]
  exact ⟨hu,neg_le_iff_add_nonneg'.mp ((neg_le_abs _).trans hu)⟩

end Schrijver.Circular
