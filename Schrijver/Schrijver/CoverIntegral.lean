import Schrijver.StarIntegral

/-! # Integrating outside a universal clique -/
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


omit [Fintype V] in
theorem Confined.univ_adj (h : Confined G S W) (hi : i ∈ S) (hj : j ∈ S) (hn : i ≠ j)
    (hw : i ∉ W) : G.Adj i j := by
  by_contra ha
  exact hw (h hi hj hn ha)

theorem I_complete (ha : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → G.Adj i j) :
    I G S = I ⊤ S := by
  have hh (x : V → ℝ) : form G S x = form ⊤ S x := by
    rw [complete_form]
    exact prod_congr rfl fun e he =>
      if_pos (ha _ (mem_web he).1 _ (mem_web he).2.1 (mem_web he).2.2)
  simp only [I,hh]

theorem cover_integral (h : Confined G S W) (ht : T ⊆ S \ W) (hp : 0 < T.card)
    (he : T.card + g = S.card) :
    I G S ≤ Angle.H T.card ^ g * I ⊤ T := by
  induction g generalizing S with
  | zero =>
    have hs : T = S := eq_of_subset_of_card_le (ht.trans sdiff_subset)
      (by omega)
    subst S
    rw [pow_zero,one_mul]
    exact le_of_eq (I_complete fun _ hi _ hj hn =>
      h.univ_adj hi hj hn (mem_sdiff.mp (ht hi)).2)
  | succ g ih =>
    have hn : ¬ S ⊆ T := fun hu => by have := card_le_card hu; omega
    obtain ⟨i,hi,he'⟩ := not_subset.mp hn
    have h1 : T ⊆ S.erase i \ W := by
      intro j hj
      obtain ⟨ha,hb⟩ := mem_sdiff.mp (ht hj)
      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne_of_mem_of_not_mem hj he',ha⟩,hb⟩
    have ha (j : V) (hj : j ∈ T) : G.Adj i j := by
      obtain ⟨hu,hw⟩ := mem_sdiff.mp (ht hj)
      exact (h.univ_adj hu hi (ne_of_mem_of_not_mem hj he') hw).symm
    have hb := ih (h.restrict (erase_subset i S)) h1 (by rw [card_erase_of_mem hi]; omega)
    rw [pow_succ',mul_assoc]
    exact (star_delete hi hp (ht.trans sdiff_subset) ha).trans
      (mul_le_mul_of_nonneg_left hb (Angle.H_pos _).le)

omit [Fintype V] in
theorem Sparse.universal_set (h : Sparse G S W g) (hn : m + g = S.card) :
    ∃ T ⊆ S \ W, T.card = m := by
  have hh : m ≤ (S \ W).card := by
    have := le_card_sdiff W S
    have := h.small
    omega
  exact exists_subset_card_eq hh

end Schrijver.Circular
