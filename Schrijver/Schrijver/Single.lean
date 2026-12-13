import Schrijver.Live
import Schrijver.PatternCover

/-! # Only one neighbour has a choice of terminal -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v j : V}
  {T : Finset (V × V)}

def selectAll (G : SimpleGraph V) (S : Finset V) (v j a : V) :=
  (near G S v).image fun i => (i,if i=j then a else v)

theorem mem_select {a b i : V} :
    (i,b) ∈ selectAll G S v j a ↔ i ∈ near G S v ∧ b = (if i=j then a else v) := by
  simp [selectAll,eq_comm]

theorem select_card (G : SimpleGraph V) (S : Finset V) (v j a : V) :
    (selectAll G S v j a).card = size G S v :=
  card_image_of_injOn (fun _ _ _ _ h => congrArg Prod.fst h)

theorem select_inj (G : SimpleGraph V) (S : Finset V) (v j a : V) :
    sparse (selectAll G S v j a) := by
  rintro ⟨i,b⟩ hi ⟨l,c⟩ hl h
  change i = l at h
  subst l
  exact Prod.ext rfl ((mem_select.mp hi).2.trans (mem_select.mp hl).2.symm)

theorem select_diff (hj : j ∈ near G S v) {a b : V} (hne : a ≠ b) :
    selectAll G S v j a \ selectAll G S v j b = {(j,a)} := by
  ext ⟨i,c⟩
  rw [mem_sdiff,mem_select,mem_select,mem_singleton]
  by_cases hi : i = j
  · subst i
    by_cases h : c = a
    · simp [hj,h,hne]
    · simp [h]
  · simp [hi]; tauto

structure Single (G : SimpleGraph V) (S : Finset V) (v j : V) : Prop where
  at_v : size G S v = deg G v
  at_j : j ∈ near G S v
  many : 2 ≤ q G S v j
  others : ∀ i ∈ near G S v, i ≠ j → q G S v i = 1

theorem Single.selected (h : Single G S v j) (ht : T ∈ terms G S v) (a : V) :
    T ⊆ selectAll G S v j a ↔ ∀ b ∈ rows T j, b = a := by
  obtain ⟨hu,_⟩ := mem_terms.mp ht
  constructor
  · intro hs b hb
    simpa using (mem_select.mp (hs (mem_rows.mp hb))).2
  · rintro hs ⟨i,b⟩ hb
    obtain ⟨hi,hb'⟩ := mem_slots.mp (hu hb)
    refine mem_select.mpr ⟨hi,?_⟩
    split
    · next he =>
      subst i
      exact hs b (mem_rows.mpr hb)
    · next he =>
      have h1 : (free G S v i).card = 1 := h.others i hi he
      exact card_le_one.mp h1.le _ hb' _ (marked hi)

theorem Single.weight (h : Single G S v j) (ht : T ∈ terms G S v) (t : ℝ) :
    ∏ x ∈ T, values G S v t x =
      t^T.card * (if j ∈ groups T then 1/(q G S v j:ℝ) else 1) := by
  have hs := groups_sub (mem_terms.mp ht).1
  have hi := (mem_terms.mp ht).2
  have he : (∏ i ∈ groups T, 1/(q G S v i:ℝ)) =
      if j ∈ groups T then 1/(q G S v j:ℝ) else 1 := by
    by_cases hj : j ∈ groups T
    · rw [if_pos hj]
      refine prod_eq_single_of_mem j hj (fun i hii hn => ?_)
      simp [h.others i (hs hii) hn]
    · rw [if_neg hj]
      refine prod_eq_one fun i hii => ?_
      have hn : i ≠ j := fun he => hj (he ▸ hii)
      simp [h.others i (hs hii) hn]
  rw [← he,groups,prod_image (show Set.InjOn Prod.fst (↑T : Set (V × V)) from hi),
    ← prod_const,← prod_mul_distrib]
  exact prod_congr rfl fun _ _ => by rw [values,mul_one_div]

end Schrijver.Loop
