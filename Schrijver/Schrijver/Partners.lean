import Schrijver.PatternBound

/-! # A selected terminal has a forced partner -/
noncomputable section
namespace Schrijver.Patterns
open Real Finset
open scoped Classical

variable {α ι : Type} {P : Finset (Finset α)} {U A : Finset α} {g : α → ι}
  {w : α → ℝ} {e f : α} {a b : ℝ}

theorem Valid.partner (h : Valid P g) (he : ∃ A ∈ P, e ∈ A) :
    ∃ f, g e ≠ g f ∧ (∀ D ∈ P, e ∈ D ↔ f ∈ D) := by
  obtain ⟨A,ha,he⟩ := he
  have hx : (P.filter (fun D => e ∈ D)).Nonempty := ⟨A,mem_filter.mpr ⟨ha,he⟩⟩
  obtain ⟨B,hb,hm⟩ := exists_min_image _ Finset.card hx
  obtain ⟨hb,he'⟩ := mem_filter.mp hb
  have hr : (B.erase e).Nonempty := by
    rw [← card_pos,card_erase_of_mem he']
    have := h.size hb ⟨e,he'⟩
    omega
  obtain ⟨f,hf⟩ := hr
  obtain ⟨hne,hf⟩ := mem_erase.mp hf
  refine ⟨f,fun eq => hne ((h.1 B hb).2 he' hf eq).symm,?_⟩
  intro D hd
  have hh (C) (hc : C ∈ P) (hx : e ∈ C) (hs : C ⊆ B) : f ∈ C :=
    (eq_of_subset_of_card_le hs (hm _ (mem_filter.mpr ⟨hc,hx⟩))).symm ▸ hf
  constructor
  · intro h1
    have h2 := hh _ (h.2 _ hb _ (h.2 _ hb _ hd))
      (mem_sdiff.mpr ⟨he',fun z => (mem_sdiff.mp z).2 h1⟩) sdiff_subset
    exact Classical.byContradiction (fun h3 => (mem_sdiff.mp h2).2 (mem_sdiff.mpr ⟨hf,h3⟩))
  · intro h1
    by_contra h2
    exact (mem_sdiff.mp (hh _ (h.2 _ hb _ hd) (mem_sdiff.mpr ⟨he',h2⟩) sdiff_subset)).2 h1

def evenWeights (w : α → ℝ) (e f : α) (x : α) :=
  if x = e ∨ x = f then √(w e * w f) else w x

theorem preserve (hne : e ≠ f) (hh : ∀ D ∈ P, e ∈ D ↔ f ∈ D)
    (he : 0 ≤ w e) (hf : 0 ≤ w f) : mass P w = mass P (evenWeights w e f) := by
  apply sum_congr rfl
  intro D hd
  by_cases hu : e ∈ D
  · have hv := (hh D hd).mp hu
    have hs : ({e,f} : Finset α) ⊆ D := insert_subset hu (singleton_subset_iff.mpr hv)
    have h1 : (∏ x ∈ D \ {e,f}, w x) = ∏ x ∈ D \ {e,f}, evenWeights w e f x := by
      refine prod_congr rfl fun x hx => ?_
      have h := (mem_sdiff.mp hx).2
      rw [mem_insert,mem_singleton] at h
      rw [evenWeights,if_neg h]
    rw [← prod_sdiff hs,← prod_sdiff (f:=evenWeights w e f) hs,h1]
    simp [hne,evenWeights,← sq,sq_sqrt (mul_nonneg he hf)]
  · refine prod_congr rfl fun x hx => ?_
    have h : ¬(x = e ∨ x = f) := by
      rintro (rfl|rfl)
      · exact hu hx
      · exact hu ((hh D hd).mpr hx)
    rw [evenWeights,if_neg h]

end Schrijver.Patterns
