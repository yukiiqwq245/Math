import Schrijver.FreeReserve

/-! # An arbitrary set of additional pairs above a simple graph -/
noncomputable section
namespace Schrijver.Network
open Real Finset Port
open scoped Classical

variable {V A : Type} [Fintype V] {g : A → V} {E T R J : Finset A}
  {c : V → ℕ} {i j u : V} {p : A → A} {b : A} {l z : ℕ}


variable {W : Finset V}

/-- E is a simple graph of ordinary pairs. J contains all additional pairs. -/
structure Filling (g : A → V) (c : V → ℕ) (p : A → A) (E J : Finset A)
    (W : Finset V) (l z : ℕ) : Prop extends Paired p (E ∪ J) where
  sep : Disjoint E J
  added : Stable p J
  live : ∀ b ∈ E ∪ J, g b ∈ W
  free : ∀ u ∈ W, occ g (E ∪ J) u + l ≤ c u
  simple : ∀ i j, i ≠ j → (links g E p i j).card ≤ 1
  extra : ∀ u ∈ W, occ g J u ≤ z

omit [Fintype V] in
theorem link_union (g : A → V) (p : A → A) (i j : V) (E J : Finset A) :
    links g (E ∪ J) p i j = links g E p i j ∪ links g J p i j := by
  ext
  simp only [links,mem_filter,mem_row,mem_union]
  tauto

omit [Fintype V] in
theorem link_card (g : A → V) (i j : V) (h : Paired p J) :
    (links g J p i j).card ≤ occ g J j := by
  rw [occ,← card_image_of_injective (links g J p i j) h.inv.injective]
  apply card_le_card
  intro a ha
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  obtain ⟨hb,he⟩ := mem_filter.mp hb
  exact mem_row.mpr ⟨(h.closed _).mpr (mem_row.mp hb).1,he⟩

namespace Filling
variable (h : Filling g c p E J W l z)
include h

omit [Fintype V] in
theorem parts : Paired p J :=
  ⟨h.inv,h.added,fun _ hb => h.ne _ (mem_union_right _ hb)⟩

omit [Fintype V] in
theorem cut (hb : b ∈ J) : rest p (E ∪ J) b = E ∪ rest p J b := by
  have hd := h.sep.mono_right (h.parts.part hb)
  rw [rest,rest,union_sdiff_distrib,sdiff_eq_self_of_disjoint hd]

omit [Fintype V] in
theorem step (hb : b ∈ J) : Filling g c p E (rest p J b) W l z := by
  have hs : E ∪ rest p J b ⊆ E ∪ J := union_subset_union le_rfl sdiff_subset
  have hh := h.toPaired.smaller b
  rw [h.cut hb] at hh
  exact ⟨hh,h.sep.mono_right sdiff_subset,(h.parts.smaller b).closed,
    fun _ hx => h.live _ (hs hx),fun u hu =>
      (Nat.add_le_add_right (occ_mono g hs u) l).trans (h.free u hu),h.simple,
    fun u hu => (occ_mono g sdiff_subset u).trans (h.extra u hu)⟩

omit [Fintype V] in
theorem before (hb : b ∈ J) :
    Ready g c p (rest p (E ∪ J) b) W (g b) (g (p b)) l z := by
  have h0 : b ∈ E ∪ J := mem_union_right _ hb
  have h1 := h.live b h0
  have h2 := h.live (p b) ((h.closed b).mpr h0)
  refine ⟨h.toPaired.smaller b,h1,h2,fun _ hx => h.live _ (mem_sdiff.mp hx).1,?_,?_⟩
  · intro u hu
    have hv := h.free u hu
    have hx := h.toPaired.subtract h0 g u
    omega
  · intro u _ hn
    rw [h.cut hb,link_union]
    have ht := h.parts.subtract hb g (g (p b))
    rw [marks,unit_same] at ht
    have hv := h.extra _ h2
    have hx := link_card g u (g (p b)) (h.parts.smaller b)
    exact (card_union_le _ _).trans (by have := h.simple _ _ hn; omega)

end Filling

end Schrijver.Network
