import Schrijver.EntryGain

/-! # Deletion of two vertices whose rows differ in at least two places -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}
variable {B : Finset V} {d : ℕ} {w : V}

namespace Block
variable (h : Block G S B d)
include h

theorem near_clique (hu : u ∈ B) (hv : v ∈ B) (hne : u ≠ v) :
    v ∈ near G S u := adj_near (h.full _ hu) (h.clique _ hu _ hv hne)

theorem intact_after (hu : u ∈ B) (hv : v ∈ B) (hne : u ≠ v) :
    intact G (S.erase u) v = row G S B v \ row G S B u := by
  have hh := h.near_clique hu hv hne
  ext i
  rw [mem_intact,near_erase hh,mem_erase,mem_sdiff,mem_row,mem_row]
  constructor
  · rintro ⟨⟨hne',hi⟩,hf⟩
    have hu' : i ∉ near G S u := fun hi' => (full_drop (h.clean hv i hi).1 hi').1 hf
    exact ⟨⟨hi,fun hb => hu' (h.near_clique hu hb hne'.symm)⟩,fun hi' => hu' hi'.1⟩
  · rintro ⟨⟨hi,hb⟩,h'⟩
    have hu' : i ∉ near G S u := fun hi' => h' ⟨hi',hb⟩
    have hne' : i ≠ u := by rintro rfl; exact hb hu
    exact ⟨⟨hne',hi⟩,Eq.trans (size_same hne' hu') (h.clean hv i hi).1⟩

theorem second (he : EvenDegrees G) (hu : u ∈ B) (hv : v ∈ B) (hne : u ≠ v) :
    Stage G (S.erase u) v d (row G S B v \ row G S B u).card := by
  have hh := h.near_clique hu hv hne
  have h1 := size_pos hh
  have h2 := (h.peak _ hv).2
  refine ⟨mem_erase.mpr ⟨hne.symm,h.sub hv⟩,h.deg_eq hv,?_,?_,?_,?_⟩
  · rw [size_drop hh]
    omega
  · rw [h.intact_after hu hv hne]
  · intro i hi
    rw [h.intact_after hu hv hne] at hi
    exact (h.row_deg he hv (mem_sdiff.mp hi).1).2.1
  · intro i hi
    obtain ⟨hm,hf⟩ := mem_opened.mp hi
    rw [near_erase hh] at hm
    exact (open_lt hf).trans_le ((h.clean hv i (mem_erase.mp hm).2).2.trans_eq (h.deg_eq hv))

theorem different (he : EvenDegrees G) (hp : Above G p) (hu : u ∈ B) (hv : v ∈ B)
    (hd : 4 ≤ d) (ht : 2 ≤ (row G S B v \ row G S B u).card) : Descends G p S := by
  have hne : u ≠ v := by rintro rfl; simp at ht
  have h1 := h.row_gain he hp hu
  rw [h.same_size hu hv] at h1
  have h2 := (h.second he hu hv hne).many he hp hd ht
  have hm := mul_le_mul_of_nonneg_right (show ((row G S B v \ row G S B u).card:ℝ)
      ≤ (row G S B v).card by exact_mod_cast card_le_card sdiff_subset)
    ((tests hd (h.even he)).nonneg hd).2.le
  apply descent_two (v:=v) (h.sub hu)
  linarith only [h1,h2,hm]

end Block

end Schrijver.Loop
