import Schrijver.Movable

/-! # An injection proving the half bound without binomial estimates -/
noncomputable section
namespace Schrijver.Closure
open Real Finset Port Network Cutset
open scoped Classical

variable {A : Type} {E K D X Y : Finset A} {p : A → A} {a : A} {b : ℕ}

variable [Fintype A]

theorem change_one (hi : Function.Involutive p) (hn : ∀ a ∈ E, p a ≠ a)
    (h0 : 0 < b) (hb : b < E.card) (hd : D ∈ admissible p E b X) :
    ∃ K ∈ powersetCard b E, K ≠ D ∧ ∀ x ∈ E, ¬movable p E x → (x ∈ K ↔ x ∈ D) := by
  obtain ⟨hs,hc⟩ := (adm_mem.mp hd).1
  obtain ⟨a,ha⟩ := card_pos.mp (hc.symm ▸ h0 : 0 < D.card)
  obtain ⟨c,hc'⟩ := card_pos.mp (show 0 < (E \ D).card by rw [card_sdiff_of_subset hs,hc]; omega)
  obtain ⟨hc',hc0⟩ := mem_sdiff.mp hc'
  obtain ⟨u,_,hu,hu'⟩ := free_choice hi hn hd (hs ha)
  obtain ⟨v,hv,hv',hv''⟩ := free_choice hi hn hd hc'
  have he := hu'.mpr ha
  have hm : v ∉ D := fun h => hc0 (hv''.mp h)
  refine ⟨insert v (D.erase u),mem_powersetCard.mpr ⟨insert_subset hv
    ((erase_subset _ _).trans hs),?_⟩,?_,?_⟩
  · rw [card_insert_of_notMem (fun h => hm (mem_erase.mp h).2),card_erase_of_mem he]
    omega
  · intro h
    exact hm (h ▸ mem_insert_self _ _ : v ∈ D)
  · intro x _ hx
    have h1 : x ≠ v := by rintro rfl; contradiction
    have h2 : x ≠ u := by rintro rfl; contradiction
    simp [h1,h2]

theorem local_half (hi : Function.Involutive p) (hn : ∀ a ∈ E, p a ≠ a)
    (h0 : 0 < b) (hb : b < E.card) (X : Finset A) :
    2 * (admissible p E b X).card ≤ E.card.choose b := by
  choose! f hf hne he using fun D (hd : D ∈ admissible p E b X) => change_one hi hn h0 hb hd
  have hinj : Set.InjOn f (↑(admissible p E b X) : Set (Finset A)) := by
    intro D hd K hk h
    apply fixed_ext hi hn hd hk
    intro x hx hn
    rw [← he D hd x hx hn,← he K hk x hx hn,h]
  have dis : Disjoint ((admissible p E b X).image f) (admissible p E b X) := by
    apply disjoint_left.mpr
    intro K hk hk'
    obtain ⟨D,hd,rfl⟩ := mem_image.mp hk
    exact hne _ hd (fixed_ext hi hn hk' hd (he _ hd))
  have h := card_le_card (union_subset (image_subset_iff.mpr hf)
    (show admissible p E b X ⊆ powersetCard b E from
        fun _ hd => mem_powersetCard.mpr (adm_mem.mp hd).1))
  rw [card_union_of_disjoint dis,card_image_of_injOn hinj,card_powersetCard] at h
  rwa [two_mul]

end Schrijver.Closure
