import Schrijver.PairExtension
import Schrijver.BlockMean

/-! # Matching the cut positions after selecting the exterior ends -/
noncomputable section
namespace Schrijver.Cutset
open Real Finset Port Loop Exterior Subdivision
open scoped Classical

variable {A I : Type} {H T U R D : Finset A} {a b : A} {q p : A → A}


structure Injection (T H : Finset A) (κ : A → A) : Prop where
  maps : ∀ a ∈ T, κ a ∈ H
  one : Set.InjOn κ (↑T : Set A)

variable {κ : A → A}

theorem Injection.on_subset (hk : Injection T H κ) (hd : D ⊆ T) :
    D.image κ ⊆ H := image_subset_iff.mpr fun _ ha => hk.maps _ (hd ha)

theorem Injection.image_diff (hk : Injection T H κ) (hd : D ⊆ T) (hr : R ⊆ T) :
    (D \ R).image κ = D.image κ \ R.image κ := by
  ext a
  constructor
  · intro ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨hb,hn⟩ := mem_sdiff.mp hb
    refine mem_sdiff.mpr ⟨mem_image_of_mem κ hb,?_⟩
    intro ht
    obtain ⟨c,hc,h⟩ := mem_image.mp ht
    exact hn ((hk.one (hr hc) (hd hb) h) ▸ hc)
  · intro ha
    obtain ⟨ha,h⟩ := mem_sdiff.mp ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨b,mem_sdiff.mpr ⟨hb,fun hh => h (mem_image_of_mem κ hh)⟩,rfl⟩

theorem pin_selection [Fintype A] (hk : Injection T H κ) (hq : Pairs H q) :
    Selections (fun D => D ⊆ T ∧ Stable q (D.image κ)) := by
  constructor
  · rintro D ⟨hd,hs⟩
    have h := stable_even hq (hk.on_subset hd) hs
    rwa [card_image_of_injOn (hk.one.mono hd)] at h
  · rintro D R ⟨hd,hs⟩ ⟨hr,ht⟩
    refine ⟨sdiff_subset.trans hd,?_⟩
    rw [hk.image_diff hd hr]
    exact hs.diff ht

theorem pin_pairs [Fintype A] (he : Even T.card) (hk : Injection T H κ) (hq : Pairs H q) :
    ∃ p, Pairs T p ∧ ∀ D ⊆ T, Stable q (D.image κ) → Stable p D := by
  obtain ⟨p,hp,ht⟩ := (pin_selection hk hq).extend he
  exact ⟨p,hp,fun D hd hs => ht D hd ⟨hd,hs⟩⟩

end Schrijver.Cutset
