import Schrijver.MatchingCount

/-! # Extending a family of even feasible selections to a pairing -/
noncomputable section
namespace Schrijver.Cutset
open Real Finset Port
open scoped Classical

variable {A I : Type} {H T U R D : Finset A} {a b : A} {q p : A → A}


theorem arbitrary_pairs [Fintype A] (he : Even T.card) : ∃ p, Pairs T p := by
  have hc : 0 < (Port.all T).card := by rw [all_card,count_pos]; exact he
  obtain ⟨p,hp⟩ := card_pos.mp hc
  exact ⟨p,mem_all.mp hp⟩


structure Selections (P : Finset A → Prop) : Prop where
  even : ∀ D, P D → Even D.card
  diff : ∀ D R, P D → P R → P (D \ R)

namespace Selections
variable {P : Finset A → Prop} (h : Selections P)
include h

theorem overlap (hd : P D) (hr : P R) : P (D ∩ R) := by
  have ht : D \ (D \ R) = D ∩ R := by
    ext
    simp only [mem_sdiff,mem_inter]
    tauto
  rw [← ht]
  exact h.diff D _ hd (h.diff _ _ hd hr)

theorem extend [Fintype A] (he : Even T.card) : ∃ p, Pairs T p ∧ ∀ D ⊆ T, P D → Stable p D := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases ht : ∃ R ⊂ T, P R ∧ R.Nonempty
    · obtain ⟨R,hR,hp,hn⟩ := ht
      have hr := h.even R hp
      have hu : Even (T \ R).card := by
        rw [card_sdiff_of_subset hR.1]
        obtain ⟨a,ha⟩ := he
        obtain ⟨b,hb⟩ := hr
        exact ⟨a-b,by omega⟩
      have hs : T \ R ⊂ T := by
        obtain ⟨x,hx⟩ := hn
        exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (hR.1 hx))).2 hx⟩
      obtain ⟨p,h1,h2⟩ := ih R hR hr
      obtain ⟨q,h3,h4⟩ := ih _ hs hu
      refine ⟨join R p q,(pair_join hR.1 h1 h3).1,?_⟩
      intro D hd hf x
      by_cases hx : x ∈ R
      · have h0 := h2 _ inter_subset_right (h.overlap hf hp) x
        simpa [join,hx,h1.member hx] using h0
      · have hq : q x ∉ R := by
          by_cases hy : x ∈ T
          · exact (mem_sdiff.mp (h3.member (mem_sdiff.mpr ⟨hy,hx⟩))).2
          · rwa [h3.fixes (fun h => hy (mem_sdiff.mp h).1)]
        have h0 := h4 _ (sdiff_subset_sdiff hd le_rfl) (h.diff _ _ hf hp) x
        simpa [join,hx,hq] using h0
    · obtain ⟨p,hp⟩ := arbitrary_pairs he
      refine ⟨p,hp,?_⟩
      intro D hd hf
      rcases D.eq_empty_or_nonempty with rfl|hn
      · intro x; simp
      have heq : D = T := by
        by_contra hne
        exact ht ⟨D,Finset.ssubset_iff_subset_ne.mpr ⟨hd,hne⟩,hf,hn⟩
      rw [heq]
      exact hp.stable

end Selections

end Schrijver.Cutset
