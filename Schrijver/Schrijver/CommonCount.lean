import Schrijver.ResidualCover

/-! # Enough common neighbors of each anchored triple -/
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

variable {b : ℕ} {p : V × V} {A q : ℝ}


omit [Fintype V] in
theorem Sparse.outer_set (h : Sparse G S W g) (ho : o ∈ S) (hb : S.card = b+g+1) :
    ∃ T ⊆ S.erase o \ W, T.card = b :=
  (h.smaller (erase_subset o S)).universal_set (by rw [card_erase_of_mem ho,hb]; omega)

omit [Fintype V] in
theorem Sparse.triple_subset (h : Sparse G S W g) (ho : o ∈ S) (hw : o ∉ W)
    (hj : j ∈ S) (hjb : j ∉ W) (hk : k ∈ S) (hsub : T ⊆ S) (ht : T.card + 3 = b+g+1)
    (hn : ∀ z ∈ T, z ≠ o ∧ z ≠ j ∧ z ≠ k) :
    ∃ U ⊆ T, U.card = b ∧ ∀ z ∈ U, Common G o j k z := by
  have he : b ≤ (T \ lost G S k).card := by
    have hh := le_card_sdiff (lost G S k) T
    have hx := h.single k hk
    unfold gaps at hx
    omega
  obtain ⟨U,hu,he⟩ := exists_subset_card_eq he
  refine ⟨U,hu.trans sdiff_subset,he,?_⟩
  intro z hz
  obtain ⟨hz,hm⟩ := mem_sdiff.mp (hu hz)
  obtain ⟨hu,hv,hw'⟩ := hn z hz
  refine ⟨h.confined.univ_adj ho (hsub hz) hu.symm hw,
    h.confined.univ_adj hj (hsub hz) hv.symm hjb,?_⟩
  by_contra ha
  exact hm (lost_mem.mpr ⟨hsub hz,hw'.symm,ha⟩)

theorem Sparse.common_card (h : Sparse G S W g) (ho : o ∈ S) (hw : o ∉ W)
    (hb : S.card = b+g+1) (hp : p ∈ web (S.erase o)) :
    ∃ U ⊆ remain S o p.1 p.2, U.card = b ∧ ∀ z ∈ U, Common G o p.1 p.2 z := by
  obtain ⟨hj,hk,_⟩ := mem_web hp
  have hj' := (mem_erase.mp hj).2
  have hk' := (mem_erase.mp hk).2
  have hs : remain S o p.1 p.2 ⊆ S := fun _ hz => (mem_remain.mp hz).1
  have he := (remain_card ho hp).trans hb
  by_cases hu : p.1 ∈ W
  · by_cases hv : p.2 ∈ W
    · obtain ⟨T,ht,he⟩ := h.outer_set ho hb
      have hc (z) (hz : z ∈ T) : z ∈ remain S o p.1 p.2 ∧ z ∉ W := by
        obtain ⟨ha,hz⟩ := mem_sdiff.mp (ht hz)
        obtain ⟨hn,hh⟩ := mem_erase.mp ha
        exact ⟨mem_remain.mpr ⟨hh,hn,(ne_of_mem_of_not_mem hu hz).symm,
          (ne_of_mem_of_not_mem hv hz).symm⟩,hz⟩
      refine ⟨T,fun _ hz => (hc _ hz).1,he,?_⟩
      intro z hz
      obtain ⟨hs,hz⟩ := hc z hz
      obtain ⟨hh,h1,h2,h3⟩ := mem_remain.mp hs
      exact ⟨(h.confined.univ_adj hh ho h1 hz).symm,(h.confined.univ_adj hh hj' h2 hz).symm,
        (h.confined.univ_adj hh hk' h3 hz).symm⟩
    · obtain ⟨U,hU,he,hh⟩ := h.triple_subset ho hw hk' hv hj' hs he (by
        intro z hz
        obtain ⟨_,h1,h2,h3⟩ := mem_remain.mp hz
        exact ⟨h1,h3,h2⟩)
      refine ⟨U,hU,he,fun z hz => ?_⟩
      obtain ⟨h1,h2,h3⟩ := hh z hz
      exact ⟨h1,h3,h2⟩
  exact h.triple_subset ho hw hj' hu hk' hs he (fun _ hz => (mem_remain.mp hz).2)

end Schrijver.Circular
