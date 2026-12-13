import Schrijver.LocalNorm

/-! # A norm bound for even families closed under relative complement -/
noncomputable section
namespace Schrijver.Patterns
open Real Finset
open scoped Classical

variable {α ι : Type} {P : Finset (Finset α)} {U A : Finset α}
  {g : α → ι} {w : α → ℝ}

theorem support (P : Finset (Finset α)) (U : Finset α) : ∀ D ∈ fit P U, D ⊆ U :=
  fun _ hd => (mem_fit.mp hd).2

theorem mass_step (hp : Valid P g) (hs : ∀ D ∈ P, D ⊆ U)
    (ha : Atom P A) (hw : ∀ x ∈ U, 0 ≤ w x) :
    mass P w ≤ mass (fit P (U \ A)) w + (∏ x ∈ A, w x)*mass (fit P (avoid g U A)) w := by
  let T := P.filter fun D => A ⊆ D
  have hb : P \ T = fit P (U \ A) := by
    ext D
    rw [mem_sdiff,mem_fit]
    constructor
    · rintro ⟨hd,ht⟩
      have hi := (ha.2.2 D hd).resolve_right fun h => ht (mem_filter.mpr ⟨hd,h⟩)
      exact ⟨hd,fun x hx => mem_sdiff.mpr ⟨hs D hd hx,disjoint_left.mp hi hx⟩⟩
    · rintro ⟨hd,hu⟩
      refine ⟨hd,fun ht => ?_⟩
      obtain ⟨x,hx⟩ := ha.2.1
      exact (mem_sdiff.mp (hu ((mem_filter.mp ht).2 hx))).2 hx
  have hsub : T.image (fun D => D \ A) ⊆ fit P (avoid g U A) := by
    intro B hB
    obtain ⟨D,hd,rfl⟩ := mem_image.mp hB
    obtain ⟨hd,had⟩ := mem_filter.mp hd
    refine mem_fit.mpr ⟨hp.2 D hd A ha.1,?_⟩
    intro x hx
    obtain ⟨hx,hxa⟩ := mem_sdiff.mp hx
    refine mem_filter.mpr ⟨hs D hd hx,fun h => ?_⟩
    obtain ⟨y,hy,he⟩ := mem_image.mp h
    exact hxa (((hp.1 _ hd).2 (had hy) hx he) ▸ hy)
  have hinj : Set.InjOn (fun D => D \ A) (↑T : Set (Finset α)) := by
    intro B hB D hD he
    rw [← sdiff_union_of_subset (mem_filter.mp hB).2,
      ← sdiff_union_of_subset (mem_filter.mp hD).2,show B \ A = D \ A from he]
  unfold mass
  rw [← sum_sdiff (show T ⊆ P from filter_subset _ _),hb]
  apply add_le_add_right
  calc
    _ = (∏ x ∈ A, w x)*∑ D ∈ T.image (fun D => D \ A), ∏ x ∈ D, w x := by
      rw [sum_image hinj,mul_sum]
      refine sum_congr rfl (fun D hd => ?_)
      rw [mul_comm,prod_sdiff (mem_filter.mp hd).2]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun x hx => hw x (hs _ ha.1 hx)))
      exact sum_le_sum_of_subset_of_nonneg hsub (fun D hd _ =>
        prod_nonneg (fun x hx => hw x (hs _ (mem_fit.mp hd).1 hx)))

theorem mass_bound [Fintype ι] (hp : Valid P g) (hs : ∀ D ∈ P, D ⊆ U)
    (hw : ∀ x ∈ U, 0 ≤ w x) : mass P w ≤ bound g U w := by
  induction U using Finset.strongInductionOn generalizing P with
  | _ U ih =>
    by_cases h : ∃ A ∈ P, A.Nonempty
    · obtain ⟨A,ha⟩ := hp.atom h
      have hA := hs _ ha.1
      have h1 := A_lt hA ha.2.1
      have h2 : avoid g U A ⊂ U := ⟨(avoid_sub _ _ _).trans h1.1,fun h => h1.2 (h.trans (avoid_sub _ _ _))⟩
      refine (mass_step hp hs ha hw).trans (le_trans ?_
        (bound_step hA (hp.1 _ ha.1).2 (hp.size ha.1 ha.2.1) hw))
      apply add_le_add
      · exact ih _ h1 (hp.shrink _) (support _ _) (fun x hx => hw x (h1.1 hx))
      · exact mul_le_mul_of_nonneg_left
          (ih _ h2 (hp.shrink _) (support _ _) (fun x hx => hw x (h2.1 hx)))
          (prod_nonneg fun x hx => hw x (hA hx))
    · refine le_trans ?_ (bound_ge _ _ _)
      have h0 : P ⊆ {∅} := by
        intro A ha
        exact mem_singleton.mpr (not_nonempty_iff_eq_empty.mp fun hn => h ⟨A,ha,hn⟩)
      have h1 := sum_le_sum_of_subset_of_nonneg (f:=fun D => ∏ x ∈ D, w x) h0
        (by intro D hd _; rw [mem_singleton.mp hd,prod_empty]; norm_num)
      simpa [mass] using h1

end Schrijver.Patterns
