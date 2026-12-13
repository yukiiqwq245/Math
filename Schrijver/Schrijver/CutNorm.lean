import Schrijver.TwoRows

/-! # Preservation of the squared row norms under contraction -/
noncomputable section
namespace Schrijver.Closure
open Real Finset Port Network Cutset
open scoped Classical

variable {V A : Type} [Fintype V] {g : A → V} {H T K D : Finset A}
  {p : A → A} {b : V → ℕ} {i j : V} {a : A}
open Network


variable {E : Finset A} {f : V → Finset A → ℝ}

omit [Fintype V] in
theorem split_pow {x : A} (hx : x ∉ E) (w : Finset A → ℝ) :
    ∑ D ∈ (insert x E).powerset, w D = ∑ D ∈ E.powerset, (w D + w (D ∪ {x})) := by
  rw [powerset_insert, sum_union, sum_add_distrib]
  · rw [sum_image]
    · simp [union_singleton]
    · intro D hd K hk h
      have h1 : x ∉ D := fun hh => hx (mem_powerset.mp hd hh)
      have h2 : x ∉ K := fun hh => hx (mem_powerset.mp hk hh)
      simpa [h1,h2] using congrArg (fun S : Finset A => S.erase x) h
  · apply disjoint_left.mpr
    intro D hd h
    obtain ⟨K,hk,rfl⟩ := mem_image.mp h
    exact hx (mem_powerset.mp hd (mem_insert_self _ _))

omit [Fintype V] in
theorem step_norm (h : Paired p E) (ha : a ∈ E) (hc : g a ≠ g (p a))
    (f : V → Finset A → ℝ) (i : V) :
    ∑ D ∈ (atRow g (rest p E a) i).powerset, shrink g p a f i D ^ 2 =
      ∑ D ∈ (atRow g E i).powerset, f i D ^ 2 := by
  have hj : atRow g E i =
      atRow g (rest p E a) i ∪ atRow g (pair p a) i := by
    rw [← at_union,rest,sdiff_union_of_subset (h.part ha)]
  by_cases ht : i = g a ∨ i = g (p a)
  · have hs : ∃ x, atRow g (pair p a) i = {x} := by
      rcases ht with rfl|rfl
      · exact ⟨a,by
          ext b
          simp only [Network.mem_row,pair,mem_insert,mem_singleton]
          exact ⟨fun ⟨hb,he⟩ => hb.resolve_right (fun heq => hc (he.symm.trans (congrArg g heq))),
            fun hb => ⟨.inl hb,congrArg g hb⟩⟩⟩
      · exact ⟨p a,by simp [atRow,pair,filter_insert,hc]⟩
    obtain ⟨x,hx⟩ := hs
    have hn : x ∉ atRow g (rest p E a) i := by
      have h1 : x ∈ atRow g (pair p a) i := hx.symm ▸ mem_singleton_self _
      exact fun h2 => (mem_sdiff.mp (Network.mem_row.mp h2).1).2 (Network.mem_row.mp h1).1
    rw [hj,hx,union_singleton,split_pow hn]
    refine sum_congr rfl fun D _ => ?_
    rw [shrink,if_pos ht,hx,sq_sqrt (by positivity)]
  · have h0 : atRow g (pair p a) i = ∅ := by
      push Not at ht
      simp [atRow,pair,filter_insert,ht.1.symm,ht.2.symm]
    rw [hj,h0,union_empty]
    exact sum_congr rfl fun D _ => by rw [shrink,if_neg ht]

end Schrijver.Closure
