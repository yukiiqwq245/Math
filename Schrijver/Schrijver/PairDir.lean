import Schrijver.CutRows

/-! # The reconstructed rows orient every edge exactly once -/
noncomputable section
namespace Schrijver.Transfer
open Real Finset
open scoped Classical

open Loop Rows

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
  {X Y : Row V} {P : Duo V} {a b : ℕ} {r : V → ℕ}

omit [Fintype V] in
theorem of_flip (h1 : ∀ i j, j ∈ X i → G.Adj i j)
    (h2 : ∀ i j, G.Adj i j → (j ∈ X i ↔ i ∉ X j)) : Directs G X := by
  constructor
  · intro i j
    refine ⟨fun he => ?_,fun h => h.elim (h1 i j) (fun h' => (h1 j i h').symm)⟩
    exact or_iff_not_imp_right.mpr ((h2 i j he).mpr)
  · intro i j h
    exact (h2 i j (h1 _ _ h)).mp h

theorem Twins.edge (h : Twins G u v) (hp : P ∈ family (nbr G v) a b)
    (hy : Directs (cutPair G u v) Y)
    (hj : j ∈ rebuild G u v P Y i) : G.Adj i j := by
  have hh := mem_family.mp hp
  by_cases h1 : i = u
  · subst i
    rw [left_row,image_swap] at hj
    have hh' := (h.switch (Equiv.swap u v j)).mpr (mem_nbr.mp (hh.1.1 hj))
    rwa [Equiv.swap_apply_self] at hh'
  by_cases h2 : i = v
  · subst i
    rw [right_row h.ne] at hj
    exact mem_nbr.mp (hh.2.1 hj)
  rw [from_others ⟨h1,h2⟩] at hj
  rcases hj with hh'|⟨rfl,hh'⟩|⟨rfl,hh'⟩
  · exact (hy.adj hh').1
  · exact ((h.same _ ⟨h1,h2⟩).mpr (mem_nbr.mp (mem_sdiff.mp hh').1)).symm
  · exact (mem_nbr.mp (mem_sdiff.mp hh').1).symm

theorem Twins.left_flip (h : Twins G u v) (hl : Link G u v P)
    (hy : Directs (cutPair G u v) Y) (e : G.Adj u j) :
    j ∈ rebuild G u v P Y u ↔ u ∉ rebuild G u v P Y j := by
  rw [left_row,image_swap]
  by_cases hj : j = v
  · subst j
    rw [Equiv.swap_apply_right,right_row h.ne,hl e]
  have hj' : others u v j := ⟨e.ne',hj⟩
  have hn : u ∉ Y j := fun h' => (hy.adj h').2.2.1 rfl
  have hm : j ∈ nbr G v := mem_nbr.mpr ((h.same j hj').mp e)
  rw [Equiv.swap_apply_of_ne_of_ne e.ne' hj,from_others hj']
  simp [hn,hm,h.ne]

theorem Twins.right_flip (h : Twins G u v) (hl : Link G u v P)
    (hy : Directs (cutPair G u v) Y) (e : G.Adj v j) :
    j ∈ rebuild G u v P Y v ↔ v ∉ rebuild G u v P Y j := by
  by_cases hj : j = u
  · subst j
    have hh := h.left_flip hl hy e.symm
    tauto
  have hj' : others u v j := ⟨hj,e.ne'⟩
  have hn : v ∉ Y j := fun h' => (hy.adj h').2.2.2 rfl
  rw [right_row h.ne,from_others hj']
  simp [hn,e,h.ne.symm]

theorem Twins.rebuild_dir (h : Twins G u v) (hp : P ∈ family (nbr G v) a b)
    (hl : Link G u v P) (hy : Directs (cutPair G u v) Y) :
    Directs G (rebuild G u v P Y) := by
  refine of_flip (fun _ _ => h.edge hp hy) (fun i j e => ?_)
  by_cases h1 : i = u
  · subst i; exact h.left_flip hl hy e
  by_cases h2 : i = v
  · subst i; exact h.right_flip hl hy e
  by_cases h3 : j = u
  · subst j; have := h.left_flip hl hy e.symm; tauto
  by_cases h4 : j = v
  · subst j; have := h.right_flip hl hy e.symm; tauto
  rw [from_others ⟨h1,h2⟩,from_others ⟨h3,h4⟩]
  have hr := hy.reverse (show (cutPair G u v).Adj i j from ⟨e,⟨h1,h2⟩,⟨h3,h4⟩⟩)
  simp only [h1,h2,h3,h4,false_and,or_false,hr]

end Schrijver.Transfer
