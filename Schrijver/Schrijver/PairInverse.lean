import Schrijver.PairDir

/-! # Inverse maps for the two marked rows -/
noncomputable section
namespace Schrijver.Transfer
open Real Finset
open scoped Classical

open Loop Rows

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
  {X Y : Row V} {P : Duo V} {a b : ℕ} {r : V → ℕ}

omit [Fintype V] in
theorem dir_zero (hx : Directs G X) (i j : V) :
    j ∈ X i ↔ G.Adj j i ∧ i ∉ X j :=
  ⟨fun h => ⟨(hx.adj h).symm,hx.disjoint _ _ h⟩,fun h => (hx.reverse h.1.symm).mpr h.2⟩

omit [Fintype V] in
theorem image_twice (A : Finset V) (u v : V) :
    (A.image (Equiv.swap u v)).image (Equiv.swap u v) = A := by
  ext i
  rw [image_swap,image_swap,Equiv.swap_apply_self]

theorem record_new (h : Twins G u v) (P : Duo V) (Y : Row V) :
    record u v (rebuild G u v P Y) = P := by
  rw [record,left_row,right_row h.ne,image_twice]

theorem project_new (P : Duo V) (hy : Directs (cutPair G u v) Y) :
    project (cutPair G u v) (rebuild G u v P Y) = Y := by
  ext i j
  rw [mem_project]
  constructor
  · rintro ⟨h1,h2⟩
    rw [from_others h2.2.1] at h1
    rcases h1 with hh|hh|hh
    · exact hh
    · exact (h2.2.2.1 hh.1).elim
    · exact (h2.2.2.2 hh.1).elim
  · intro hj
    have ha := hy.adj hj
    exact ⟨(from_others ha.2.1).mpr (Or.inl hj),ha⟩

theorem Twins.recover (h : Twins G u v) (hx : Directs G X) :
    rebuild G u v (record u v X) (project (cutPair G u v) X) = X := by
  funext i
  by_cases hi : i = u
  · subst i; rw [left_row,record,image_twice]
  by_cases hi' : i = v
  · subst i; rw [right_row h.ne]; rfl
  have ho : others u v i := ⟨hi,hi'⟩
  ext j
  rw [from_others ho,mem_project,cut_adj]
  by_cases hj : j = u
  · subst j
    simp only [record,mem_sdiff,mem_nbr,image_swap,Equiv.swap_apply_of_ne_of_ne hi hi',
      others,ne_eq,not_true_eq_false,false_and,and_false,false_or,or_false,h.ne,not_false_eq_true,
      true_and,← h.same i ho]
    exact (dir_zero hx _ _).symm
  by_cases hj' : j = v
  · subst j
    simp only [record,mem_sdiff,mem_nbr,others,ne_eq,not_true_eq_false,false_and,and_false,
      false_or,h.ne.symm,not_false_eq_true,true_and]
    exact (dir_zero hx _ _).symm
  simp only [hj,hj',false_and,or_false,ho,show others u v j from ⟨hj,hj'⟩,
    and_true]
  exact and_iff_left_of_imp (fun h => hx.adj h)

end Schrijver.Transfer
