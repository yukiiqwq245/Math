import Schrijver.Port

/-! # Removing a prescribed pair -/
noncomputable section
namespace Schrijver.Port
open Real Finset
open scoped Classical

variable {V : Type} [Fintype V] {S A : Finset V} {i j : V} {p : V → V}

omit [Fintype V] in
theorem Pairs.pair (h : Pairs S p) (hi : i ∈ S) (_hij : i ≠ j) :
    Stable p {i,j} ↔ p i = j := by
  constructor
  · intro hs
    have hh : p i ∈ ({i,j} : Finset V) := (hs i).mpr (by simp)
    exact mem_singleton.mp ((mem_insert.mp hh).resolve_left ((h.move i).mpr hi))
  · intro he x
    have hj : p j = i := by rw [← he,h.inv]
    have h1 : p x = i ↔ x = j := by rw [← hj,h.inv.injective.eq_iff]
    have h2 : p x = j ↔ x = i := by rw [← he,h.inv.injective.eq_iff]
    simp only [mem_insert,mem_singleton,h1,h2,or_comm]

theorem pair_one (hi : i ≠ j) : (all ({i,j} : Finset V)).card = 1 := by
  rw [card_eq_one]
  refine ⟨Equiv.swap i j,?_⟩
  ext p
  rw [mem_all,mem_singleton]
  constructor
  · intro h
    have he := (h.pair (by simp) hi).mp h.stable
    have he' : p j = i := by rw [← he,h.inv]
    ext x
    by_cases h1 : x = i
    · subst x; simp [he]
    by_cases h2 : x = j
    · subst x; simp [he']
    rw [h.fixes (by simp [h1,h2]),Equiv.swap_apply_of_ne_of_ne h1 h2]
  · rintro rfl
    refine ⟨fun x => Equiv.swap_apply_self i j x,fun x => ?_⟩
    by_cases h1 : x = i
    · subst x; simp [hi.symm]
    by_cases h2 : x = j
    · subst x; simp [hi]
    simp [Equiv.swap_apply_of_ne_of_ne h1 h2,h1,h2]

theorem mate_card (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
    ((all S).filter fun p => p i = j).card = (all (S \ {i,j})).card := by
  have he : (all S).filter (fun p => p i = j) = keep S {i,j} := by
    ext p
    rw [mem_filter,mem_all,mem_keep]
    exact and_congr_right fun h => (h.pair hi hne).symm
  have hs : ({i,j} : Finset V) ⊆ S := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> assumption
  rw [he,keep_card hs,pair_one hne,one_mul]

end Schrijver.Port
