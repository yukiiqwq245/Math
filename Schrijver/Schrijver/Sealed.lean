import Schrijver.ExteriorAverage

/-! # The exterior vertices that lose their last free slot -/
noncomputable section
namespace Schrijver.Cutset
open Real Finset Port Loop Exterior Subdivision
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S U R B W : Finset V}
  {X Y : Row V} {i j : V} {d : ℕ} {D K H T J : Finset (V × V)}
  {m : Sys V} {p q κ : V × V → V × V} {σ : Equiv.Perm (V × V)}

@[reducible] local instance decPast : DecidableEq (V × V) := fun a b => Classical.propDecidable (a = b)

def seen (G : SimpleGraph V) (U : Finset V) := (Subdivision.boundary G U).image Prod.snd
def sealed (G : SimpleGraph V) (U R : Finset V) := seen G U \ mixed G U R

theorem seen_profile :
    i ∈ seen G U ↔ 0 < profile (Subdivision.boundary G U) i := by
  rw [seen,mem_image,profile,card_pos,group,filter_nonempty_iff]
  
theorem mixed_mem : i ∈ mixed G U R ↔
    i ∈ seen G U ∧ profile (Subdivision.boundary G U) i < Network.occ Prod.fst (Subdivision.boundary G R) i := by
  simp only [mixed,Closure.partialRows,mem_filter,mem_univ,true_and,seen_profile]

theorem sealed_count (G : SimpleGraph V) (U R : Finset V) :
    (seen G U).card = (sealed G U R).card + (mixed G U R).card := by
  have hs : mixed G U R ⊆ seen G U := fun _ hi => (mixed_mem.mp hi).1
  exact (card_sdiff_add_card_eq_card hs).symm

namespace Division
variable (h : Division G U R)
include h

theorem outside (hi : i ∈ seen G U) :
    i ∈ R ∧ ∃ j ∈ U, j ∈ near G (U ∪ R) i := by
  obtain ⟨⟨j,i⟩,hj,rfl⟩ := mem_image.mp hi
  obtain ⟨he,hj,hn⟩ := boundary_mem.mp hj
  have ht := h.filled j hj _ (mem_nbr.mpr he)
  exact ⟨(mem_union.mp ht).resolve_left hn,j,hj,
    mem_near.mpr ⟨ht,mem_union_left _ hj,he.symm⟩⟩

theorem smaller (hi : i ∈ seen G U) : size G R i < size G (U ∪ R) i := by
  obtain ⟨_,j,hj,hj'⟩ := h.outside hi
  apply card_lt_card
  constructor
  · intro j hx
    obtain ⟨h1,h2,h3⟩ := mem_near.mp hx
    exact mem_near.mpr ⟨mem_union_right _ h1,mem_union_right _ h2,h3⟩
  · exact fun hf => disjoint_left.mp h.sep hj (mem_near.mp (hf hj')).2.1

theorem sealed_full (hi : i ∈ sealed G U R) : Full G (U ∪ R) i := by
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  have hr := (h.outside hi).1
  have hz := le_of_not_gt (fun ht => hn (mixed_mem.mpr ⟨hi,ht⟩))
  have he : rows (Subdivision.boundary G R) i = rows ((Subdivision.boundary G U).image Prod.swap) i := by
    symm
    apply eq_of_subset_of_card_le
    · intro j hj
      exact mem_rows.mpr (h.swap.toInjection.on_subset le_rfl (mem_rows.mp hj))
    · rw [h.swap.profile,← occ_eq]
      exact hz
  rw [Full,size,deg]
  apply le_antisymm (card_le_card (near_sub _ _ _))
  apply card_le_card
  intro j hj
  refine mem_near.mpr ⟨mem_union_right _ hr,?_,mem_nbr.mp hj⟩
  by_cases hR : j ∈ R
  · exact mem_union_right _ hR
  have hx : j ∈ rows ((Subdivision.boundary G U).image Prod.swap) i := by
    rw [← he,boundary_row _ hr]
    exact mem_sdiff.mpr ⟨hj,hR⟩
  obtain ⟨⟨x,y⟩,hh,heq⟩ := mem_image.mp (mem_rows.mp hx)
  cases heq
  exact mem_union_left _ (boundary_mem.mp hh).2.1

end Division

end Schrijver.Cutset
