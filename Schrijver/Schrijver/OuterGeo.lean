import Schrijver.CoreProjection
import Schrijver.RowPairs

/-! # Neighbours outside the common closed neighbourhood -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}


def exits (G : SimpleGraph V) (B W : Finset V) (i : V) := nbr G i \ (B ∪ W)
def missed (G : SimpleGraph V) (W : Finset V) (i : V) := W.erase i \ nbr G i

namespace TwinSet
variable (h : TwinSet G S B W d)
include h

theorem miss_eq (hi : i ∈ W) :
    (B ∪ W) \ nbr G i = insert i (missed G W i) := by
  ext j
  by_cases he : j = i
  · subst j
    simp [hi]
  have hb : j ∈ B → j ∈ nbr G i := fun hj => h.sub hi hj
  simp only [mem_sdiff,mem_union,mem_insert,he,missed,mem_erase]
  tauto

theorem miss_count (hi : i ∈ W) :
    (missed G W i).card + deg G i = d + (exits G B W i).card := by
  have h1 := card_sdiff_add_card_inter (B ∪ W) (nbr G i)
  have h2 := card_sdiff_add_card_inter (nbr G i) (B ∪ W)
  rw [h.miss_eq hi,card_insert_of_notMem (by simp [missed]),h.order] at h1
  rw [inter_comm (nbr G i),← deg,← exits] at h2
  omega

theorem open_subset (he : EvenDegrees G) :
    opened G S i ⊆ exits G B W i := by
  intro j hj
  obtain ⟨h1,h2⟩ := mem_opened.mp hj
  exact mem_sdiff.mpr ⟨near_sub G S i h1,fun ht => h2 (h.all_full he ht)⟩

theorem intact_out (hv : v ∈ B) (hi : i ∈ W) :
    intact G (S.erase i) v = missed G W i := by
  have hv' := h.row_near hv hi
  ext j
  rw [mem_intact,near_erase (near_sym.mp hv'),mem_erase,missed,mem_sdiff,mem_erase]
  constructor
  · rintro ⟨⟨hne,hj⟩,hf⟩
    have hu : j ∉ nbr G i := by
      intro hj'
      have h0 := mem_near.mpr
        ⟨h.row_sub hi,(mem_near.mp hj).2.1,mem_nbr.mp hj'⟩
      exact (full_drop (h.toBlock.clean hv j hj).1 h0).1 hf
    rw [h.split_near hv] at hj
    exact ⟨⟨hne,(mem_union.mp hj).resolve_left (fun hb => hu (h.sub hi (mem_erase.mp hb).2))⟩,
      hu⟩
  · rintro ⟨⟨hne,hj⟩,hout⟩
    have hn : j ∉ near G S i := fun hh => hout (near_sub _ _ _ hh)
    have hh := h.row_near hv hj
    exact ⟨⟨hne,hh⟩,Eq.trans (size_same hne hn) (h.toBlock.clean hv _ hh).1⟩

theorem next_stage (he : EvenDegrees G) (hv : v ∈ B) (hi : i ∈ W) :
    Stage G (S.erase i) v d (missed G W i).card := by
  have hh := near_sym.mp (h.row_near hv hi)
  refine ⟨mem_erase.mpr ⟨(mem_near.mp hh).2.2.ne',h.toBlock.sub hv⟩,h.toBlock.deg_eq hv,
    ?_,?_,?_,?_⟩
  · rw [size_drop hh,(h.peak _ hv).2]
    have := h.total
    have := h.size_bound
    omega
  · rw [h.intact_out hv hi]
  · intro j hj
    rw [h.intact_out hv hi] at hj
    exact (h.capacities he (mem_erase.mp (mem_sdiff.mp hj).1).2).2.2
  · intro j hj
    obtain ⟨hm,hf⟩ := mem_opened.mp hj
    rw [near_erase hh] at hm
    exact (open_lt hf).trans_le ((h.toBlock.clean hv _ (mem_erase.mp hm).2).2.trans_eq (h.toBlock.deg_eq hv))

end TwinSet

end Schrijver.Loop
