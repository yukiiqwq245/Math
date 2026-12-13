import Schrijver.Maxima

/-! # Cliques of maximum vertices and their rows of smaller neighbours -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}

def row (G : SimpleGraph V) (S B : Finset V) (i : V) := near G S i \ B

@[simp] theorem mem_row {B : Finset V} :
    i ∈ row G S B v ↔ i ∈ near G S v ∧ i ∉ B := mem_sdiff

structure Block (G : SimpleGraph V) (S B : Finset V) (d : ℕ) : Prop where
  members : B.Nonempty
  peak : ∀ i ∈ B, PeakAt G S d i
  full : ∀ i ∈ B, Full G S i
  clique : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → G.Adj i j
  outside : ∀ i ∈ B, ∀ j ∈ row G S B i, Full G S j ∧ deg G j < d

variable {B : Finset V} {d : ℕ}

theorem Plateau.block (h : Plateau G S d) : ∃ B, Block G S B d := by
  obtain ⟨a,ha⟩ := h.exists_peak
  let B := S.filter (fun i => size G S i = d ∧ (i = a ∨ G.Adj a i))
  have hb (i) : i ∈ B ↔ PeakAt G S d i ∧ (i = a ∨ G.Adj a i) := by
    simp only [B,mem_filter,PeakAt,and_assoc]
  have hs (i) (hi : i ∈ B) := ((hb i).mp hi).1
  have hf (i) (hi : i ∈ B) := h.full _ (hs i hi)
  refine ⟨B,⟨a,(hb a).mpr ⟨ha,Or.inl rfl⟩⟩,hs,hf,?_,?_⟩
  · intro i hi j hj ne
    rcases ((hb i).mp hi).2 with rfl|ei
    · exact ((hb j).mp hj).2.resolve_left ne.symm
    rcases ((hb j).mp hj).2 with rfl|ej
    · exact ei.symm
    exact h.close i j (hs _ hi) (hs _ hj) ne
      ⟨a,mem_inter.mpr ⟨adj_near (hf _ hi) ei.symm,adj_near (hf _ hj) ej.symm⟩⟩
  · intro i hi j hj
    obtain ⟨hn,ho⟩ := mem_row.mp hj
    obtain ⟨ff,ll⟩ := h.clean _ (hs _ hi) j hn
    refine ⟨ff,lt_of_le_of_ne (ll.trans_eq (peak_deg (hf _ hi) (hs _ hi))) ?_⟩
    intro heq
    have hp : PeakAt G S d j := ⟨(mem_near.mp hn).2.1,Eq.trans ff heq⟩
    apply ho
    rw [hb]
    refine ⟨hp,or_iff_not_imp_left.mpr ?_⟩
    intro hja
    rcases ((hb i).mp hi).2 with rfl|ei
    · exact (mem_near.mp hn).2.2
    exact h.close a j ha hp (Ne.symm hja)
      ⟨i,mem_inter.mpr ⟨adj_near (h.full a ha) ei,near_sym.mp hn⟩⟩

namespace Block

theorem deg_eq (h : Block G S B d) (hv : v ∈ B) : deg G v = d :=
  peak_deg (h.full _ hv) (h.peak _ hv)

theorem sub (h : Block G S B d) : B ⊆ S := fun _ hi => (h.peak _ hi).1

theorem inside (h : Block G S B d) (hv : v ∈ B) :
    near G S v ∩ B = B.erase v := by
  ext i
  rw [mem_inter,mem_erase]
  exact ⟨fun ⟨hi,hb⟩ => ⟨(mem_near.mp hi).2.2.ne',hb⟩,
    fun ⟨hn,hb⟩ => ⟨adj_near (h.full _ hv) (h.clique _ hv _ hb hn.symm),hb⟩⟩

theorem row_size (h : Block G S B d) (hv : v ∈ B) :
    (row G S B v).card + B.card = d+1 := by
  have h1 := card_sdiff_add_card_inter (near G S v) B
  rw [h.inside hv,card_erase_of_mem hv,show (near G S v).card = d from (h.peak _ hv).2] at h1
  have h2 := card_pos.mpr h.members
  rw [row]
  omega

theorem same_size (h : Block G S B d) (hu : u ∈ B) (hv : v ∈ B) :
    (row G S B u).card = (row G S B v).card := by
  have h1 := h.row_size hu
  have h2 := h.row_size hv
  omega

end Block

end Schrijver.Loop
