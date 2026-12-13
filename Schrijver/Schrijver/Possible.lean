import Schrijver.PairExtension
import Schrijver.BlockMean

/-! # All boundary selections compatible with a given pairing system -/
noncomputable section
namespace Schrijver.Cutset
open Real Finset Port Loop Exterior Subdivision
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S U R B W : Finset V}
  {X Y : Row V} {i j : V} {d : ℕ} {D K H T J : Finset (V × V)}
  {m : Sys V} {p q κ : V × V → V × V} {σ : Equiv.Perm (V × V)}

@[reducible] local instance : DecidableEq (V × V) := fun a b => Classical.propDecidable (a = b)

def canUse (G : SimpleGraph V) (S : Finset V) (m : Sys V) (D : Finset (V × V)) :=
  D ⊆ Subdivision.boundary G S ∧ ∃ X, Allowed G S X ∧ Stable (localPair m) (bits X ∪ D)

theorem apart (hx : Allowed G S X) (hd : D ⊆ Subdivision.boundary G S) :
    Disjoint (bits X) D := by
  apply disjoint_left.mpr
  rintro ⟨i,j⟩ hi hj
  exact (boundary_mem.mp (hd hj)).2.2 (mem_near.mp (hx.sub i (mem_bits.mp hi))).2.1

theorem bits_attached (X : Row V) (D : Finset (V × V)) :
    bits (fun i => X i ∪ rows D i) = bits X ∪ D := by
  ext ⟨i,j⟩; simp

theorem sub_flags (hx : Allowed G S X) (hd : D ⊆ Subdivision.boundary G S) :
    bits X ∪ D ⊆ flags G := union_subset (subset_flags hx.sub_nbr) (hd.trans (filter_subset _ _))

theorem possible (hm : m ∈ systems G) : Selections (canUse G S m) := by
  constructor
  · rintro D ⟨hd,X,hx,h⟩
    have he := stable_even (by_local hm) (sub_flags hx hd) h
    rw [card_union_of_disjoint (apart hx hd)] at he
    obtain ⟨a,ha⟩ := he
    obtain ⟨b,hb⟩ := hx.even
    exact ⟨a-b,by omega⟩
  · rintro D K ⟨hd,X,hx,h⟩ ⟨hk,Y,hy,h'⟩
    refine ⟨sdiff_subset.trans hd,_,hx.diff hy,?_⟩
    have ht : bits (fun i => X i \ Y i) ∪ (D \ K) = (bits X ∪ D) \ (bits Y ∪ K) := by
      ext ⟨i,j⟩
      have h1 : j ∈ X i → (i,j) ∉ K := fun a => disjoint_left.mp (apart hx hk) (mem_bits.mpr a)
      have h2 : j ∈ Y i → (i,j) ∉ D := fun a => disjoint_left.mp (apart hy hd) (mem_bits.mpr a)
      simp only [mem_bits,mem_union,mem_sdiff]
      tauto
    rw [ht]
    exact h.diff h'

theorem near_code (G : SimpleGraph V) (S : Finset V) : Allowed G S (near G S) :=
  ⟨fun _ => le_rfl,fun _ _ => near_sym⟩

theorem all_possible (hm : m ∈ systems G) : canUse G S m (Subdivision.boundary G S) := by
  refine ⟨le_rfl,near G S,near_code G S,?_⟩
  rintro ⟨i,j⟩
  have hv (a : V) : (i,a) ∈ bits (near G S) ∪ Subdivision.boundary G S ↔ i ∈ S ∧ a ∈ nbr G i := by
    simp only [mem_union,mem_bits,mem_near,boundary_mem,mem_nbr]
    tauto
  rw [localPair,hv,hv,(mem_systems.mp hm i).stable]

theorem pins (hm : m ∈ systems G) :
    ∃ q, Pairs (Subdivision.boundary G S) q ∧ ∀ D, canUse G S m D → Stable q D := by
  have h := possible (S:=S) hm
  obtain ⟨q,hq,ht⟩ := h.extend (h.even _ (all_possible hm))
  exact ⟨q,hq,fun D hd => ht D hd.1 hd⟩

end Schrijver.Cutset
