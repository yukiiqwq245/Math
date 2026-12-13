import Schrijver.Cut
import Schrijver.Bits

/-! # Free ends created by deleting a vertex -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S B : Finset V} {v i j : V}
  {X Y : Row V} {T U : Finset (V × V)} {m : Sys V}

def free (G : SimpleGraph V) (S : Finset V) (v i : V) := nbr G i \ near G (S.erase v) i

def q (G : SimpleGraph V) (S : Finset V) (v i : V) := (free G S v i).card

def slots (G : SimpleGraph V) (S : Finset V) (v : V) :=
  univ.filter fun x : V × V => x.1 ∈ near G S v ∧ x.2 ∈ free G S v x.1

def sparse (T : Finset (V × V)) := Set.InjOn Prod.fst (↑T : Set (V × V))
def attached (Y : Row V) (T : Finset (V × V)) : Row V := fun i => Y i ∪ rows T i
def groups (T : Finset (V × V)) := T.image Prod.fst

def terms (G : SimpleGraph V) (S : Finset V) (v : V) :=
  (slots G S v).powerset.filter sparse

@[simp] theorem mem_slots : (i,j) ∈ slots G S v ↔ i ∈ near G S v ∧ j ∈ free G S v i := by
  simp [slots]

@[simp] theorem mem_terms : T ∈ terms G S v ↔ T ⊆ slots G S v ∧ sparse T := by
  simp [terms]

theorem free_sub (G : SimpleGraph V) (S : Finset V) (v i : V) :
    free G S v i ⊆ nbr G i := sdiff_subset

theorem marked (h : i ∈ near G S v) : v ∈ free G S v i := by
  have he := (mem_near.mp h).2.2.symm
  exact mem_sdiff.mpr ⟨mem_nbr.mpr he,fun h' => (mem_erase.mp (mem_near.mp h').2.1).1 rfl⟩

theorem q_pos (h : i ∈ near G S v) : 0 < q G S v i :=
  card_pos.mpr ⟨v,marked h⟩

theorem q_le (G : SimpleGraph V) (S : Finset V) (v i : V) : q G S v i ≤ deg G i :=
  card_le_card (free_sub G S v i)

theorem near_erase (h : i ∈ near G S v) : near G (S.erase v) i = (near G S i).erase v := by
  have hi : i ≠ v := fun e => self_not_near G S v (e ▸ h)
  ext j
  simp only [mem_near,mem_erase]
  tauto

theorem q_size (h : i ∈ near G S v) : q G S v i + size G S i = deg G i+1 := by
  have he : 0 < (near G S i).card := card_pos.mpr ⟨v,near_sym.mp h⟩
  rw [q,free,card_sdiff_of_subset (near_sub G _ i),near_erase h,
    card_erase_of_mem (near_sym.mp h)]
  have hh := size_le G S i
  unfold deg size at *
  omega

theorem rows_sub (h : T ⊆ slots G S v) (i : V) : rows T i ⊆ free G S v i :=
  fun _ hj => (mem_slots.mp (h (mem_rows.mp hj))).2

theorem groups_sub (h : T ⊆ slots G S v) : groups T ⊆ near G S v := by
  intro a ha
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp ha
  exact (mem_slots.mp (h hij)).1

omit [Fintype V] in
theorem sparse.card_eq (h : sparse T) : (groups T).card = T.card := card_image_of_injOn h

theorem mem_groups : i ∈ groups T ↔ (rows T i).Nonempty := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp h
    exact ⟨_,mem_rows.mpr hab⟩
  · rintro ⟨j,hj⟩
    exact mem_image.mpr ⟨(i,j),mem_rows.mp hj,rfl⟩

theorem sparse.row_card (h : sparse T) (i : V) :
    (rows T i).card = if i ∈ groups T then 1 else 0 := by
  by_cases hi : i ∈ groups T
  · rw [if_pos hi]
    exact le_antisymm (row_size h i) (card_pos.mpr (mem_groups.mp hi))
  · rw [if_neg hi,not_nonempty_iff_eq_empty.mp (mt mem_groups.mpr hi),card_empty]

theorem fresh (hy : Allowed G (S.erase v) Y) (ht : T ⊆ slots G S v) :
    Disjoint (bits Y) T := by
  apply disjoint_left.mpr
  rintro ⟨i,j⟩ hj ht'
  exact (mem_sdiff.mp (mem_slots.mp (ht ht')).2).2 (hy.sub i (mem_bits.mp hj))

theorem attach_bits (Y : Row V) (T : Finset (V × V)) :
    bits (attached Y T) = bits Y ∪ T := by
  ext ⟨i,j⟩; simp [attached]

theorem attach_sub (hy : Allowed G (S.erase v) Y) (ht : T ⊆ slots G S v) (i : V) :
    attached Y T i ⊆ nbr G i :=
  union_subset (hy.sub_nbr i) ((rows_sub ht i).trans (free_sub _ _ _ _))

end Schrijver.Loop
