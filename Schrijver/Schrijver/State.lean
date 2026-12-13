import Schrijver.ActiveMass

/-! # States on the active vertices and their restrictions -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
  {X Y : Row V} {m : Sys V} {i j : V} {d : ℕ}

/-- Balanced sets of outgoing flags on S with no edge condition yet. -/
structure Local (G : SimpleGraph V) (S : Finset V) (X : Row V) : Prop where
  sub : ∀ i, X i ⊆ nbr G i
  bal : ∀ i ∈ S, 2*(X i).card = deg G i
  off : ∀ i ∉ S, X i = ∅

/-- Each flag towards an inactive vertex is a distinct free end. -/
structure State (G : SimpleGraph V) (S : Finset V) (X : Row V) : Prop
    extends Local G S X where
  flip : ∀ i j, j ∈ near G S i → (j ∈ X i ↔ i ∉ X j)

def locals (G : SimpleGraph V) (S : Finset V) : Finset (Row V) :=
  univ.filter (Local G S)

def states (G : SimpleGraph V) (S : Finset V) : Finset (Row V) :=
  univ.filter (State G S)

@[simp] theorem mem_locals : X ∈ locals G S ↔ Local G S X := by simp [locals]
@[simp] theorem mem_states : X ∈ states G S ↔ State G S X := by simp [states]

def trim (S : Finset V) (X : Row V) : Row V :=
  fun i => if i ∈ S then X i else ∅

def patch (S : Finset V) (X Y : Row V) : Row V :=
  fun i => if i ∈ S then X i else Y i

omit [Fintype V] in
@[simp] theorem trim_on (hi : i ∈ S) (X : Row V) : trim S X i = X i := if_pos hi
omit [Fintype V] in
@[simp] theorem trim_off (hi : i ∉ S) (X : Row V) : trim S X i = ∅ := if_neg hi
omit [Fintype V] in
@[simp] theorem patch_on (hi : i ∈ S) (X Y : Row V) : patch S X Y i = X i := if_pos hi
omit [Fintype V] in
@[simp] theorem patch_off (hi : i ∉ S) (X Y : Row V) : patch S X Y i = Y i := if_neg hi

theorem local_trim (hs : ∀ i, X i ⊆ nbr G i)
    (hb : ∀ i ∈ S, 2*(X i).card = deg G i) : Local G S (trim S X) := by
  refine ⟨fun i => ?_,fun i hi => by rw [trim_on hi]; exact hb i hi,fun _ hi => trim_off hi _⟩
  by_cases hi : i ∈ S
  · rw [trim_on hi]; exact hs _
  · rw [trim_off hi]; exact empty_subset _

theorem State.restrict (h : State G S X) (ht : T ⊆ S) : State G T (trim T X) := by
  refine ⟨local_trim h.sub (fun i hi => h.bal i (ht hi)),fun i j hh => ?_⟩
  obtain ⟨hi,hj,e⟩ := mem_near.mp hh
  rw [trim_on hi,trim_on hj]
  exact h.flip i j (mem_near.mpr ⟨ht hi,ht hj,e⟩)

theorem from_admissible (hx : X ∈ admissible G S) :
    trim S X ∈ states G S ∧ trim (univ \ S) X ∈ locals G (univ \ S) := by
  obtain ⟨hp,hb⟩ := mem_admissible.mp hx
  refine ⟨mem_states.mpr ⟨local_trim hp.sub (fun i _ => hb i),?_⟩,
    mem_locals.mpr (local_trim hp.sub (fun i _ => hb i))⟩
  intro i j e
  rw [trim_on (mem_near.mp e).1,trim_on (mem_near.mp e).2.1]
  exact hp.rev i j e

theorem to_admissible (hx : State G S X) (hy : Local G (univ \ S) Y) :
    patch S X Y ∈ admissible G S := by
  refine mem_admissible.mpr ⟨⟨fun i => ?_,fun i j e => ?_⟩,fun i => ?_⟩
  · by_cases hi : i ∈ S
    · rw [patch_on hi]; exact hx.sub i
    · rw [patch_off hi]; exact hy.sub i
  · rw [patch_on (mem_near.mp e).1,patch_on (mem_near.mp e).2.1]
    exact hx.flip _ _ e
  · by_cases hi : i ∈ S
    · rw [patch_on hi]; exact hx.bal i hi
    · rw [patch_off hi]; exact hy.bal i (by simp [hi])

end Schrijver.Loop
