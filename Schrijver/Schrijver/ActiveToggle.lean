import Schrijver.Internal
import Schrijver.Normalization

/-! # Balanced localRows with edge conditions on an active set -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
  {X Y : Row V} {m : Sys V} {i j : V} {d : ℕ}

structure Partial (G : SimpleGraph V) (S : Finset V) (X : Row V) : Prop where
  sub : ∀ i, X i ⊆ nbr G i
  rev : ∀ i j, j ∈ near G S i → (j ∈ X i ↔ i ∉ X j)

def localRows (G : SimpleGraph V) (S : Finset V) :=
  univ.filter (Partial G S)
def admissible (G : SimpleGraph V) (S : Finset V) :=
  (localRows G S).filter (Balanced G)
def loose (G : SimpleGraph V) (S : Finset V) (m : Sys V) :=
  (localRows G S).filter fun X => fits G X m

@[simp] theorem mem_localRows : X ∈ localRows G S ↔ Partial G S X := by simp [localRows]
@[simp] theorem mem_admissible : X ∈ admissible G S ↔ Partial G S X ∧ Balanced G X :=
  by simp [admissible]
@[simp] theorem mem_loose : X ∈ loose G S m ↔ Partial G S X ∧ fits G X m :=
  by simp [loose]

theorem Directs_partial (hx : Directs G X) (S : Finset V) : Partial G S X :=
  ⟨hx.sub,fun _ _ e => hx.reverse (mem_near.mp e).2.2⟩

theorem partial_empty (G : SimpleGraph V) (X : Row V) :
    Partial G ∅ X ↔ ∀ i, X i ⊆ nbr G i := by
  exact ⟨fun h => h.sub,fun h => ⟨h,by simp⟩⟩

theorem flags_bits_iff : bits X ⊆ flags G ↔ ∀ i, X i ⊆ nbr G i :=
  ⟨fun h _ _ hx => mem_nbr.mpr (mem_flags.mp (h (mem_bits.mpr hx))),subset_flags⟩

def fixedBits (G : SimpleGraph V) (S : Finset V) (m : Sys V) :=
  (classes (flags G) (localPair m)).filter (Stable (swapInside G S))

theorem fixed_iff : bits X ∈ fixedBits G S m ↔
    (∀ i, X i ⊆ nbr G i) ∧ accepts X m ∧
    ∀ i j, j ∈ near G S i → (j ∈ X i ↔ i ∈ X j) := by
  rw [fixedBits,mem_filter,mem_classes,flags_bits_iff,← accepts_stable,stable_inside,and_assoc]

theorem active_toggle (hx : X ∈ compatible G m) (hy : Y ∈ loose G S m) :
    bits (toggle X Y) ∈ fixedBits G S m := by
  obtain ⟨hx,hp⟩ := mem_compatible.mp hx
  obtain ⟨hy,hq⟩ := mem_loose.mp hy
  refine fixed_iff.mpr ⟨toggle_sub hx.sub hy.sub,?_,?_⟩
  · intro i j
    by_cases hj : j ∈ nbr G i
    · rw [toggle,mem_symmDiff,mem_symmDiff,(hp i).flip j hj,(hq i).flip j hj]
      tauto
    · rw [(hp i).fixes hj]
  · intro i j e
    rw [toggle,toggle,mem_symmDiff,mem_symmDiff,hy.rev _ _ e,hx.reverse (mem_near.mp e).2.2]
    tauto

theorem active_back (hx : X ∈ compatible G m) (hy : bits Y ∈ fixedBits G S m) :
    toggle X Y ∈ loose G S m := by
  obtain ⟨hx,hp⟩ := mem_compatible.mp hx
  obtain ⟨hs,hq,hr⟩ := fixed_iff.mp hy
  refine mem_loose.mpr ⟨⟨toggle_sub hx.sub hs,?_⟩,?_⟩
  · intro i j e
    rw [toggle,toggle,mem_symmDiff,mem_symmDiff,hr _ _ e,hx.reverse (mem_near.mp e).2.2]
    tauto
  · intro i
    refine ⟨(hp i).toPairs,fun j hj => ?_⟩
    rw [toggle,mem_symmDiff,mem_symmDiff,(hp i).flip j hj,hq i j]
    tauto

theorem loose_card (hm : m ∈ systems G) (S : Finset V) :
    (fixedBits G S m).card = (loose G S m).card := by
  obtain ⟨X,hx⟩ := exists_direction hm
  symm
  refine card_bij' (fun Y _ => bits (toggle X Y)) (fun A _ => toggle X (rows A))
    (fun _ hy => active_toggle hx hy) (fun A ha => active_back hx ?_)
    (fun _ _ => by rw [rows_bits,toggle_twice]) (fun _ _ => by rw [toggle_twice,bits_rows])
  rwa [bits_rows]

end Schrijver.Loop
