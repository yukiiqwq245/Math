import Schrijver.MatchingCount

/-! # The partition sum on an active vertex set -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}

abbrev Row (V : Type) := V → Finset V
abbrev Sys (V : Type) := V → V → V

def near (G : SimpleGraph V) (S : Finset V) (i : V) :=
  if i ∈ S then nbr G i ∩ S else ∅

def size (G : SimpleGraph V) (S : Finset V) (i : V) := (near G S i).card

def systems (G : SimpleGraph V) := Fintype.piFinset fun i => Port.all (nbr G i)
def accepts (X : Row V) (m : Sys V) := ∀ i, Port.Stable (m i) (X i)

structure Allowed (G : SimpleGraph V) (S : Finset V) (X : Row V) : Prop where
  sub : ∀ i, X i ⊆ near G S i
  sym : ∀ i j, j ∈ X i ↔ i ∈ X j

def codes (G : SimpleGraph V) (S : Finset V) := univ.filter (Allowed G S)
def works (G : SimpleGraph V) (S : Finset V) (m : Sys V) :=
  (codes G S).filter fun X => accepts X m

def ways (G : SimpleGraph V) (S : Finset V) (m : Sys V) := ((works G S m).card:ℝ)
def total (G : SimpleGraph V) (S : Finset V) := ∑ m ∈ systems G, ways G S m
def F (G : SimpleGraph V) (S : Finset V) := total G S / (systems G).card
def used (G : SimpleGraph V) (X : Row V) := Fintype.piFinset fun i => Port.keep (nbr G i) (X i)

variable {m : Sys V} {X : Row V} {i j : V}

@[simp] theorem mem_near : j ∈ near G S i ↔ i ∈ S ∧ j ∈ S ∧ G.Adj i j := by
  by_cases hi : i ∈ S <;> simp [near,hi,and_comm]

@[simp] theorem near_univ (G : SimpleGraph V) (i : V) : near G univ i = nbr G i := by
  ext; simp

theorem near_sub (G : SimpleGraph V) (S : Finset V) (i : V) : near G S i ⊆ nbr G i :=
  fun _ h => mem_nbr.mpr (mem_near.mp h).2.2

theorem near_sym : j ∈ near G S i ↔ i ∈ near G S j := by
  rw [mem_near,mem_near]
  exact ⟨fun ⟨a,b,c⟩ => ⟨b,a,c.symm⟩,fun ⟨a,b,c⟩ => ⟨b,a,c.symm⟩⟩

theorem self_not_near (G : SimpleGraph V) (S : Finset V) (i : V) : i ∉ near G S i :=
  fun h => (mem_near.mp h).2.2.ne rfl

theorem size_le (G : SimpleGraph V) (S : Finset V) (i : V) : size G S i ≤ deg G i :=
  card_le_card (near_sub G S i)

@[simp] theorem mem_systems : m ∈ systems G ↔ ∀ i, Pairs (nbr G i) (m i) := by
  simp [systems,Fintype.mem_piFinset]

@[simp] theorem mem_codes : X ∈ codes G S ↔ Allowed G S X := by simp [codes]

@[simp] theorem mem_works : X ∈ works G S m ↔ Allowed G S X ∧ accepts X m := by
  simp [works]

@[simp] theorem mem_used : m ∈ used G X ↔ m ∈ systems G ∧ accepts X m := by
  simp [used,Fintype.mem_piFinset,accepts,forall_and]

theorem Allowed.sub_nbr (h : Allowed G S X) (i : V) : X i ⊆ nbr G i :=
  (h.sub i).trans (near_sub G S i)

theorem ways_ge (G : SimpleGraph V) (S : Finset V) (m : Sys V) : 1 ≤ ways G S m := by
  have h : (fun _ : V => (∅ : Finset V)) ∈ works G S m := by
    rw [mem_works]
    exact ⟨⟨fun _ => empty_subset _,fun _ _ => by simp⟩,fun _ _ => by simp⟩
  unfold ways
  exact_mod_cast (show 1 ≤ (works G S m).card from card_pos.mpr ⟨_,h⟩)

theorem systems_pos (h : EvenDegrees G) : 0 < (systems G).card := by
  rw [systems,Fintype.card_piFinset]
  exact prod_pos (fun i _ => by rw [all_card]; exact count_pos.mpr (h i))

theorem total_pos (h : EvenDegrees G) (S : Finset V) : 0 < total G S :=
  sum_pos (fun _ _ => zero_lt_one.trans_le (ways_ge _ _ _)) (card_pos.mp (systems_pos h))

theorem F_pos (h : EvenDegrees G) (S : Finset V) : 0 < F G S :=
  div_pos (total_pos h _) (by exact_mod_cast systems_pos h)

end Schrijver.Loop
