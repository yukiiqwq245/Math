import Schrijver.LoopModel
import Schrijver.CrossCount
import Schrijver.TwoColour

/-! # An orientation alternating along every prescribed pair -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {m : Sys V} {X : Row V}

def flags (G : SimpleGraph V) : Finset (V × V) := univ.filter fun x => G.Adj x.1 x.2

def reverse (G : SimpleGraph V) (x : V × V) := if G.Adj x.1 x.2 then x.swap else x
def localPair (m : Sys V) (x : V × V) := (x.1, m x.1 x.2)

def fits (G : SimpleGraph V) (X : Row V) (m : Sys V) := ∀ i, Across (nbr G i) (X i) (m i)
def directed (G : SimpleGraph V) := univ.filter (Directs G)
def compatible (G : SimpleGraph V) (m : Sys V) := (directed G).filter fun X => fits G X m

@[simp] theorem mem_directed : X ∈ directed G ↔ Directs G X := by simp [directed]

@[simp] theorem mem_compatible : X ∈ compatible G m ↔ Directs G X ∧ fits G X m := by
  simp [compatible]

@[simp] theorem mem_flags {i j : V} : (i,j) ∈ flags G ↔ G.Adj i j := by simp [flags]

theorem by_reverse (G : SimpleGraph V) : Pairs (flags G) (reverse G) := by
  constructor
  · rintro ⟨i,j⟩
    by_cases h : G.Adj i j
    · simp [reverse,h,h.symm]
    · simp [reverse,h]
  · rintro ⟨i,j⟩
    by_cases h : G.Adj i j
    · simp [reverse,h,h.ne']
    · simp [reverse,h]

theorem by_local (hm : m ∈ systems G) : Pairs (flags G) (localPair m) := by
  have h := mem_systems.mp hm
  constructor
  · rintro ⟨i,j⟩
    exact Prod.ext rfl ((h i).inv j)
  · rintro ⟨i,j⟩
    simp [localPair,(h i).move]

theorem exists_direction (hm : m ∈ systems G) : (compatible G m).Nonempty := by
  obtain ⟨c,hc⟩ := two_colour (by_local hm) (by_reverse G)
  let X := fun i => (nbr G i).filter (fun j => c (i,j))
  have hx (i j : V) : j ∈ X i ↔ G.Adj i j ∧ c (i,j) := by simp [X]
  have hr (i j : V) (e : G.Adj i j) : c (j,i) ↔ ¬c (i,j) := by
    simpa only [reverse,if_pos e,Prod.swap_prod_mk] using (hc _ (mem_flags.mpr e)).2
  refine ⟨X,mem_compatible.mpr ⟨⟨?_,?_⟩,?_⟩⟩
  · intro i j
    rw [hx,hx]
    refine ⟨fun e => ?_,fun h => h.elim And.left (fun he => he.1.symm)⟩
    by_cases h : c (i,j)
    · exact Or.inl ⟨e,h⟩
    · exact Or.inr ⟨e.symm,(hr i j e).mpr h⟩
  · intro i j h1 h2
    rw [hx] at h1 h2
    exact (hr i j h1.1).mp h2.2 h1.2
  · intro i
    have h := mem_systems.mp hm i
    refine ⟨h,fun j hj => ?_⟩
    have h1 := (hc (i,j) (mem_flags.mpr (mem_nbr.mp hj))).1
    rw [hx,hx,and_iff_right (mem_nbr.mp (h.member hj)),and_iff_right (mem_nbr.mp hj)]
    exact h1

theorem fits.balanced (h : fits G X m) (hp : Directs G X) : Balanced G X :=
  fun i => (h i).balance (hp.sub i)

end Schrijver.Loop
