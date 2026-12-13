import Schrijver.Model
import Mathlib.Algebra.Group.Fin.Basic

/-! Odd cliques admit a balanced cyclic orientation, hence their Eulerian
orientation counts and all even-degree target factors are positive. -/
noncomputable section
open Finset
open scoped Classical
namespace Schrijver

section
variable (m : ℕ)
abbrev RingV (m : ℕ) := Fin (m+m+1)
def half : Finset (RingV m) := Ioc 0 ⟨m, by omega⟩

@[simp] theorem half_card : (half m).card = m := by simp [half, Fin.card_Ioc]

theorem half_mem (x : RingV m) : x ∈ half m ↔ 0 < x.val ∧ x.val ≤ m := by
  rw [half, mem_Ioc]
  rfl

theorem half_disjoint (x : RingV m) (h : x ∈ half m) : -x ∉ half m := by
  have hx : x ≠ 0 := (mem_Ioc.mp h).1.ne'
  rw [half_mem] at h
  rw [half_mem, Fin.val_neg, if_neg hx]
  omega

theorem half_cover (x : RingV m) (hx : x ≠ 0) : x ∈ half m ∨ -x ∈ half m := by
  have ht : x.val ≠ 0 := fun h => hx (Fin.ext h)
  rw [half_mem, half_mem, Fin.val_neg, if_neg hx]
  omega

def cyclicRow (i : RingV m) : Finset (RingV m) := (half m).image (fun x => x+i)

@[simp] theorem cyclicRow_mem (i j : RingV m) : j ∈ cyclicRow m i ↔ j-i ∈ half m := by
  simp only [cyclicRow,mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa
  · intro h
    exact ⟨_,h,sub_add_cancel _ _⟩

theorem directs_cyclic : Directs (K (m+m+1)) (cyclicRow m) := by
  refine ⟨?_,?_⟩
  · intro i j
    rw [K, SimpleGraph.top_adj, cyclicRow_mem, cyclicRow_mem, ← neg_sub j i]
    constructor
    · exact fun h => half_cover m _ (sub_ne_zero.mpr h.symm)
    · rintro h rfl
      simp [half] at h
  · intro i j
    rw [cyclicRow_mem,cyclicRow_mem,← neg_sub j i]
    exact half_disjoint m _

theorem cyclic_card (i : RingV m) : (cyclicRow m i).card = m := by
  exact (card_image_of_injective _ (add_left_injective i)).trans (half_card m)

def cyclicEO : EO (K (m+m+1)) :=
  ⟨cyclicRow m, directs_cyclic m, fun i => by rw [cyclic_card, deg_K]; omega⟩

theorem cyclic_lower : 1 ≤ tournament (m+m+1) := by
  rw [tournament, epsilon_card]
  exact Fintype.card_pos_iff.mpr ⟨cyclicEO m⟩

end

theorem factor_pos {d : ℕ} (h : Even d) : 0 < factor d := by
  obtain ⟨m,rfl⟩ := h
  apply Real.rpow_pos_of_pos
  exact_mod_cast (show 0 < tournament (m+m+1) from cyclic_lower m)

theorem target_pos {V : Type} [Fintype V] {G : SimpleGraph V} (h : EvenDegrees G) :
    0 < target G :=
  prod_pos fun i _ => factor_pos (h i)

end Schrijver
