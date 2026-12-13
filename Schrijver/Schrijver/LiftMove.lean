import Schrijver.FrameBudget
import Schrijver.OnlyOpen

/-! # Deletion in the graph with the completed pairs -/
noncomputable section
namespace Schrijver.Subdivision
open Real Finset Port Loop Network Sum
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
  {X Y : Row V} {i j v : V} {d l z : ℕ} {J R : Finset (V × V)} {b : V × V}
  {p : V × V → V × V}


variable {Y' : Row (Node V)}

open Scalar

theorem erase_core (he : EvenDegrees G) (hh : TwinSet G S B W d)
    (ht : ∀ i, i ∈ T ↔ i ∈ S ∧ i ∉ B) :
    -alpha d + (∑ i ∈ W, Q d B.card (deg G i)) ≤
      slack G potential S - slack G potential T := by
  have h0 : S \ B = T := by ext i; rw [ht,mem_sdiff]
  have h1 := hh.partial_gain he (proxy_above G) le_rfl hh.members
  rwa [h0] at h1

omit [Fintype V] in
theorem remove_old (hd : Disjoint B W) (J : Finset (V × V)) :
    extSet (B ∪ W) J \ (B.image inl) = extSet W J := by
  ext (i|a)
  · rw [mem_sdiff,ext_l,ext_l,mem_union]
    have hh : inl i ∈ B.image (@inl V (V × V)) ↔ i ∈ B := by simp
    rw [hh]
    exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨.inr h,disjoint_right.mp hd h⟩⟩
  · rw [mem_sdiff,ext_r,ext_r]
    simp

namespace BlockEnd
variable (h : TwinSet G S B W d)
include h

theorem drop_old (hp : Pairs (boundary G (B ∪ W)) p) (he : EvenDegrees G) :
    -alpha d + (∑ i ∈ W, Q d B.card (deg G i)) ≤
    slack (graph G (B ∪ W) hp) potential (extSet (B ∪ W) (boundary G (B ∪ W))) -
    slack (graph G (B ∪ W) hp) potential (extSet W (boundary G (B ∪ W))) := by
  have hf := boundary_frame G (B ∪ W)
  have hu (v : Node V) :
      v ∈ extSet W (boundary G (B ∪ W)) ↔
      v ∈ extSet (B ∪ W) (boundary G (B ∪ W)) ∧ v ∉ B.image inl := by
    rw [← mem_sdiff,remove_old h.sep]
  have ht := erase_core (hf.even hp he) (lift_twins h hp) hu
  rw [card_image_of_injective _ Sum.inl_injective,
    sum_image Sum.inl_injective.injOn] at ht
  have hq (i) (hi : i ∈ W) : Q d B.card (deg (graph G (B ∪ W) hp) (inl i)) =
      Q d B.card (deg G i) := by rw [hf.left hp (mem_union_right _ hi)]
  rwa [sum_congr rfl hq] at ht

theorem comparison (he : EvenDegrees G) :
    log (F G W) ≤ ∑ i ∈ W, term potential (deg G i)
      (size G W i+occ Prod.fst (boundary G (B ∪ W)) i) := by
  have hx := card_pos.mpr h.members
  have hh : ∀ i ∈ W, size G W i < deg G i := by
    intro i hi
    have := capacity h hi
    omega
  refine (open_only he (proxy_above G) hh).trans (sum_le_sum fun i hi => ?_)
  exact term_mono (he i) le_rfl (Nat.le_add_right _ _) (by have := capacity h hi; omega)

end BlockEnd

end Schrijver.Subdivision
