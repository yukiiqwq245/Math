import Schrijver.LiftTwins

/-! # The unchanged contributions at subdivision vertices -/
noncomputable section
namespace Schrijver.Subdivision
open Real Finset Port Loop Network Sum
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
  {X Y : Row V} {i j v : V} {d l z : ℕ} {J R : Finset (V × V)} {b : V × V}
  {p : V × V → V × V}


variable {Y' : Row (Node V)}

open Scalar

omit [Fintype V] in
theorem split_ext (T : Finset V) (J : Finset (V × V)) (f : Node V → ℝ) :
    ∑ v ∈ extSet T J, f v =
      (∑ i ∈ T, f (inl i)) + ∑ b ∈ J, f (inr b) := by
  have hd : Disjoint (T.image (@inl V (V × V))) (J.image inr) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    simp at hy
  rw [extSet,sum_union hd,sum_image Sum.inl_injective.injOn,sum_image Sum.inr_injective.injOn]

theorem size_ext (hp : Pairs J p) (hu : T ⊆ U) (hi : i ∈ T) :
    size (graph G U hp) (extSet T J) (inl i) = size G T i + occ Prod.fst J i := by
  have hn : near (graph G U hp) (extSet T J) (inl i) =
      extSet (near G T i) (atRow Prod.fst J i) := by
    ext (j|a)
    · have hh : j ∈ T → j ∈ U := fun hj => hu hj
      simp only [mem_near,ext_l,ll,hi,hu hi]
      tauto
    · simp [hi]
  rw [size,hn,ext_size]; rfl

namespace Frame
variable (h : Frame G U J)
include h

theorem active_budget (hp : Pairs J p) (hu : T ⊆ U)
    (hl : ∀ b ∈ J, b.1 ∈ T) :
    budget (graph G U hp) potential (extSet T J) =
    (∑ i ∈ T, term potential (deg G i) (size G T i+occ Prod.fst J i)) +
      J.card * potential 2 := by
  rw [budget,split_ext]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    rw [h.left hp (hu hi),size_ext hp hu hi]
  · rw [← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun b hb => ?_
    rw [show size (graph G U hp) (extSet T J) (inr b) = deg (graph G U hp) (inr b)
      from full_other hp hb (hl b hb),deg_r hp G U hb,term,if_pos rfl]

theorem full_budget (hp : Pairs J p) :
    budget (graph G U hp) potential (extSet U J) =
      (∑ i ∈ U, potential (deg G i)) + J.card * potential 2 := by
  rw [h.active_budget hp le_rfl h.live]
  congr 1
  exact sum_congr rfl fun i hi => by rw [h.filled i hi,term,if_pos rfl]

end Frame

end Schrijver.Subdivision
