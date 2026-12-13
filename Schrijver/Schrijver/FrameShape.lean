import Schrijver.ProjectCode

/-! # Capacities and weights under subdivision -/
noncomputable section
namespace Schrijver.Subdivision
open Real Finset Port Loop Network Sum
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
  {X Y : Row V} {i j v : V} {d l z : ℕ} {J R : Finset (V × V)} {b : V × V}
  {p : V × V → V × V}


variable {Y' : Row (Node V)}

structure Frame (G : SimpleGraph V) (U : Finset V) (J : Finset (V × V)) : Prop where
  live : ∀ b ∈ J, b.1 ∈ U
  out : ∀ b ∈ J, b.2 ∉ U
  filled : ∀ i ∈ U, size G U i + occ Prod.fst J i = deg G i

namespace Frame
variable (h : Frame G U J)
include h

theorem left (hp : Pairs J p) (hi : i ∈ U) :
    deg (graph G U hp) (inl i) = deg G i := by rw [deg_l,h.filled _ hi]

theorem empty_row (hi : i ∉ U) : atRow Prod.fst J i = ∅ := by
  apply eq_empty_of_forall_notMem
  intro b hb
  have he := mem_row.mp hb
  exact hi (he.2 ▸ h.live _ he.1)

theorem isolated (hp : Pairs J p) (hi : i ∉ U) :
    deg (graph G U hp) (inl i) = 0 := by
  simp [deg_l,occ,h.empty_row hi,size,near,hi]

theorem even (hp : Pairs J p) (he : EvenDegrees G) : EvenDegrees (graph G U hp) := by
  rintro (i|b)
  · by_cases hi : i ∈ U
    · rw [h.left hp hi]
      exact he i
    · rw [h.isolated hp hi]
      decide
  · by_cases hb : b ∈ J
    · rw [deg_r hp G U hb]
      decide
    · rw [deg_zero hp G U hb]
      decide

theorem lower_sub (hu : S ⊆ U) : Disjoint (inside G S) J := by
  apply disjoint_left.mpr
  rintro ⟨i,j⟩ hi hj
  exact h.out _ hj (hu (mem_near.mp (mem_inside.mp hi)).2.1)

theorem split_row (hu : S ⊆ U) (hx : Allowed G S X) (hr : R ⊆ J) (i : V) :
    Disjoint (X i) (rows R i) := by
  apply disjoint_left.mpr
  intro j hj hv
  exact h.out _ (hr (mem_rows.mp hv)) (hu (mem_near.mp (hx.sub _ hj)).2.1)

theorem term_l (hp : Pairs J p) (he : EvenDegrees G) (hu : S ⊆ U)
    (hx : Allowed G S X) (hr : R ⊆ J) (i : V) :
    mu (deg (graph G U hp) (inl i)) (insertPairs p X R (inl i)).card =
      mu (deg G i) (X i ∪ rows R i).card := by
  have hc : (atRow Prod.fst R i).card = (rows R i).card := row_count R i
  rw [insertPairs,ext_size,card_union_of_disjoint (h.split_row hu hx hr i),hc]
  by_cases hi : i ∈ U
  · rw [h.left hp hi]
  have h1 : X i = ∅ := eq_empty_of_forall_notMem fun _ hj =>
    hi (hu (mem_near.mp (hx.sub i hj)).1)
  have h2 : rows R i = ∅ := eq_empty_of_forall_notMem fun _ hj =>
    hi (h.live _ (hr (mem_rows.mp hj)))
  rw [h.isolated hp hi,h1,h2,card_empty,add_zero,mu_zero (he i),mu_zero (by decide)]

end Frame

theorem term_r (hp : Pairs J p) (hr : R ⊆ J) (X : Row V) (G : SimpleGraph V)
    (U : Finset V) (b : V × V) :
    mu (deg (graph G U hp) (inr b)) (insertPairs p X R (inr b)).card = 1 := by
  by_cases hb : b ∈ R
  · rw [deg_r hp G U (hr hb),insertPairs,if_pos hb,card_pair (by simp)]
    norm_num [mu,count]
  rw [insertPairs,if_neg hb,card_empty]
  by_cases ha : b ∈ J
  · rw [deg_r hp G U ha]
    exact mu_zero (by decide)
  rw [deg_zero hp G U ha]
  exact mu_zero (by decide)

end Schrijver.Subdivision
