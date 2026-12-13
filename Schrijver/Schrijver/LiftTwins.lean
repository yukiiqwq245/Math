import Schrijver.Boundary

/-! # The clique of twins survives every subdivision -/
noncomputable section
namespace Schrijver.Subdivision
open Real Finset Port Loop Network Sum
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
  {X Y : Row V} {i j v : V} {d l z : ℕ} {J R : Finset (V × V)} {b : V × V}
  {p : V × V → V × V}


variable {Y' : Row (Node V)}

theorem full_image (hp : Pairs J p) (hi : i ∈ U) :
    Full (graph G U hp) (extSet U J) (inl i) := by
  rw [Full,size,deg]
  congr 1
  ext (j|a) <;> simp [hi]

theorem full_other (hp : Pairs J p) (hb : b ∈ J) (hi : b.1 ∈ T) :
    Full (graph G U hp) (extSet T J) (inr b) := by
  rw [Full,size,deg]
  congr 1
  ext (j|a) <;> simp [hb] <;> rintro rfl
  · exact hi
  · exact hp.member hb

namespace BlockEnd
variable (h : TwinSet G S B W d)
include h

theorem fresh_row (hp : Pairs (boundary G (B ∪ W)) p) (hi : i ∈ B) :
    row (graph G (B ∪ W) hp) (extSet (B ∪ W) (boundary G (B ∪ W)))
      (B.image inl) (inl i) = W.image inl := by
  ext (j|a)
  · have hi' := h.rows _ hi
    have hr : j ∈ W ↔ G.Adj i j ∧ j ∉ B := by
      rw [← hi',Loop.mem_row,near_eq (h.full _ hi),mem_nbr]
    simp only [Loop.mem_row,mem_near,ll,mem_union,hi,mem_image,inl.injEq,exists_eq_right]
    tauto
  · have hv : a ∈ boundary G (B ∪ W) → a.1 ≠ i :=
      fun ha he => h.not_mem (meets h ha) (he ▸ hi)
    simp only [Loop.mem_row,mem_near,lr,mem_image,reduceCtorEq, and_false,exists_false]
    tauto

theorem lift_twins (hp : Pairs (boundary G (B ∪ W)) p) :
    TwinSet (graph G (B ∪ W) hp) (extSet (B ∪ W) (boundary G (B ∪ W)))
      (B.image inl) (W.image inl) d := by
  have hf := boundary_frame G (B ∪ W)
  refine ⟨⟨h.members.image _,?_,?_,?_,?_⟩,?_,?_⟩
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    have hv' := mem_union_left W hv
    exact ⟨ext_l.mpr hv',(full_image hp hv').trans ((hf.left hp hv').trans (h.toBlock.deg_eq hv))⟩
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact full_image hp (mem_union_left _ hv)
  · intro x hx y hy hn
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact (ll hp).mpr ⟨mem_union_left _ hu,mem_union_left _ hv,
      h.clique _ hu _ hv (fun he => hn (congrArg _ he))⟩
  · intro x hx y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    rw [fresh_row h hp hv] at hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have hi' := mem_union_right B hi
    refine ⟨full_image hp hi',?_⟩
    rw [hf.left hp hi']
    exact (h.outside _ hv _ (by rwa [h.rows _ hv])).2
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact fresh_row h hp hv
  · rw [card_image_of_injective _ Sum.inl_injective]
    exact h.size_bound

end BlockEnd

end Schrijver.Subdivision
