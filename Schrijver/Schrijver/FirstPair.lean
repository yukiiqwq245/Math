import Schrijver.MarkedEnds

/-! # Two exact identities with the source at a specified vertex -/
noncomputable section
namespace Schrijver.Network
open Real Finset Port
open scoped Classical

variable {V A : Type} [Fintype V] {g : A → V} {E T R J : Finset A}
  {c : V → ℕ} {i j u : V} {p : A → A} {b : A} {l z : ℕ}


namespace Paired
variable (h : Paired p E)
include h

theorem blue_sum (hd : 2 ≤ c i) (hl : occ g E i < c i) :
    ((c i:ℝ)-1)*mass g c p E =
      ((c i:ℝ)-1-occ g E i)*mass g (reduce c i) p E +
      ∑ b ∈ atRow g E i, mass g (reduce c i) p (rest p E b) := by
  let f := fun T => wt (reduce c i) (occ g T)
  have h1 : (∑ b ∈ atRow g E i, mass g (reduce c i) p (rest p E b)) =
      ∑ T ∈ classes E p, ((occ g E i:ℝ)-occ g T i)*f T := by
    rw [mark_other]
    exact sum_congr rfl fun _ hb => by rw [h.omit_class (mem_row.mp hb).1]; rfl
  rw [h1,mass,mass,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun T ht => ?_
  have h2 := (occ_mono g (mem_classes.mp ht).1 i).trans_lt hl
  dsimp [f]
  rw [blue_weight hd h2]
  ring

theorem red_sum (hd : 2 ≤ c i) (hl : occ g E i + 1 + unitAt j i ≤ c i) :
    ((c i:ℝ)-1)*source g c p E i j =
      (unitAt j i:ℝ)*mass g (reduce c i) p E +
      ∑ b ∈ atRow g E i, source g (reduce c i) p (rest p E b) (g (p b)) j := by
  let f := fun T => wt (reduce c i) (shift (occ g T) i j)
  have h1 : (∑ b ∈ atRow g E i, source g (reduce c i) p (rest p E b) (g (p b)) j) =
      ∑ T ∈ classes E p, (occ g T i:ℝ)*f T := by
    rw [mark_selected]
    refine sum_congr rfl fun b hb => ?_
    obtain ⟨hb,hg⟩ := mem_row.mp hb
    rw [h.with_class hb,source]
    refine sum_congr rfl fun T ht => ?_
    dsimp [f]
    rw [h.remove_occ hb ht,hg,shift_occ]
  rw [h1,source,mass,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun T ht => ?_
  have hs := occ_mono g (mem_classes.mp ht).1 i
  dsimp [f]
  rw [red_shift (j:=j) hd (by omega)]
  by_cases hij : j = i
  · simp only [hij,shift_id]
    ring
  · simp only [unit_ne hij,Nat.cast_zero,zero_mul,add_zero,zero_add]

end Paired

end Schrijver.Network
