import Schrijver.PairSplit
import Schrijver.LoopModel

/-! # A finite product identity for functions on paired half-edges -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

variable {A V : Type} {E D : Finset A} {p : A → A} {a : A}

def entry (f g : A → ℝ) (D : Finset A) (a : A) := if a ∈ D then f a else g a

theorem prod_pair (h : Paired p E) (ha : a ∈ E) (u : A → ℝ) :
    ∏ b ∈ E, u b = u a * u (p a) * ∏ b ∈ rest p E a, u b := by
  have hm := prod_sdiff (f:=u) (h.part ha)
  rw [pair,prod_insert (by simp [(h.ne a ha).symm]),prod_singleton,mul_comm] at hm
  exact hm.symm

theorem selected_row (h : Paired p E) (ha : a ∈ E) (f g : A → ℝ)
    (_hd : D ∈ classes (rest p E a) p) :
    ∏ b ∈ E, entry f g (D ∪ pair p a) b =
      f a * f (p a) * ∏ b ∈ rest p E a, entry f g D b := by
  rw [prod_pair h ha,show entry f g (D ∪ pair p a) a = f a from if_pos (by simp [pair]),
    show entry f g (D ∪ pair p a) (p a) = f (p a) from if_pos (by simp [pair])]
  refine congrArg _ (prod_congr rfl fun b hb => ?_)
  simp only [entry,mem_union,(mem_sdiff.mp hb).2,or_false]

theorem unselected_row (h : Paired p E) (ha : a ∈ E) (f g : A → ℝ)
    (hd : D ∈ classes (rest p E a) p) :
    ∏ b ∈ E, entry f g D b =
      g a * g (p a) * ∏ b ∈ rest p E a, entry f g D b := by
  have hs : ∀ x ∈ pair p a, x ∉ D :=
    fun _ hx hh => (mem_sdiff.mp ((mem_classes.mp hd).1 hh)).2 hx
  rw [prod_pair h ha,show entry f g D a = g a from if_neg (hs _ (by simp [pair])),
    show entry f g D (p a) = g (p a) from if_neg (hs _ (by simp [pair]))]

theorem edge_polynomial (h : Paired p E) (u f g : A → ℝ)
    (he : ∀ a ∈ E, u a * u (p a) = f a * f (p a) + g a * g (p a)) :
    ∏ a ∈ E, u a = ∑ D ∈ classes E p, ∏ b ∈ E, entry f g D b := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · have hh : Stable p ∅ := fun _ => by simp
      have hz : classes (∅ : Finset A) p = {∅} := by simp [classes,hh]
      simp [hz]
    have hs : rest p E a ⊂ E :=
      ⟨sdiff_subset,fun ht => (mem_sdiff.mp (ht ha)).2 (by simp [pair])⟩
    have ht := ih _ hs (h.smaller a) (fun b hb => he b (hs.1 hb))
    rw [prod_pair h ha,he a ha,ht,add_mul,mul_sum,mul_sum,
      ← sum_filter_add_sum_filter_not (classes E p) (fun D => a ∈ D),
      h.omit_class ha,h.with_class ha]
    exact congrArg₂ (·+·) (sum_congr rfl fun D hd => (selected_row h ha f g hd).symm)
      (sum_congr rfl fun D hd => (unselected_row h ha f g hd).symm)

end Schrijver.Circular
