import Schrijver.PinPairs

/-! # Complementary selections give a factor one half -/
noncomputable section
namespace Schrijver.Cutset
open Real Finset Port Loop Exterior Subdivision
open scoped Classical

variable {A I : Type} {H T U R D : Finset A} {a b : A} {q p : A → A}


def factor (P : Prop) : ℝ := if P then 1 else 1/2

theorem factor_nonneg (P : Prop) : 0 ≤ factor P := by unfold factor; split <;> norm_num

theorem pair_compl (hp : Pairs T p) {P : Finset A → Prop} {w : Finset A → ℝ}
    (hw : ∀ D ⊆ T, 0 ≤ w D)
    (ho : ∀ D ⊆ T, w D = w (T \ D))
    (hs : ∀ D ⊆ T, P D → Stable p D)
    (hj : ∀ D ⊆ T, P D → P (T \ D) → P T) :
    ∑ D ∈ T.powerset, (if P D then w D else 0) ≤
      factor (P T) * ∑ D ∈ classes T p, w D := by
  let f (D : Finset A) := if P D then w D else 0
  have he : ∑ D ∈ T.powerset, f D = ∑ D ∈ classes T p, f D := by
    symm
    apply sum_subset (filter_subset _ _)
    intro D hd hh
    exact if_neg (fun ht => hh (mem_classes.mpr ⟨mem_powerset.mp hd,hs _ (mem_powerset.mp hd) ht⟩))
  change ∑ D ∈ T.powerset, f D ≤ _
  rw [he]
  have hc (D) (h : D ∈ classes T p) : T \ D ∈ classes T p :=
    mem_classes.mpr ⟨sdiff_subset,hp.stable.diff (mem_classes.mp h).2⟩
  have hi (D) (h : D ∈ classes T p) : T \ (T \ D) = D := by
    ext x
    have ha : x ∈ D → x ∈ T := fun h' => (mem_classes.mp h).1 h'
    simp only [mem_sdiff]
    tauto
  have ht : ∑ D ∈ classes T p, f D = ∑ D ∈ classes T p, f (T \ D) :=
    (sum_bij' (fun D _ => T \ D) (fun D _ => T \ D) hc hc hi hi
      (fun _ _ => rfl) : ∑ D ∈ classes T p, f (T \ D) = ∑ D ∈ classes T p, f D).symm
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  rw [two_mul,ht]
  conv_lhs => rhs; rw [← ht]
  rw [← sum_add_distrib,← mul_assoc,mul_sum]
  refine sum_le_sum fun D hd => ?_
  have hd' := (mem_classes.mp hd).1
  have h0 := hw D hd'
  have hc' := hj D hd'
  simp only [f,← ho D hd',factor]
  split_ifs <;> first | linarith | tauto

end Schrijver.Cutset
