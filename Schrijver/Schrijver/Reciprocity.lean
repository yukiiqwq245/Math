import Schrijver.Character

/-! # Orthogonality for one pairing and reciprocity for two -/
noncomputable section
namespace Schrijver.Port
open Real Finset
open scoped Classical

variable {V : Type} {S T A B Y : Finset V} {p q : V → V}

theorem pair_witness (hp : Pairs S p) (hy : ¬ Stable p Y) :
    ∃ B ∈ classes S p, character B Y = -1 := by
  unfold Stable at hy
  obtain ⟨x,hx⟩ := not_forall.mp hy
  have hs : x ∈ S := by
    by_contra h
    exact hx (by rw [hp.fixes h])
  have hb : {x,p x} ∈ classes S p := by
    refine mem_classes.mpr ⟨insert_subset hs (singleton_subset_iff.mpr (hp.member hs)),?_⟩
    intro y
    have h1 : p y = x ↔ y = p x := ⟨fun h => by rw [← h,hp.inv],fun h => by rw [h,hp.inv]⟩
    simp only [mem_insert,mem_singleton,hp.inv.injective.eq_iff,h1,or_comm]
  refine ⟨_,hb,?_⟩
  by_cases h : x ∈ Y
  · have h1 : p x ∉ Y := fun h' => hx (iff_of_true h' h)
    have h2 : {x,p x} ∩ Y = {x} := by
      ext y; simp only [mem_singleton,mem_insert,mem_inter]; grind
    simp [character,h2]
  · have h1 : p x ∈ Y := by by_contra he; exact hx (iff_of_false he h)
    have h2 : {x,p x} ∩ Y = {p x} := by
      ext y; simp only [mem_singleton,mem_insert,mem_inter]; grind
    simp [character,h2]

theorem orthogonality [Fintype V] (hp : Pairs S p) (Y : Finset V) :
    (∑ A ∈ classes S p, character A Y) =
      if Stable p Y then ((classes S p).card:ℝ) else 0 := by
  split
  next hy =>
    have he (A) (ha : A ∈ classes S p) : character A Y = 1 := by
      obtain ⟨hs,hp'⟩ := mem_classes.mp ha
      exact (stable_even hp (inter_subset_left.trans hs) (hp'.inter hy)).neg_one_pow
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul,mul_one]
  next hy =>
    obtain ⟨B,hb,hh⟩ := pair_witness hp hy
    have he : (∑ A ∈ classes S p, character A Y) =
        ∑ A ∈ classes S p, - character A Y := by
      refine sum_nbij' (fun A => symmDiff A B) (fun A => symmDiff A B)
        (fun _ h => classes_toggle h hb) (fun _ h => classes_toggle h hb)
        (fun _ _ => symmDiff_symmDiff_cancel_right _ _)
        (fun _ _ => symmDiff_symmDiff_cancel_right _ _) (fun A _ => ?_)
      simp [char_flip,hh]
    rw [sum_neg_distrib] at he
    linarith

theorem reciprocity [Fintype V] (hp : Pairs S p) (hq : Pairs T q) :
    (classes S p).card * (((classes T q).filter (Stable p)).card:ℝ) =
    (classes T q).card * (((classes S p).filter (Stable q)).card:ℝ) := by
  have he : (∑ Y ∈ classes T q, ∑ A ∈ classes S p, character A Y) =
      ∑ A ∈ classes S p, ∑ Y ∈ classes T q, character Y A := by
    rw [sum_comm]
    exact sum_congr rfl fun A _ => sum_congr rfl fun Y _ => char_comm _ _
  simp only [orthogonality hp,orthogonality hq,← sum_filter,sum_const,nsmul_eq_mul] at he
  linarith only [he]

end Schrijver.Port
