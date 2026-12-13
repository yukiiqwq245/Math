import Schrijver.MatchingCount

/-! # Parity characters on unions of pairs -/
noncomputable section
namespace Schrijver.Port
open Real Finset
open scoped Classical

variable {V : Type} {S T A B Y : Finset V} {p q : V → V}

def classes (S : Finset V) (p : V → V) :=
  S.powerset.filter (Stable p)

@[simp] theorem mem_classes : T ∈ classes S p ↔ T ⊆ S ∧ Stable p T := by
  simp [classes]

theorem Stable.inter (ha : Stable p A) (hb : Stable p B) :
    Stable p (A ∩ B) := by
  intro x
  simp only [mem_inter,ha x,hb x]

theorem Stable.toggle (ha : Stable p A) (hb : Stable p B) :
    Stable p (symmDiff A B) := by
  intro x
  simp only [mem_symmDiff,ha x,hb x]

theorem classes_toggle (ha : A ∈ classes S p) (hb : B ∈ classes S p) :
    symmDiff A B ∈ classes S p := by
  obtain ⟨ha,ha'⟩ := mem_classes.mp ha
  obtain ⟨hb,hb'⟩ := mem_classes.mp hb
  refine mem_classes.mpr ⟨?_,ha'.toggle hb'⟩
  intro x h
  rw [mem_symmDiff] at h
  exact h.elim (fun h => ha h.1) (fun h => hb h.1)

def character (A B : Finset V) : ℝ := (-1:ℝ)^(A ∩ B).card

theorem char_comm (A B : Finset V) : character A B = character B A := by
  rw [character,character,inter_comm]

theorem minus_one_diff (A B : Finset V) :
    (-1:ℝ)^(symmDiff A B).card = (-1:ℝ)^A.card * (-1:ℝ)^B.card := by
  have he : symmDiff A B = (A \ B) ∪ (B \ A) := by
    ext i; simp [mem_symmDiff]
  have hd : Disjoint (A \ B) (B \ A) :=
    disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1
  have hc : A.card+B.card = (symmDiff A B).card+(A ∩ B).card*2 := by
    rw [he,card_union_of_disjoint hd]
    have h := card_sdiff_add_card_inter B A
    rw [inter_comm B A] at h
    have h' := card_sdiff_add_card_inter A B
    omega
  rw [← pow_add,hc,pow_add,Nat.mul_comm _ 2,pow_mul]
  norm_num

theorem char_flip (A B Y : Finset V) :
    character (symmDiff A B) Y = character A Y * character B Y := by
  have hs : symmDiff A B ∩ Y = symmDiff (A ∩ Y) (B ∩ Y) := by
    ext i
    simp only [mem_inter,mem_symmDiff]
    tauto
  rw [character,character,character,hs,minus_one_diff]

end Schrijver.Port
