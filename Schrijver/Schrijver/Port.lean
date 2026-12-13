import Schrijver.Model

/-! # Local pairings on arbitrary finite sets -/
noncomputable section
namespace Schrijver.Port
open Real Finset
open scoped Classical

variable {V : Type} {S T : Finset V} {p : V → V} {i j : V}

structure Pairs (S : Finset V) (p : V → V) : Prop where
  inv : Function.Involutive p
  move : ∀ x, p x ≠ x ↔ x ∈ S

def Stable (p : V → V) (T : Finset V) : Prop := ∀ x, p x ∈ T ↔ x ∈ T

theorem Pairs.fixes (h : Pairs S p) (hi : i ∉ S) : p i = i := by
  by_contra e
  exact hi ((h.move i).mp e)

theorem Pairs.stable (h : Pairs S p) : Stable p S := by
  intro i
  rw [← h.move,← h.move,h.inv,ne_comm]

theorem Pairs.member (h : Pairs S p) (hi : i ∈ S) : p i ∈ S := (h.stable _).2 hi

theorem Pairs.other (h : Pairs S p) (hi : i ∈ S) : p i ∈ S.erase i :=
  mem_erase.mpr ⟨(h.move _).mpr hi,h.member hi⟩

theorem Stable.diff {A B : Finset V} (ha : Stable p A) (hb : Stable p B) :
    Stable p (A \ B) := by
  intro i
  simp only [mem_sdiff,ha i,hb i]

theorem Stable.union {A B : Finset V} (ha : Stable p A) (hb : Stable p B) :
    Stable p (A ∪ B) := by
  intro i
  simp only [mem_union,ha i,hb i]

def cut (A : Finset V) (p : V → V) (i : V) := if i ∈ A then p i else i
def join (A : Finset V) (p q : V → V) (i : V) := if i ∈ A then p i else q i

theorem Pairs.restrict (h : Pairs S p) (ht : T ⊆ S) (hs : Stable p T) :
    Pairs T (cut T p) := by
  constructor
  · intro i
    by_cases hi : i ∈ T
    · simp only [cut,if_pos hi,if_pos ((hs _).mpr hi),h.inv i]
    · simp [cut,hi]
  · intro i
    by_cases hi : i ∈ T
    · simp [cut,hi,(h.move i).mpr (ht hi)]
    · simp [cut,hi]

theorem pair_join {q : V → V} (ht : T ⊆ S) (hp : Pairs T p) (hq : Pairs (S \ T) q) :
    Pairs S (join T p q) ∧ Stable (join T p q) T := by
  have hn {i : V} (hi : i ∉ T) : q i ∉ T := by
    by_cases hs : i ∈ S
    · exact (mem_sdiff.mp (hq.member (mem_sdiff.mpr ⟨hs,hi⟩))).2
    · rwa [hq.fixes (fun h => hs (mem_sdiff.mp h).1)]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    by_cases hi : i ∈ T
    · simp only [join,if_pos hi,if_pos (hp.member hi),hp.inv i]
    · simp only [join,if_neg hi,if_neg (hn hi),hq.inv i]
  · intro i
    by_cases hi : i ∈ T
    · simp [join,hi,ht hi,(hp.move i).mpr hi]
    · simp [join,hi,hq.move]
  · intro i
    by_cases hi : i ∈ T
    · simp [join,hi,hp.member hi]
    · simp [join,hi,hn hi]

variable [Fintype V]

def all (S : Finset V) := univ.filter (Pairs S)
def keep (S A : Finset V) := (all S).filter fun p => Stable p A

@[simp] theorem mem_all : p ∈ all S ↔ Pairs S p := by simp [all]

@[simp] theorem mem_keep : p ∈ keep S T ↔ Pairs S p ∧ Stable p T := by simp [keep]

theorem keep_sum (ht : T ⊆ S) (f : (V → V) → ℝ) :
    ∑ p ∈ keep S T, f p =
      ∑ x ∈ all T ×ˢ all (S \ T), f (join T x.1 x.2) := by
  symm
  apply sum_bij' (fun x _ => join T x.1 x.2) (fun p _ => (cut T p,cut (S \ T) p))
  · intro x h
    obtain ⟨hp,hq⟩ := mem_product.mp h
    exact mem_keep.mpr (pair_join ht (mem_all.mp hp) (mem_all.mp hq))
  · intro p h
    obtain ⟨hp,hk⟩ := mem_keep.mp h
    exact mem_product.mpr ⟨mem_all.mpr (hp.restrict ht hk),
      mem_all.mpr (hp.restrict sdiff_subset (hp.stable.diff hk))⟩
  · rintro ⟨p,q⟩ h
    obtain ⟨hp,hq⟩ := mem_product.mp h
    have h1 : Pairs T p := mem_all.mp hp
    have h2 : Pairs (S \ T) q := mem_all.mp hq
    apply Prod.ext
    · ext i
      by_cases hi : i ∈ T
      · simp [cut,join,hi]
      · simp [cut,hi,h1.fixes hi]
    · ext i
      by_cases hi : i ∈ S \ T
      · simp only [cut,join,if_pos hi,if_neg (mem_sdiff.mp hi).2]
      · simp [cut,hi,h2.fixes hi]
  · intro p h
    have hp := (mem_keep.mp h).1
    ext i
    by_cases hi : i ∈ S
    · by_cases hk : i ∈ T <;> simp [cut,join,hi,hk]
    · simp [cut,join,hi,hp.fixes hi]
  · intro _ _; rfl

theorem keep_card (ht : T ⊆ S) :
    (keep S T).card = (all T).card * (all (S \ T)).card := by
  have h := keep_sum ht (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,card_product] at h
  exact_mod_cast h

end Schrijver.Port
