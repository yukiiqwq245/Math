import Schrijver.ProdTwo

/-! # Families of even terminal selections -/
noncomputable section
namespace Schrijver.Patterns
open Real Finset
open scoped Classical

variable {α ι : Type} {P : Finset (Finset α)} {U A : Finset α} {g : α → ι}

def Valid (P : Finset (Finset α)) (g : α → ι) : Prop :=
  (∀ D ∈ P, Even D.card ∧ Set.InjOn g (↑D : Set α)) ∧
  ∀ D ∈ P, ∀ B ∈ P, D \ B ∈ P

def fit (P : Finset (Finset α)) (U : Finset α) : Finset (Finset α) :=
  P.filter (fun D => D ⊆ U)

@[simp] theorem mem_fit : A ∈ fit P U ↔ A ∈ P ∧ A ⊆ U := by simp [fit]

theorem Valid.shrink (h : Valid P g) (U : Finset α) : Valid (fit P U) g := by
  constructor
  · intro D hd
    exact h.1 D (mem_fit.mp hd).1
  · intro D hd B hb
    have hd' := mem_fit.mp hd
    exact mem_fit.mpr ⟨h.2 D hd'.1 B (mem_fit.mp hb).1,sdiff_subset.trans hd'.2⟩

theorem Valid.size (h : Valid P g) (ha : A ∈ P) (hn : A.Nonempty) : 1 < A.card := by
  obtain ⟨k,hk⟩ := (h.1 _ ha).1
  have hh := card_pos.mpr hn
  omega

def Atom (P : Finset (Finset α)) (A : Finset α) : Prop :=
  A ∈ P ∧ A.Nonempty ∧ ∀ B ∈ P, Disjoint B A ∨ A ⊆ B

theorem Valid.atom (h : Valid P g) (hh : ∃ A ∈ P, A.Nonempty) : ∃ A, Atom P A := by
  have he : (P.filter (fun A => A.Nonempty)).Nonempty := by
    obtain ⟨A,ha,hn⟩ := hh
    exact ⟨A,mem_filter.mpr ⟨ha,hn⟩⟩
  obtain ⟨A,ha,hm⟩ := exists_min_image _ Finset.card he
  obtain ⟨ha,hn⟩ := mem_filter.mp ha
  refine ⟨A,ha,hn,?_⟩
  intro B hb
  by_cases hx : (A \ B).Nonempty
  · have hsub : A \ B ⊆ A := sdiff_subset
    have heq := eq_of_subset_of_card_le hsub (hm _ (mem_filter.mpr ⟨h.2 _ ha _ hb,hx⟩))
    left
    exact disjoint_left.mpr fun _ hy hz => (mem_sdiff.mp (heq.symm ▸ hz)).2 hy
  · right
    intro x hx'
    by_contra hn'
    exact hx ⟨x,mem_sdiff.mpr ⟨hx',hn'⟩⟩

def mass (P : Finset (Finset α)) (w : α → ℝ) := ∑ A ∈ P, ∏ x ∈ A, w x

def loc (g : α → ι) (U : Finset α) (w : α → ℝ) (i : ι) :=
  √(1+∑ x ∈ U with g x = i, w x ^ 2)

theorem loc_sq (g : α → ι) (U : Finset α) (w : α → ℝ) (i : ι) :
    loc g U w i ^ 2 = 1+∑ x ∈ U with g x = i, w x^2 := sq_sqrt (by positivity)

theorem loc_ge (g : α → ι) (U : Finset α) (w : α → ℝ) (i : ι) : 1 ≤ loc g U w i := by
  have hh := loc_sq g U w i
  have hl : 0 ≤ ∑ x ∈ U with g x = i, w x^2 := by positivity
  have hi : 0 ≤ loc g U w i := sqrt_nonneg _
  nlinarith

def avoid (g : α → ι) (U A : Finset α) := U.filter fun x => g x ∉ A.image g

theorem A_lt {A U : Finset α} (ha : A ⊆ U) (hn : A.Nonempty) : U \ A ⊂ U := by
  refine ⟨sdiff_subset,?_⟩
  obtain ⟨x,hx⟩ := hn
  exact fun h => (mem_sdiff.mp (h (ha hx))).2 hx

theorem avoid_sub (g : α → ι) (U A : Finset α) : avoid g U A ⊆ U \ A := by
  intro x hx
  obtain ⟨h1,h2⟩ := mem_filter.mp hx
  exact mem_sdiff.mpr ⟨h1,fun h => h2 (mem_image_of_mem g h)⟩

end Schrijver.Patterns
