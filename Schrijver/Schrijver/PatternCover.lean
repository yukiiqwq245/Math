import Schrijver.PatternBound

/-! # Parity of unions of feasible selections -/
noncomputable section
namespace Schrijver.Patterns
open Real Finset
open scoped Classical

variable {α ι : Type} {P Q R : Finset (Finset α)} {g : α → ι}
  {A : Finset α}

def cover (Q : Finset (Finset α)) := Q.biUnion id

@[simp] theorem mem_cover {x : α} : x ∈ cover Q ↔ ∃ D ∈ Q, x ∈ D := by simp [cover]

theorem in_cover (ha : A ∈ Q) : A ⊆ cover Q := fun _ h => mem_cover.mpr ⟨_,ha,h⟩

theorem Valid.diff_cover (hp : Valid P g) (ha : A ∈ P) (hq : Q ⊆ P) :
    A \ cover Q ∈ P := by
  induction Q using Finset.induction_on with
  | empty => simpa [cover] using ha
  | @insert B Q hb ih =>
    have hh : A \ cover (insert B Q) = (A \ cover Q) \ B := by
      ext x
      simp only [mem_sdiff,cover,biUnion_insert,id_eq,mem_union]
      tauto
    rw [hh]
    exact hp.2 _ (ih ((subset_insert _ _).trans hq)) _ (hq (mem_insert_self _ _))

theorem Valid.cover_even (hp : Valid P g) (hq : Q ⊆ P) : Even (cover Q).card := by
  induction Q using Finset.induction_on with
  | empty => simp [cover]
  | @insert B Q hb ih =>
    have hs : Q ⊆ P := (subset_insert _ _).trans hq
    have hh : cover (insert B Q) = (B \ cover Q) ∪ cover Q := by
      ext x
      simp only [mem_sdiff,cover,biUnion_insert,id_eq,mem_union]
      tauto
    rw [hh,card_union_of_disjoint sdiff_disjoint]
    exact (hp.1 _ (hp.diff_cover (hq (mem_insert_self _ _)) hs)).1.add (ih hs)

theorem Valid.difference_even (hp : Valid P g) (hq : Q ⊆ P) (hr : R ⊆ P) :
    Even (cover Q \ cover R).card := by
  have h : cover Q \ cover R = cover (Q.image (fun A => A \ cover R)) := by
    ext x
    simp only [mem_sdiff,mem_cover,mem_image]
    constructor
    · rintro ⟨⟨A,ha,hx⟩,hn⟩
      exact ⟨A \ cover R,⟨A,ha,rfl⟩,mem_sdiff.mpr ⟨hx,mt mem_cover.mp hn⟩⟩
    · rintro ⟨_,⟨A,ha,rfl⟩,hx⟩
      exact ⟨⟨A,ha,(mem_sdiff.mp hx).1⟩,mt mem_cover.mpr (mem_sdiff.mp hx).2⟩
  rw [h]
  apply hp.cover_even
  intro D hD
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hD
  exact hp.diff_cover (hq ha) hr

theorem cover_fit (P : Finset (Finset α)) (A : Finset α) : cover (fit P A) ⊆ A := by
  intro x hx
  obtain ⟨_,h,hx⟩ := mem_cover.mp hx
  exact (mem_fit.mp h).2 hx

theorem sparse_constant [Fintype ι] {t : ℝ} (hp : Valid P g) (ht : 0 ≤ t)
    (hi : Set.InjOn g (↑(cover P) : Set α)) :
    mass P (fun _ => t) ≤ √(1+t^2)^(cover P).card := by
  refine (mass_bound hp (fun _ => in_cover) (fun _ _ => ht)).trans_eq ?_
  let U := cover P
  have h1 (i : ι) (_ : i ∈ (univ : Finset ι)) (hn : i ∉ U.image g) :
      loc g U (fun _ => t) i = 1 := by
    have h : U.filter (fun x => g x=i) = ∅ := by
      exact eq_empty_of_forall_notMem fun x hx =>
        hn (mem_image.mpr ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
    rw [loc,h,sum_empty,add_zero,sqrt_one]
  unfold bound
  rw [← prod_subset (subset_univ (U.image g)) h1,prod_image hi,← prod_const]
  refine prod_congr rfl fun x hx => ?_
  have hh : U.filter (fun y => g y = g x) = {x} := by
    ext y
    rw [mem_filter,mem_singleton]
    exact ⟨fun ⟨h1,h2⟩ => hi h1 hx h2,fun he => by subst y; exact ⟨hx,rfl⟩⟩
  rw [loc,hh,sum_singleton]

end Schrijver.Patterns
