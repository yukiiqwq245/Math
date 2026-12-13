import Schrijver.Reweight

/-! # The singleton improvement for arbitrary nonnegative weights -/
noncomputable section
namespace Schrijver.Patterns
open Real Finset
open scoped Classical

variable {α ι : Type} {P : Finset (Finset α)} {U A : Finset α} {g : α → ι}
  {w : α → ℝ} {e f : α} {a b : ℝ}

variable [Fintype ι]

theorem balanced_bound (hp : Valid P g) (hs : ∀ D ∈ P, D ⊆ U)
    (hw : ∀ x ∈ U, 0 ≤ w x) (he : e ∈ U)
    (hu : ∀ x ∈ U, g x = g e → x = e) (hf : f ∈ U) (hne : g e ≠ g f)
    (hh : ∀ D ∈ P, e ∈ D ↔ f ∈ D) (ha : w f ≤ w e) :
    mass P w ≤ (1+w e*w f-w f^2/2)*∏ i ∈ univ.erase (g e), loc g U w i := by
  have hl := hw _ he
  have hr := hw _ hf
  let w' := evenWeights w e f
  have hn : ∀ x ∈ U, 0 ≤ w' x := by
    intro x hx
    unfold w' evenWeights
    split
    · exact sqrt_nonneg _
    · exact hw x hx
  rw [preserve (fun heq => hne (congrArg g heq)) hh hl hr]
  refine (mass_bound hp hs hn).trans ?_
  have h1 := pair_cost hr ha (loc_ge g U w (g f)) (loc_left he hu hl hr)
    (loc_right hf hne hl hr)
  have h2 : g f ∈ univ.erase (g e) := mem_erase.mpr ⟨hne.symm,mem_univ _⟩
  have hh' : ∏ i ∈ (univ.erase (g e)).erase (g f), loc g U w' i =
      ∏ i ∈ (univ.erase (g e)).erase (g f), loc g U w i := by
    exact prod_congr rfl fun i hi => loc_rest (mem_erase.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1
  rw [bound,← mul_prod_erase _ _ (mem_univ (g e)),← mul_prod_erase _ _ h2,
    ← mul_prod_erase _ (loc g U w) h2,hh',← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 (prod_nonneg fun _ _ => sqrt_nonneg _)

theorem singleton_bound (hp : Valid P g) (hs : ∀ D ∈ P, D ⊆ U)
    (hw : ∀ x ∈ U, 0 ≤ w x) {i : ι}
    (hu : ∀ x ∈ U, g x = i → ∀ y ∈ U, g y = i → x = y)
    (ha : ∀ x ∈ U, g x = i → w x = a)
    (hb : ∀ x ∈ U, g x ≠ i → w x = b) (hb' : 0 ≤ b) (ha' : b ≤ a) :
    mass P w ≤ (1+a*b-b^2/2)*∏ j ∈ univ.erase i, loc g U w j := by
  by_cases hei : ∃ e, g e = i ∧ ∃ A ∈ P, e ∈ A
  · obtain ⟨e,rfl,he⟩ := hei
    obtain ⟨f,hne,hh⟩ := hp.partner he
    obtain ⟨A,hA,he⟩ := he
    have h1 := hs A hA he
    have h2 := hs A hA ((hh A hA).mp he)
    rw [← ha e h1 rfl,← hb f h2 hne.symm]
    exact balanced_bound hp hs hw h1 (fun x hx hg => hu x hx hg e h1 rfl)
      h2 hne hh (by rwa [ha _ h1 rfl,hb _ h2 hne.symm])
  · let T := U.filter fun x => g x ≠ i
    have ht : ∀ D ∈ P, D ⊆ T := by
      intro D hd x hx
      exact mem_filter.mpr ⟨hs _ hd hx,fun eq => hei ⟨x,eq,D,hd,hx⟩⟩
    refine (mass_bound hp ht (w:=w) (fun x hx => hw x (mem_filter.mp hx).1)).trans ?_
    have hi : loc g T w i = 1 := by
      have h : T.filter (fun x => g x = i) = ∅ := eq_empty_of_forall_notMem fun x hx =>
        (mem_filter.mp (mem_filter.mp hx).1).2 (mem_filter.mp hx).2
      rw [loc,h,sum_empty,add_zero,sqrt_one]
    rw [bound,← mul_prod_erase _ _ (mem_univ i),hi]
    apply mul_le_mul (by nlinarith)
    · exact le_of_eq (prod_congr rfl fun j hj => loc_eq (fun x he => by
        rw [show T = U.filter (fun y => g y ≠ i) from rfl,mem_filter,he]
        exact ⟨And.left,fun h => ⟨h,(mem_erase.mp hj).1⟩⟩))
    · exact prod_nonneg fun _ _ => sqrt_nonneg _
    · nlinarith

end Schrijver.Patterns
