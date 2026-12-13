import Schrijver.Patterns

/-! # A recurrence for the product of the local norms -/
noncomputable section
namespace Schrijver.Patterns
open Real Finset
open scoped Classical

variable {α ι : Type} {U A : Finset α} {g : α → ι} {w : α → ℝ}

theorem loc_eq {U V : Finset α} {i : ι} (h : ∀ x, g x = i → (x ∈ U ↔ x ∈ V)) :
    loc g U w i = loc g V w i := by
  have hh : (U.filter (fun x => g x = i)) = V.filter (fun x => g x = i) := by
    ext x
    by_cases hx : g x = i
    · simp only [mem_filter,h x hx,hx]
    · simp [hx]
  rw [loc,loc,hh]

theorem loc_step (hs : A ⊆ U) (hi : Set.InjOn g (↑A : Set α)) (w : α → ℝ)
    {x : α} (hx : x ∈ A) : loc g U w (g x)^2 = loc g (U \ A) w (g x)^2 + w x ^ 2 := by
  have h : (U.filter (fun y => g y = g x)) =
      insert x ((U \ A).filter (fun y => g y = g x)) := by
    ext y
    by_cases he : y = x
    · subst y; simp [hs hx]
    by_cases hg : g y = g x
    · have hn : y ∉ A := fun h => he (hi h hx hg)
      simp [he,hg,hn]
    · simp [he,hg]
  rw [loc_sq,loc_sq,h,sum_insert (by simp [hx])]
  ring

variable [Fintype ι]
def bound (g : α → ι) (U : Finset α) (w : α → ℝ) := ∏ i, loc g U w i

theorem bound_ge (g : α → ι) (U : Finset α) (w : α → ℝ) : 1 ≤ bound g U w := by
  simpa only [bound,prod_const_one] using prod_le_prod (s:=univ) (f:=fun _ : ι => (1:ℝ)) (g:=loc g U w)
    (fun _ _ => zero_le_one) (fun i _ => loc_ge g U w i)

theorem bound_step (hs : A ⊆ U) (hi : Set.InjOn g (↑A : Set α)) (hn : 1 < A.card)
    (hw : ∀ x ∈ U, 0 ≤ w x) :
    bound g (U \ A) w + (∏ x ∈ A, w x)*bound g (avoid g U A) w ≤ bound g U w := by
  let I := A.image g
  have he (i : ι) (h : i ∈ Iᶜ) : loc g (U \ A) w i = loc g U w i := by
    apply loc_eq
    intro x hx
    have hn : x ∉ A := fun h' => mem_compl.mp h (mem_image.mpr ⟨x,h',hx⟩)
    simp [hn]
  have hf (i : ι) (h : i ∈ Iᶜ) : loc g (avoid g U A) w i = loc g U w i := by
    apply loc_eq
    intro x hx
    have hn : i ∉ A.image g := mem_compl.mp h
    simp only [avoid,mem_filter,hx,hn,not_false_eq_true,and_true]
  have h1 : (∏ i ∈ I, loc g (avoid g U A) w i) = 1 := by
    apply prod_eq_one
    intro i h
    have hh : loc g (avoid g U A) w i = loc g ∅ w i := by
      apply loc_eq
      intro x hx
      simp only [avoid,mem_filter,hx,show i ∈ A.image g from h,not_true_eq_false,and_false,notMem_empty]
    rw [hh]; simp [loc]
  have hd := cauchy_prod (a:=fun x => loc g (U \ A) w (g x)) (b:=w)
    (c:=fun x => loc g U w (g x)) hn (fun _ _ => sqrt_nonneg _) (fun i h => hw i (hs h))
    (fun _ _ => sqrt_nonneg _) (fun _ h => loc_step hs hi w h)
  unfold bound
  rw [← prod_mul_prod_compl I (loc g (U \ A) w),← prod_mul_prod_compl I (loc g (avoid g U A) w),
    ← prod_mul_prod_compl I (loc g U w),h1,one_mul,prod_congr rfl he,prod_congr rfl hf]
  rw [show I = A.image g from rfl,prod_image hi,prod_image hi,← add_mul]
  exact mul_le_mul_of_nonneg_right hd (prod_nonneg fun _ _ => sqrt_nonneg _)

end Schrijver.Patterns
