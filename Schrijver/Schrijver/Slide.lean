import Schrijver.TwinBoard

/-! # A terminating sequence of transfers towards a balanced row vector -/
noncomputable section
namespace Schrijver.Transfer
open Real Finset
open scoped Classical

open Loop Rows

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
  {X Y : Row V} {P : Duo V} {a b : ℕ} {r : V → ℕ}
variable {W B : Finset V} {s t : V → ℕ} {m : ℕ}

def distance (W : Finset V) (r t : V → ℕ) := ∑ i ∈ W, (r i - t i)

def normal (W : Finset V) (l : ℕ) (r : V → ℕ) := ∏ i ∈ W, (l.choose (r i):ℝ)

omit [Fintype V] in
theorem normal_pos (h : ∀ i ∈ W, r i ≤ a) : 0 < normal W a r :=
  prod_pos (fun i hi => by exact_mod_cast Nat.choose_pos (h i hi))

omit [Fintype V] in
theorem normal_split (hu : u ∈ W) (hv : v ∈ W) (hne : u ≠ v) (l : ℕ) (r : V → ℕ) :
    normal W l r = (l.choose (r u):ℝ) * l.choose (r v) * normal (W \ {u,v}) l r := by
  have hs : {u,v} ⊆ W := insert_subset hu (singleton_subset_iff.mpr hv)
  rw [normal,← prod_sdiff hs,prod_insert (by simpa using hne),prod_singleton,mul_comm]
  rfl

structure Match (W : Finset V) (l : ℕ) (t r : V → ℕ) : Prop where
  sum : (∑ i ∈ W, r i) = ∑ i ∈ W, t i
  same : ∀ i ∉ W, r i = t i
  cap : ∀ i ∈ W, r i ≤ l

structure Move (W : Finset V) (t r : V → ℕ) (u v : V) : Prop where
  hi : u ∈ W
  lo : v ∈ W
  above : t u < r u
  below : r v < t v

variable {l : ℕ}

omit [Fintype V] in
theorem Match.step (h : Match W l t r) (hne : r ≠ t) :
    ∃ u v, Move W t r u v := by
  have h1 : ∃ u ∈ W, t u < r u := by
    by_contra! hc
    have he := (sum_eq_sum_iff_of_le hc).mp h.sum
    exact hne (funext fun i => if hi : i ∈ W then he i hi else h.same i hi)
  have h2 : ∃ v ∈ W, r v < t v := by
    by_contra! hc
    have he := (sum_eq_sum_iff_of_le hc).mp h.sum.symm
    exact hne (funext fun i => if hi : i ∈ W then (he i hi).symm else h.same i hi)
  obtain ⟨u,hu,hu'⟩ := h1
  obtain ⟨v,hv,hv'⟩ := h2
  exact ⟨u,v,hu,hv,hu',hv'⟩

namespace Move
variable (p : Move W t r u v)
include p
omit [Fintype V]

theorem ne : u ≠ v := by
  rintro rfl
  exact p.above.not_ge p.below.le

theorem comparison (ht : balancedRows W t) : r v ≤ r u-1 := by
  have := ht v p.lo u p.hi
  have := p.above
  have := p.below
  omega

theorem drop : distance W (slide u v r) t < distance W r t := by
  refine sum_lt_sum (fun i hi => ?_) ⟨u,p.hi,?_⟩
  · by_cases h : i = u
    · subst i; rw [slide_left]; omega
    by_cases h' : i = v
    · subst i; rw [slide_right _ p.ne]; have := p.below; omega
    rw [slide_other _ ⟨h,h'⟩]
  · rw [slide_left]; have := p.above; omega

theorem update (h : Match W l t r) (hc : ∀ i ∈ W, t i ≤ l) : Match W l t (slide u v r) := by
  constructor
  · rw [← h.sum,sum_two p.hi p.lo p.ne,sum_two p.hi p.lo p.ne r,slide_left,slide_right _ p.ne,
      sum_congr (s₁:=W \ {u,v}) rfl (fun i hi => slide_other r (away_pair hi).2)]
    have := p.above
    omega
  · intro i hi
    rw [slide_other _ (show others u v i from
      ⟨fun e => hi (e.symm ▸ p.hi),fun e => hi (e.symm ▸ p.lo)⟩),h.same i hi]
  intro i hi
  by_cases h1 : i = u
  · subst i
    rw [slide_left]
    exact (Nat.sub_le _ _).trans (h.cap u p.hi)
  by_cases h2 : i = v
  · subst i
    rw [slide_right _ p.ne]
    exact p.below.trans_le (hc v p.lo)
  rw [slide_other _ ⟨h1,h2⟩]
  exact h.cap i hi

end Move

end Schrijver.Transfer
