import HKV28.Pin

open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

open Polynomial Filter Topology
open scoped ComplexConjugate

/-! The sign of the ordered minors for uncomplemented counts. -/

lemma root_im (a b c d : ℝ) (x : ℂ) :
    (-((a:ℂ)+b*x)/((c:ℂ)+d*x)).im =
      ((a*d-b*c) * x.im) / Complex.normSq ((c:ℂ)+d*x) := by
  rw [Complex.div_im,← sub_div]
  congr 1
  simp only [Complex.neg_im,Complex.neg_re,Complex.add_im,Complex.add_re,
    Complex.ofReal_im,Complex.ofReal_re,Complex.im_ofReal_mul,Complex.re_ofReal_mul]
  ring

lemma affine_ne (c d : ℝ) (hd : 0 < d) (x : ℂ) (hx : Up x) : (c:ℂ)+d*x ≠ 0 := by
  apply up_ne
  simp only [Up,Complex.add_im,Complex.ofReal_im,Complex.im_ofReal_mul,zero_add]
  exact mul_pos hd hx

lemma two_test (a b c d : ℝ) (hd : 0 < d) :
    (∀ x y : ℂ, Up x → Up y → (a:ℂ)+b*x+((c:ℂ)+d*x)*y ≠ 0) ↔ a*d ≤ b*c := by
  constructor
  · intro h
    by_contra! hb
    let x := Complex.I
    have hx : Up x := by simp [Up,x]
    have hne := affine_ne c d hd x hx
    have hy : Up (-((a:ℂ)+b*x)/((c:ℂ)+d*x)) := by
      rw [Up,root_im]
      exact div_pos (mul_pos (sub_pos.mpr hb) hx) (Complex.normSq_pos.mpr hne)
    exact h x _ hx hy (by rw [mul_div_cancel₀ _ hne,add_neg_cancel])
  · intro h x y hx hy he
    have hne := affine_ne c d hd x hx
    have hh : y = -((a:ℂ)+b*x)/((c:ℂ)+d*x) := by
      rw [eq_div_iff hne,mul_comm,← neg_eq_of_add_eq_zero_right he]
    rw [hh,Up,root_im] at hy
    exact not_lt.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (le_of_lt hx))
      (Complex.normSq_nonneg _)) hy

def firstBit (p : Bool × Bool) := p.1.toNat
def lastBit (p : Bool × Bool) := p.2.toNat

lemma two_bi (M : Bool × Bool → ℝ) (h : 0 < M (true,true)) :
    Bi firstBit lastBit (fun b => (M b:ℂ)) ↔
      M (false,false) * M (true,true) ≤ M (true,false) * M (false,true) := by
  rw [← two_test _ _ _ _ h]
  unfold Bi
  have he (x y : ℂ) :
      (∑ a, (M a:ℂ) * x ^ firstBit a * y ^ lastBit a) =
        (M (false,false):ℂ) + M (true,false)*x +
           ((M (false,true):ℂ) + M (true,true)*x)*y := by
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,firstBit,lastBit,Bool.toNat_true,
      Bool.toNat_false,pow_one,pow_zero]
    ring
  simp_rw [he]

variable {A : Type} [Fintype A] {d : ℕ}

def entry (k l : A → ℕ) (w : A → ℝ) (i j : ℕ) :=
  ∑ a, if k a = i ∧ l a = j then w a else 0

lemma entry_pos (k l : A → ℕ) (w : A → ℝ) (hw : ∀ a, 0 < w a) (i j)
    (h : ∃ a, k a = i ∧ l a = j) : 0 < entry k l w i j := by
  obtain ⟨a,ha⟩ := h
  exact sum_pos' (fun x _ => by split; exact (hw x).le; exact le_rfl)
    ⟨a,mem_univ a,by rw [if_pos ha]; exact hw a⟩

def smallM (k l : A → ℕ) (w : A → ℝ) (s u : Bits d) (b : Bool × Bool) :=
   entry k l w (wt (bcons b.1 s)) (wt (bcons b.2 u)) /
   (bin (d+1) (wt (bcons b.1 s)) * bin (d+1) (wt (bcons b.2 u)))

lemma pin_entry (k l : A → ℕ) (w : A → ℝ) (s u : Bits d) (b : Bool × Bool) :
    pinPair k l (fun a => (w a:ℂ)) s u 0 b = (smallM k l w s u b:ℂ) := by
  rw [pinPair,smallM,entry,sum_div,Complex.ofReal_sum]
  apply sum_congr rfl
  intro a _
  rw [bitP_zero,bitP_zero]
  by_cases hk : k a = wt (bcons b.1 s) <;> by_cases hl : l a = wt (bcons b.2 u)
  · simp [hk,hl,mass]; ring
  · simp [hl, mass_of_ne (Ne.symm hl)]
  · simp [hk, mass_of_ne (Ne.symm hk)]
  · simp [hk, mass_of_ne (Ne.symm hk)]

lemma smallM_bi (k l : A → ℕ) (w : A → ℝ) (s u : Bits d)
    (hk : ∀ a, k a ≤ d+1) (hl : ∀ a, l a ≤ d+1)
    (h : Bi k l (fun a => (w a:ℂ)))
    (hm : ∀ i, i ≤ d+1 → ∀ j, j ≤ d+1 → 0 < entry k l w i j) :
    Bi firstBit lastBit (fun b => (smallM k l w s u b:ℂ)) := by
  have he (b : Bool × Bool) : 0 < smallM k l w s u b :=
    div_pos (hm _ (wt_le _) _ (wt_le _)) (mul_pos (bin_pos (wt_le _)) (bin_pos (wt_le _)))
  simp_rw [← pin_entry]
  refine bi_lim _ _ (p:=pinPair k l (fun a => (w a:ℂ)) s u)
    (pinPair_bi k l _ s u hk hl h) (pinPair_cont k l _ s u) ?_
  simp_rw [pin_entry]
  rw [← Complex.ofReal_sum]
  exact Complex.ofReal_ne_zero.mpr (sum_pos (fun b _ => he b) univ_nonempty).ne'

def AntiTP (d : ℕ) (M : ℕ → ℕ → ℝ) :=
  ∀ i i' j j', i ≤ i' → i' ≤ d → j ≤ j' → j' ≤ d →
    M i j * M i' j' ≤ M i j' * M i' j

lemma adj_to_anti (d : ℕ) (M : ℕ → ℕ → ℝ)
    (hp : ∀ i, i ≤ d → ∀ j, j ≤ d → 0 < M i j)
    (ha : ∀ i, i < d → ∀ j, j < d → M i j * M (i+1) (j+1) ≤ M i (j+1) * M (i+1) j) :
    AntiTP d M := by
  have row (i : ℕ) (hi : i < d) (j l : ℕ) (hj : j ≤ l) (hl : l ≤ d) :
      M i j / M (i+1) j ≤ M i l / M (i+1) l := by
    induction l, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ l h ih =>
      refine (ih (by omega)).trans ?_
      exact (div_le_div_iff₀ (hp _ hi _ (by omega)) (hp _ hi _ hl)).mpr (ha i hi l hl)
  intro i k j l hik hk hjl hl
  have he : M i j / M i l ≤ M k j / M k l := by
    induction k, hik using Nat.le_induction with
    | base => exact le_rfl
    | succ k h ih =>
      refine (ih (by omega)).trans ?_
      apply (div_le_div_iff₀ (hp _ (by omega) _ hl) (hp _ hk _ hl)).mpr
      rw [mul_comm (M (k+1) j)]
      exact (div_le_div_iff₀ (hp _ hk _ (by omega)) (hp _ hk _ hl)).mp (row k hk j l hjl hl)
  rw [mul_comm (M i l)]
  exact (div_le_div_iff₀ (hp _ (by omega) _ hl) (hp _ hk _ hl)).mp he

theorem bi_anti {k l : A → ℕ} {w : A → ℝ}
    (hk : ∀ a, k a ≤ d) (hl : ∀ a, l a ≤ d) (h : Bi k l (fun a => (w a:ℂ)))
    (hm : ∀ i, i ≤ d → ∀ j, j ≤ d → 0 < entry k l w i j) :
    AntiTP d (entry k l w) := by
  apply adj_to_anti d _ hm
  intro i hi j hj
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨s,hs⟩ := wt_exists (Nat.le_of_lt_succ hi)
    obtain ⟨u,hu⟩ := wt_exists (Nat.le_of_lt_succ hj)
    have hp : 0 < smallM k l w s u (true,true) :=
      div_pos (hm _ (wt_le _) _ (wt_le _)) (mul_pos (bin_pos (wt_le _)) (bin_pos (wt_le _)))
    have ht := (two_bi _ hp).mp (smallM_bi k l w s u hk hl h hm)
    simp only [smallM,wt_cons,Bool.toNat_true,Bool.toNat_false,zero_add,
      hs,hu,add_comm 1 i,add_comm 1 j] at ht
    have ha := bin_pos (show i ≤ d+1 by omega)
    have hb := bin_pos (show j ≤ d+1 by omega)
    have hc := bin_pos (show i+1 ≤ d+1 by omega)
    have hd := bin_pos (show j+1 ≤ d+1 by omega)
    rw [mul_comm (entry k l w i (j+1))]
    field_simp at ht
    exact ht

end HKV
