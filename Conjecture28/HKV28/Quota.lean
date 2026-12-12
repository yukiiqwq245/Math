import HKV28.Edge

open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

/-! Compositions, Vandermonde's identity and the hypergeometric marginals. -/
variable {I : Type} [Fintype I] {r s : ℕ}

abbrev Comp (I : Type) [Fintype I] (r : ℕ) := {k : I → ℕ // ∑ i, k i = r}

lemma comp_le (k : Comp I r) (i : I) : k.val i ≤ r := by
  have hh := single_le_sum (f:=k.val) (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [k.property] at hh
  exact hh

instance compFin (I : Type) [Fintype I] (r : ℕ) : Fintype (Comp I r) := by
  let f := fun k : Comp I r => fun i => (⟨k.val i, Nat.lt_succ_of_le (comp_le k i)⟩ : Fin (r+1))
  refine Fintype.ofInjective f ?_
  intro x y h
  exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))

def fill (a : I) (b : ℕ) (f : {i // i ≠ a} → ℕ) (i : I) : ℕ :=
  if h : i = a then b else f ⟨i,h⟩

omit [Fintype I] in
@[simp] lemma fill_self (a : I) (b : ℕ) (f : {i // i ≠ a} → ℕ) : fill a b f a = b :=
  dif_pos rfl

omit [Fintype I] in
@[simp] lemma fill_ne (a : I) (b : ℕ) (f : {i // i ≠ a} → ℕ) (i : {i // i ≠ a}) :
    fill a b f i.val = f i := dif_neg i.property

lemma tail_eq (a : I) (r : ℕ) (x y : Σ j : Fin (r+1), Comp {i // i ≠ a} (r-j.val))
    (h : x.1.val = y.1.val) (h' : x.2.val = y.2.val) : x = y := by
  rcases x with ⟨j,x⟩
  rcases y with ⟨k,y⟩
  obtain rfl : j = k := Fin.ext h
  have hh : x = y := Subtype.ext h'
  rw [hh]

def compIso (a : I) (r : ℕ) :
    Comp I r ≃ (Σ j : Fin (r+1), Comp {i // i ≠ a} (r-j.val)) where
  toFun k := ⟨⟨k.val a, Nat.lt_succ_of_le (comp_le k a)⟩,
    ⟨fun i => k.val i.val,by
      have h := k.property
      rw [Fintype.sum_eq_add_sum_subtype_ne _ a] at h
      simp only
      omega⟩⟩
  invFun x := ⟨fill a x.1.val x.2.val,by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ a, fill_self]
    simp_rw [fill_ne,x.2.property]
    exact Nat.add_sub_of_le (Nat.le_of_lt_succ x.1.isLt)⟩
  left_inv k := by
    apply Subtype.ext
    funext i
    change fill a _ _ i = k.val i
    unfold fill
    split
    · next h => subst i; rfl
    · rfl
  right_inv x := by
    rcases x with ⟨j,y⟩
    apply tail_eq a r
    · exact fill_self _ _ _
    · exact funext fun i => fill_ne a _ _ i

def ways (c : I → ℕ) (k : I → ℕ) := ∏ i, (c i).choose (k i)

lemma ways_sep (c : I → ℕ) (a : I) (r : ℕ)
    (x : Σ j : Fin (r+1), Comp {i // i ≠ a} (r-j.val)) :
    ways c ((compIso a r).symm x).val =
      (c a).choose x.1.val * ways (fun i : {i // i ≠ a} => c i.val) x.2.val := by
  unfold ways
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ a]
  simp only [compIso,Equiv.coe_fn_symm_mk,fill_self,fill_ne]

lemma choose_sum {I : Type} [Fintype I] (c : I → ℕ) (r : ℕ) :
    ∑ x : Comp I r, ways c x.val = (∑ i, c i).choose r := by
  cases isEmpty_or_nonempty I with
  | inl hi =>
    cases r with
    | zero =>
      have h : Unique (Comp I 0) := ⟨⟨⟨fun _ => 0,by simp⟩⟩,
        fun x => Subtype.ext (funext fun i => isEmptyElim i)⟩
      simp [ways]
    | succ r =>
      have h : IsEmpty (Comp I (r+1)) := ⟨fun x => by simpa using x.property⟩
      simp
  | inr h =>
    obtain ⟨a⟩ := h
    rw [← (compIso a r).symm.sum_comp (fun x => ways c x.val),Fintype.sum_sigma,
        Fintype.sum_eq_add_sum_subtype_ne c a,Nat.add_choose_eq,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => (c a).choose i * (∑ u : {i // i ≠ a}, c u.val).choose j) r,← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro j _
    simp_rw [ways_sep,← mul_sum]
    rw [choose_sum (fun i : {i // i ≠ a} => c i.val) (r-j.val)]
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x:=a) (by simp)

abbrev Star (r : ℕ) (c : I → ℕ) := {x : Comp I r // ∀ i, x.val i ≤ c i}

instance (priority := high) starFin (r : ℕ) (c : I → ℕ) : Fintype (Star r c) :=
  inferInstanceAs (Fintype {x : Comp I r // ∀ i, x.val i ≤ c i})

def count {c : I → ℕ} (x : Star r c) := x.val.val

def mult {c : I → ℕ} (x : Star r c) := ways c (count x)

lemma ways_zero (c : I → ℕ) (x : Comp I r) (hx : ¬∀ i, x.val i ≤ c i) :
    ways c x.val = 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp hx
  exact prod_eq_zero (mem_univ i) (Nat.choose_eq_zero_of_lt (lt_of_not_ge hi))

lemma star_sum (r : ℕ) (c : I → ℕ) :
    ∑ x : Star r c, mult x = (∑ i, c i).choose r := by
  rw [← choose_sum]
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _ => rfl)
  intro x hx
  exact ways_zero c x fun h => hx ⟨⟨x,h⟩,rfl⟩

lemma star_pos {c : I → ℕ} (x : Star r c) : 0 < mult x :=
  prod_pos fun i _ => Nat.choose_pos (x.property i)

lemma star_bound {c : I → ℕ} (h : ∑ i, c i = r+s) (x : Star r c) (a : I) :
    c a - s ≤ count x a ∧ count x a ≤ min (c a) r := by
  refine ⟨?_,le_min (x.property a) (comp_le x.val a)⟩
  have h' : ∑ i, count x i = r := x.val.property
  have hle : (∑ i : {i // i ≠ a}, count x i.val) ≤ ∑ i : {i // i ≠ a}, c i.val :=
    sum_le_sum fun i _ => x.property i.val
  rw [Fintype.sum_eq_add_sum_subtype_ne _ a] at h h'
  omega

lemma star_marginal (c : I → ℕ) (a : I) (k : ℕ) (hk : k ≤ r) :
    (∑ x : Star r c, if count x a = k then mult x else 0) =
      (c a).choose k * ((∑ i, c i) - c a).choose (r-k) := by
  let f := fun x : Comp I r => if x.val a = k then ways c x.val else 0
  have he : (∑ x : Star r c, if count x a = k then mult x else 0) = ∑ x, f x := by
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _ => rfl)
    intro x hx
    simp [f, ways_zero c x (fun h => hx ⟨⟨x,h⟩,rfl⟩)]
  rw [he,← (compIso a r).symm.sum_comp f,Fintype.sum_sigma,
    Fintype.sum_eq_add_sum_subtype_ne c a, Nat.add_sub_cancel_left,
    sum_eq_single (⟨k,Nat.lt_succ_of_le hk⟩ : Fin (r+1))]
  · simp only [f, show ∀ x, ((compIso a r).symm x).val a = x.1.val
      from fun _ => fill_self _ _ _, ways_sep, if_true]
    rw [← mul_sum, choose_sum]
  · intro j _ hj
    have hne : j.val ≠ k := fun e => hj (Fin.ext e)
    exact sum_eq_zero fun y _ => if_neg (by
      change fill a j.val y.val a ≠ k
      rwa [fill_self])
  · simp

def starProb {c : I → ℕ} (s : ℕ) (x : Star r c) := (mult x : ℝ) / normJ r s

lemma star_total {c : I → ℕ} (h : ∑ i, c i = r+s) :
    ∑ x : Star r c, starProb s x = 1 := by
  unfold starProb
  rw [← sum_div, ← Nat.cast_sum, star_sum,h]
  exact div_self (J_pos r s).ne'

lemma star_law {c : I → ℕ} (h : ∑ i, c i = r+s) (a : I) (k : ℕ) (hk : k ≤ r) :
    (∑ x : Star r c, if count x a = k then starProb s x else 0) = law r s (c a) k := by
  have he := star_marginal c a k hk
  rw [h] at he
  simpa only [starProb,law,bin,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_mul,
    sum_div,ite_div,zero_div] using congrArg (fun b : ℕ => (b:ℝ) / normJ r s) he

lemma star_nonempty {c : I → ℕ} (h : ∑ i, c i = r+s) : Nonempty (Star r c) := by
  by_contra! he
  simpa using star_total h

lemma star_full {c : I → ℕ} (h : ∑ i, c i = r+s) (a : I)
    (i : ℕ) (hi : i ≤ wd r s (c a)) :
    ∃ x : Star r c, idx s (c a) (count x a) = i := by
  have hb : c a ≤ r+s := h ▸ single_le_sum (f:=c) (fun _ _ => Nat.zero_le _) (mem_univ a)
  have hh := decode_le hb hi
  have hp := law_pos hh.1 hh.2
  rw [← star_law h a _ (by omega)] at hp
  by_contra! he
  refine hp.ne' (sum_eq_zero fun x _ => if_neg ?_)
  intro hx
  apply he x
  rw [hx, idx, Nat.add_sub_cancel]

lemma cast_mult {c : I → ℕ} (x : Star r c) : (mult x : ℝ) =
    ∏ i, bin (c i) (count x i) := by simp [mult,ways,bin]

end HKV
