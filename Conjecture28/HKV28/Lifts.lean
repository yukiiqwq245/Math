import HKV28.Counts
import Mathlib.LinearAlgebra.Matrix.Permanent

open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

/-! From the definition by independent uniform permutations to color counts. -/
abbrev Sq (n : ℕ) (α : Type) := Fin n → Fin n → α
abbrev Dials (n m : ℕ) := Sq n (Equiv.Perm (Fin m))
abbrev Mark (n m : ℕ) := Fin n → Fin m → Fin n
abbrev Point (n m : ℕ) := Fin n × Fin m

variable {n m : ℕ}

/-- Each cell is multiplied by its permutation matrix. -/
def blockLift (A : Sq n ℝ) (π : Dials n m) :
    Matrix (Point n m) (Point n m) ℝ :=
  Matrix.of fun x y => if π x.1 y.1 x.2 = y.2 then A x.1 y.1 else 0

/-- The expected permanent of the independent uniform m-lift. -/
def F (j : ℕ) (A : Sq n ℝ) : ℝ :=
  (∑ π : Dials n j, (blockLift A π).permanent) / Fintype.card (Dials n j)

def valid (π : Dials n m) (σ : Perm (Point n m)) : Prop :=
  ∀ x, π x.1 (σ x).1 x.2 = (σ x).2

def respects (π : Dials n m) (u v : Mark n m) : Prop :=
  ∀ i j a, u i a = j ↔ v j (π i j a) = i

def rowMark (σ : Perm (Point n m)) : Mark n m := fun i a => (σ (i,a)).1
def colMark (σ : Perm (Point n m)) : Mark n m := rowMark σ.symm

lemma respects_of_valid {π : Dials n m} {σ : Perm (Point n m)}
    (h : valid π σ) : respects π (rowMark σ) (colMark σ) := by
  intro i j a
  constructor
  · intro hij
    have e : σ (i,a) = (j,π i j a) := by
      refine Prod.ext hij ?_
      change (σ (i,a)).1 = j at hij
      simp only [← hij]
      exact (h (i,a)).symm
    change (σ.symm (j,π i j a)).1 = i
    rw [← e, σ.symm_apply_apply]
  · intro hij
    let x := σ.symm (j,π i j a)
    have he : σ x = (j,π i j a) := σ.apply_symm_apply _
    have e : π x.1 j x.2 = π i j a := by
      have hh := h x
      rw [he] at hh
      exact hh
    change x.1 = i at hij
    rw [hij] at e
    have ex : x = (i,a) := Prod.ext hij ((π i j).injective e)
    change (σ (i,a)).1 = j
    rw [← ex, he]

def markPerm (π : Dials n m) (u v : Mark n m) (h : respects π u v) :
    Perm (Point n m) where
  toFun x := (u x.1 x.2,π x.1 (u x.1 x.2) x.2)
  invFun y := (v y.1 y.2,(π (v y.1 y.2) y.1).symm y.2)
  left_inv := by
    rintro ⟨i,a⟩
    dsimp
    rw [(h i (u i a) a).mp rfl, Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨j,b⟩
    dsimp
    have e := (h (v j b) j ((π (v j b) j).symm b)).mpr
      (by simp)
    rw [e, Equiv.apply_symm_apply]

def markIso (π : Dials n m) :
    {σ : Perm (Point n m) // valid π σ} ≃
     {w : Mark n m × Mark n m // respects π w.1 w.2} where
  toFun σ := ⟨(rowMark σ.val,colMark σ.val),respects_of_valid σ.property⟩
  invFun w := ⟨markPerm π w.val.1 w.val.2 w.property,fun _ => rfl⟩
  left_inv σ := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    exact Prod.ext rfl (σ.property x)
  right_inv w := by
    apply Subtype.ext
    rfl

lemma sum_if {X : Type} [Fintype X] (p : X → Prop) [DecidablePred p] (f : X → ℝ) :
    (∑ x, if p x then f x else 0) = ∑ x : {x // p x}, f x.val := by
  rw [← sum_filter, sum_subtype _ (by simp : ∀ x, x ∈ univ.filter p ↔ p x)]

def rowWeight (A : Sq n ℝ) (u : Mark n m) : ℝ :=
  ∏ x : Point n m, A x.1 (u x.1 x.2)

theorem per_mark (A : Sq n ℝ) (π : Dials n m) :
    (blockLift A π).permanent =
    ∑ w : Mark n m × Mark n m, if respects π w.1 w.2 then rowWeight A w.1 else 0 := by
  classical
  rw [← Matrix.permanent_transpose, Matrix.permanent, sum_if]
  calc
    _ = ∑ σ : Perm (Point n m), if valid π σ then rowWeight A (rowMark σ) else 0 := by
      apply sum_congr rfl
      intro σ _
      simp only [blockLift, Matrix.transpose_apply, Matrix.of_apply, Fintype.prod_ite_zero]
      split_ifs <;> first | rfl | contradiction
    _ = _ := by
      rw [sum_if]
      exact Fintype.sum_equiv (markIso π) _ _ (fun σ => rfl)

def multiHist (u : Mark n m) : Sq n ℕ := fun i => hist (u i)

def mono (A : Sq n ℝ) (C : Sq n ℕ) := ∏ i, ∏ j, A i j ^ C i j

theorem rowWeight_eq (A : Sq n ℝ) (u : Mark n m) :
    rowWeight A u = mono A (multiHist u) := by
  unfold rowWeight mono
  rw [Fintype.prod_prod_type]
  apply prod_congr rfl
  intro i _
  rw [← Fintype.prod_fiberwise (u i) (fun a => A i (u i a))]
  apply prod_congr rfl
  intro j _
  calc
    _ = ∏ _ : {a // u i a = j}, A i j := by
      apply prod_congr rfl
      intro a _
      rw [a.property]
    _ = _ := by simp [multiHist,hist]

def edgeWays (m k : ℕ) := (k.factorial : ℝ) * (m-k).factorial

lemma prod_if₂ {α β : Type} [Fintype α] [Fintype β] (p : α → β → Prop)
    [∀ i j, Decidable (p i j)] (f : α → β → ℝ) :
    (∏ i, ∏ j, if p i j then f i j else 0) =
    if ∀ i j, p i j then ∏ i, ∏ j, f i j else 0 := by
  split
  · rename_i h; simp [h]
  · rename_i h
    obtain ⟨x,hx⟩ := not_forall.mp h
    obtain ⟨y,hy⟩ := not_forall.mp hx
    exact prod_eq_zero (mem_univ x) (prod_eq_zero (mem_univ y) (if_neg hy))

theorem count_dials (u v : Mark n m) :
    (∑ π : Dials n m, if respects π u v then (1:ℝ) else 0) =
      if ∀ i j, multiHist u i j = multiHist v j i then
        ∏ i, ∏ j, edgeWays m (multiHist u i j) else 0 := by
  let h := fun i j (σ : Perm (Fin m)) =>
    if ∀ a, u i a = j ↔ v j (σ a) = i then (1:ℝ) else 0
  have hh (i j : Fin n) : (∑ σ, h i j σ) =
      if multiHist u i j = multiHist v j i then edgeWays m (multiHist u i j) else 0 := by
    unfold h
    rw [sum_if]
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
    have hc := cardinal_match (fun a => u i a = j) (fun b => v j b = i)
    have hc' := congrArg (fun a : ℕ => (a : ℝ)) hc
    simp only [Fintype.card_fin, Nat.cast_ite,Nat.cast_mul,Nat.cast_zero] at hc'
    convert! hc' using 1
    congr 2; exact Subsingleton.elim _ _
  calc
    _ = ∏ i, ∏ j, ∑ σ, h i j σ := by
      simp_rw [Fintype.prod_sum]
      apply sum_congr rfl
      intro π _
      unfold h
      rw [prod_if₂]
      simp only [prod_const_one]
      split_ifs <;> first | rfl | contradiction
    _ = _ := by
      simp_rw [hh]
      rw [prod_if₂]
      split_ifs <;> rfl

def trans {α : Type} (C : Sq n α) : Sq n α := fun i j => C j i

def Marg (m : ℕ) (C : Sq n ℕ) : Prop :=
  (∀ i, ∑ j, C i j = m) ∧ (∀ j, ∑ i, C i j = m)

lemma count_marks (C : Sq n ℕ) (h : ∀ i, ∑ j, C i j = m) :
    Fintype.card {u : Mark n m // multiHist u = C} *
     (∏ i, ∏ j, (C i j).factorial) = m.factorial ^ n := by
  let e : {u : Mark n m // multiHist u = C} ≃
       ((i : Fin n) → {f : Fin m → Fin n // hist f = C i}) :=
    { toFun := fun u i => ⟨u.val i,congrFun u.property i⟩
      invFun := fun v => ⟨fun i => (v i).val,funext fun i => (v i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e,Fintype.card_pi, ← prod_mul_distrib]
  have hx (i : Fin n) := word_count (Fin m) (C i) (by rw [h,Fintype.card_fin])
  simp_rw [hx]
  simp

abbrev Table (n m : ℕ) := {C : Sq n ℕ // Marg m C}

lemma rowBound {f : Fin n → ℕ} {m} (h : ∑ i, f i = m) (i) : f i ≤ m := by
  rw [← h]
  exact single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ i)

instance instTable (n m : ℕ) : Fintype (Table n m) := by
  let e : Table n m → Sq n (Fin (m+1)) :=
    fun C i j => ⟨C.val i j, Nat.lt_succ_of_le (rowBound (C.property.1 i) j)⟩
  have he : Function.Injective e := by
    intro X Y h
    apply Subtype.ext
    funext i j
    exact congrArg Fin.val (congrFun (congrFun h i) j)
  exact Fintype.ofInjective e he

lemma hist_row (u : Mark n m) (i) : ∑ j, multiHist u i j = m := by
  simpa [multiHist] using hist_sum (u i)

def matching (w : Mark n m × Mark n m) : Prop :=
  ∀ i j, multiHist w.1 i j = multiHist w.2 j i
abbrev Good (n m : ℕ) := {w : Mark n m × Mark n m // matching w}

def toTable (w : Good n m) : Table n m :=
  ⟨multiHist w.val.1,hist_row _,by
    intro j
    rw [sum_congr rfl (fun i _ => w.property i j)]
    exact hist_row w.val.2 j⟩

def pairFiber (C : Table n m) :
    {w : Good n m // toTable w = C} ≃
     {u : Mark n m // multiHist u = C.val} ×
       {v : Mark n m // multiHist v = trans C.val} where
  toFun w := (⟨w.val.val.1, congrArg Subtype.val w.property⟩,
    ⟨w.val.val.2,by
      have h : multiHist w.val.val.1 = C.val := congrArg Subtype.val w.property
      funext i j
      rw [← w.val.property, h]; rfl⟩)
  invFun z := ⟨⟨(z.1.val,z.2.val),by
    intro i j
    change multiHist z.1.val i j = multiHist z.2.val j i
    rw [z.1.property,z.2.property]; rfl⟩,by apply Subtype.ext; exact z.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def fact (i : ℕ) : ℝ := i.factorial
def cf (m c : ℕ) : ℝ := fact (m-c) / (fact m * fact c)
def coeff (m : ℕ) (C : Sq n ℕ) : ℝ :=
  fact m ^ (2*n) * ∏ i, ∏ j, cf m (C i j)

lemma fact_pos (m) : 0 < fact m := by unfold fact; exact_mod_cast Nat.factorial_pos m
lemma fact_ne (m) : fact m ≠ 0 := (fact_pos m).ne'
lemma cf_pos (m k) : 0 < cf m k :=
  div_pos (fact_pos _) (mul_pos (fact_pos _) (fact_pos _))

lemma mark_card_real (X : Sq n ℕ) (h : ∀ i, ∑ j, X i j = m) :
    (Fintype.card {u : Mark n m // multiHist u = X} : ℝ) =
    fact m ^ n / ∏ i, ∏ j, fact (X i j) := by
  apply (eq_div_iff (show (∏ i, ∏ j, fact (X i j)) ≠ 0 from
    prod_ne_zero_iff.mpr fun _ _ => prod_ne_zero_iff.mpr fun _ _ => fact_ne _)).mpr
  unfold fact
  exact_mod_cast count_marks X h

lemma fiber_card_real (C : Table n m) :
    (Fintype.card {w : Good n m // toTable w = C} : ℝ) =
    (fact m ^ n / ∏ i, ∏ j, fact (C.val i j)) ^ 2 := by
  rw [Fintype.card_congr (pairFiber C),Fintype.card_prod,Nat.cast_mul,
    mark_card_real _ C.property.1,mark_card_real (trans C.val) C.property.2]
  unfold trans
  rw [prod_comm (f := fun i j => fact (C.val j i)),pow_two]

lemma dial_card_real (n m : ℕ) :
    (Fintype.card (Dials n m) : ℝ) = ∏ _i : Fin n, ∏ _j : Fin n, fact m := by
  simp [Dials,Sq,Fintype.card_perm,fact]

lemma regroup_coeff (C : Table n m) :
    (Fintype.card {w : Good n m // toTable w = C} : ℝ) *
      (∏ i, ∏ j, edgeWays m (C.val i j)) / Fintype.card (Dials n m) =
    coeff m C.val := by
  rw [fiber_card_real, dial_card_real]
  change _ * (∏ i, ∏ j, fact (C.val i j) * fact (m-C.val i j)) / _ = _
  simp only [coeff,cf,prod_mul_distrib,prod_div_distrib]
  have h : (∏ i, ∏ j, fact (C.val i j)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ _ => prod_ne_zero_iff.mpr fun _ _ => fact_ne _
  rw [mul_comm (2:ℕ) n, pow_mul]
  rw [div_pow, pow_two (∏ i, ∏ j, fact (C.val i j))]
  generalize (∏ i, ∏ j, fact (m-C.val i j)) = b
  generalize (∏ i, ∏ j, fact (C.val i j)) = a at h ⊢
  generalize (∏ _i : Fin n, ∏ _j : Fin n, fact m) = d
  rw [div_mul_eq_mul_div]
  field_simp

lemma dial_weight (A : Sq n ℝ) (w : Mark n m × Mark n m) :
    (∑ π : Dials n m, if respects π w.1 w.2 then rowWeight A w.1 else 0) =
     if matching w then (∏ i, ∏ j, edgeWays m (multiHist w.1 i j)) *
       mono A (multiHist w.1) else 0 := by
  calc
    _ = (∑ π : Dials n m, if respects π w.1 w.2 then (1:ℝ) else 0) *
        mono A (multiHist w.1) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro π _
      simp [ite_mul,rowWeight_eq]
    _ = _ := by
      rw [count_dials,ite_mul,zero_mul]
      unfold matching
      split_ifs <;> rfl

theorem expansion (A : Sq n ℝ) (m : ℕ) :
    F m A = ∑ C : Table n m, coeff m C.val * mono A C.val := by
  unfold F
  simp_rw [per_mark]
  rw [sum_comm]
  simp_rw [dial_weight]
  rw [sum_if, ← Fintype.sum_fiberwise (toTable (n := n) (m := m)), div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro C _
  let g := fun D : Table n m => (∏ i, ∏ j, edgeWays m (D.val i j)) * mono A D.val
  calc
    _ = (∑ _ : {w : Good n m // toTable w = C}, g C) /
        Fintype.card (Dials n m) := by
      rw [div_eq_mul_inv]
      congr 1
      apply sum_congr rfl
      intro w _
      change g (toTable w.val) = g C
      rw [w.property]
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, ← regroup_coeff]
      unfold g
      ring

variable {r s : ℕ}

def merge (x : Table n r × Table n s) : Table n (r+s) :=
  ⟨fun i j => x.1.val i j + x.2.val i j,
    fun i => by rw [sum_add_distrib,x.1.property.1,x.2.property.1],
    fun j => by rw [sum_add_distrib,x.1.property.2,x.2.property.2]⟩

abbrev Split (r s : ℕ) (C : Table n (r+s)) :=
  {x : Table n r × Table n s // merge x = C}

def conv (r s : ℕ) (C : Table n (r+s)) :=
  ∑ x : Split r s C, coeff r x.val.1.val * coeff s x.val.2.val

lemma mono_merge (x : Table n r × Table n s) (A : Sq n ℝ) :
    mono A (merge x).val = mono A x.1.val * mono A x.2.val := by
  simp only [mono, merge, pow_add, prod_mul_distrib]

lemma expand_product (A : Sq n ℝ) (r s : ℕ) :
    F r A * F s A = ∑ C : Table n (r+s), conv r s C * mono A C.val := by
  let g := fun x : Table n r × Table n s =>
    coeff r x.1.val * mono A x.1.val * (coeff s x.2.val * mono A x.2.val)
  rw [expansion,expansion]
  calc
    _ = ∑ x, g x := by
      rw [Fintype.sum_prod_type]
      simp only [g,sum_mul,mul_sum]
      rw [sum_comm]
    _ = _ := by
      rw [← Fintype.sum_fiberwise merge g]
      apply sum_congr rfl
      intro C _
      rw [conv, sum_mul]
      apply sum_congr rfl
      intro x _
      have h : mono A C.val = mono A x.val.1.val * mono A x.val.2.val := by
        exact (congrArg (fun D => mono A (D : Table n (r+s)).val) x.property).symm.trans
          (mono_merge x.val A)
      rw [h]
      dsimp [g]
      ring

theorem F_le_mul_of_coeff (A : Sq n ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (h : ∀ C : Table n (r+s), coeff (r+s) C.val ≤ conv r s C) :
    F (r+s) A ≤ F r A * F s A := by
  rw [expansion,expand_product]
  apply sum_le_sum
  intro C _
  exact mul_le_mul_of_nonneg_right (h C)
    (prod_nonneg fun _ _ => prod_nonneg fun _ _ => pow_nonneg (hA _ _) _)

end HKV
