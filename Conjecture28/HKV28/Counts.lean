import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open Finset Equiv
open scoped BigOperators

noncomputable section
namespace HKV

/-! Counting words with fixed histograms and compatible permutations. -/
variable {α β γ : Type} [DecidableEq γ]

def fiberIso (f : α → γ) (g : β → γ) :
    {e : α ≃ β // ∀ a, g (e a) = f a} ≃
      ((c : γ) → {a // f a = c} ≃ {b // g b = c}) where
  toFun e c := e.val.subtypeEquiv (p := fun a => f a = c)
    (q := fun b => g b = c) (by intro a; rw [e.property])
  invFun H := ⟨Equiv.ofFiberEquiv H, Equiv.ofFiberEquiv_map H⟩
  left_inv e := by
    apply Subtype.ext
    ext a
    rfl
  right_inv H := by
    funext c
    ext a
    rcases a with ⟨a, ha⟩
    subst c
    rfl

variable [Fintype α] [Fintype β] [Fintype γ]

def hist (f : α → γ) (c : γ) := Fintype.card {a // f a = c}

theorem hist_sum (f : α → γ) : ∑ c, hist f c = Fintype.card α := by
  simpa only [Fintype.card_sigma, hist] using
    Fintype.card_congr (Equiv.sigmaFiberEquiv f)

omit [Fintype γ] in
lemma hist_le (f : α → γ) (c : γ) : hist f c ≤ Fintype.card α :=
  Fintype.card_le_of_injective (fun a : {a // f a = c} => a.val) Subtype.val_injective

omit [Fintype γ] in
theorem hist_equiv (f : α → γ) (g : β → γ) (e : α ≃ β)
    (h : ∀ a, g (e a) = f a) : hist f = hist g := by
  funext c
  exact Fintype.card_congr ((fiberIso f g) ⟨e,h⟩ c)

variable [DecidableEq α] [DecidableEq β]

theorem count_maps (f : α → γ) (g : β → γ) :
    Fintype.card {e : α ≃ β // ∀ a, g (e a) = f a} =
      if hist f = hist g then ∏ c, (hist f c).factorial else 0 := by
  classical
  split
  next h =>
    rw [Fintype.card_congr (fiberIso f g), Fintype.card_pi]
    apply prod_congr rfl
    intro c _
    exact Fintype.card_equiv (Fintype.equivOfCardEq (congrFun h c))
  next h =>
    exact Fintype.card_eq_zero_iff.mpr ⟨fun e => h (hist_equiv f g e.val e.property)⟩

theorem hist_exists (A : Type) [Fintype A] (h : γ → ℕ)
    (hA : ∑ c, h c = Fintype.card A) : ∃ g : A → γ, hist g = h := by
  classical
  have hs : Fintype.card (Σ i, Fin (h i)) = Fintype.card A := by
    simpa using hA
  let e := Fintype.equivOfCardEq hs
  refine ⟨fun a => (e.symm a).1, ?_⟩
  rw [hist_equiv _ (fun x : Σ i, Fin (h i) => x.1) e.symm (by intro; rfl)]
  funext c
  let v : {x : Σ i, Fin (h i) // x.1 = c} ≃ Fin (h c) :=
    { toFun := fun x => x.property ▸ x.val.2
      invFun := fun j => ⟨⟨c,j⟩,rfl⟩
      left_inv := by
        rintro ⟨⟨i,j⟩,hi⟩
        change i = c at hi
        subst i
        rfl
      right_inv := by intro j; rfl }
  exact (Fintype.card_congr v).trans (Fintype.card_fin _)

theorem word_count (A : Type) [Fintype A] [DecidableEq A] (h : γ → ℕ)
    (hA : ∑ c, h c = Fintype.card A) :
    Fintype.card {f : A → γ // hist f = h} * ∏ c, (h c).factorial =
      (Fintype.card A).factorial := by
  classical
  obtain ⟨g,hg⟩ := hist_exists A h hA
  have hb : ∀ f : A → γ, Fintype.card {e : Perm A // g ∘ e = f} =
      if hist f = h then ∏ c, (h c).factorial else 0 := by
    intro f
    let iso := Equiv.subtypeEquivRight (α := Perm A)
      (p := fun e => g ∘ e = f) (q := fun e => ∀ a, g (e a) = f a)
      (fun _ => funext_iff)
    rw [Fintype.card_congr iso, count_maps, hg]
    split
    next h' => rw [h']
    · rfl
  have u := Fintype.sum_fiberwise (fun e : Perm A => g ∘ e) (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hb, Fintype.card_perm] at u
  rw [← u]
  simp only [← Finset.sum_filter, sum_const, nsmul_eq_mul, Fintype.card_subtype, Nat.cast_id]

theorem cardinal_match (p q : α → Prop) [DecidablePred p] [DecidablePred q] :
    Fintype.card {e : Equiv.Perm α // ∀ a, p a ↔ q (e a)} =
      if Fintype.card {a // p a} = Fintype.card {a // q a}
      then (Fintype.card {a // p a}).factorial *
           (Fintype.card α - Fintype.card {a // p a}).factorial else 0 := by
  classical
  let f := fun a => decide (p a)
  let g := fun a => decide (q a)
  let e := Equiv.subtypeEquivRight (α := Perm α)
    (p := fun e => ∀ a, p a ↔ q (e a)) (q := fun e => ∀ a, g (e a) = f a)
    (by intro e; simp only [f,g]; simp [eq_comm])
  rw [Fintype.card_congr e, count_maps]
  have a1 : hist f true = Fintype.card {a // p a} :=
    Fintype.card_congr (Equiv.subtypeEquivRight (by intro; simp [f]))
  have b1 : hist g true = Fintype.card {a // q a} :=
    Fintype.card_congr (Equiv.subtypeEquivRight (by intro; simp [g]))
  have a2 := hist_sum f
  have b2 := hist_sum g
  simp only [Fintype.sum_bool, a1, b1] at a2 b2
  have a0 : hist f false = Fintype.card α - Fintype.card {a // p a} := by omega
  have eqv : hist f = hist g ↔ Fintype.card {a // p a} = Fintype.card {a // q a} := by
    constructor
    · intro h; rw [← a1, ← b1, h]
    · intro h; funext x; cases x <;> omega
  simp only [eqv, Fintype.prod_bool, a0, a1]
