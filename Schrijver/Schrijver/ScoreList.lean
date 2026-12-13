import Schrijver.Scores
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Score lists and deletion without dependent data -/
noncomputable section
namespace Schrijver.Score
open Finset
open scoped Classical

def ways (l : List ℕ) := count l.get

theorem ofFn_count {n : ℕ} (s : Fin n → ℕ) :
    ways (List.ofFn s) = count s := by
  apply count_congr (finCongr (List.length_ofFn (f := s)))
  intro i
  simp [finCongr]
  rfl

theorem perm_equiv {l r : List ℕ} (h : List.Perm l r) :
    ∃ e : Fin l.length ≃ Fin r.length, ∀ i, l.get i = r.get (e i) := by
  induction h with
  | nil => exact ⟨Equiv.refl _,fun i => rfl⟩
  | cons a h ih =>
    obtain ⟨e,he⟩ := ih
    refine ⟨((finSuccEquiv _).trans e.optionCongr).trans (finSuccEquiv _).symm,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => simp
    | succ j => simpa using he j
  | swap a b l =>
    let f := (finSuccEquiv (l.length+1)).trans (finSuccEquiv l.length).optionCongr
    let g : Equiv.Perm (Option (Option (Fin l.length))) := Equiv.swap none (some none)
    refine ⟨(f.trans g).trans f.symm,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => simp [f,g,← Equiv.optionCongr_symm]
    | succ j =>
      cases j using Fin.cases with
      | zero =>
        simp only [f,g,Equiv.trans_apply,Equiv.symm_trans_apply,← Equiv.optionCongr_symm,
          finSuccEquiv_succ,finSuccEquiv_zero,Equiv.optionCongr_apply,Option.map_some,
          Equiv.swap_apply_right,Option.map_none,finSuccEquiv_symm_none]
        rfl
      | succ k => simp [f,g,← Equiv.optionCongr_symm,Equiv.swap_apply_def]
  | trans _ _ h i =>
    obtain ⟨e,he⟩ := h
    obtain ⟨f,hf⟩ := i
    exact ⟨e.trans f, fun x => (he x).trans (hf _)⟩

theorem perm_ways {l r : List ℕ} (h : List.Perm l r) : ways l = ways r := by
  obtain ⟨e,he⟩ := perm_equiv h
  exact count_congr e he

theorem regular_ways (k : ℕ) : ways (List.replicate (k+k+1) k) = tournament (k+k+1) := by
  have h : List.replicate (k+k+1) k = List.ofFn (fun _ : Fin (k+k+1) => k) := by
    simp [List.replicate_succ]
  rw [h,ofFn_count,regular k (Fintype.card_fin _)]

theorem ways_empty : ways [] = 1 := by
  let u : Realization ([] : List ℕ).get := ⟨fun _ => ∅,
    ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,fun i => Fin.elim0 i⟩
  rw [ways,count_card,Fintype.card_eq_one_iff]
  exact ⟨u, fun x => Subtype.ext (funext fun i => Fin.elim0 i)⟩

theorem ways_bad {l : List ℕ} {a : ℕ} (ha : a ∈ l) (hl : l.length ≤ a) : ways l = 0 := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp ha
  have _ : IsEmpty (Realization l.get) := ⟨fun u => by
    have h := card_le_univ (u.val i)
    have hs := card_le_card (u.property.1.sub i)
    rw [u.property.2,hi] at hs
    have ht := deg_lt (⊤ : SimpleGraph (Fin l.length)) i
    rw [deg,Fintype.card_fin] at ht
    omega⟩
  rw [ways,count_card,Fintype.card_eq_zero]

def prepend {α : Type} {n : ℕ} (a : α) (s : Fin n → α) : Fin (n+1) → α :=
  Fin.cons a s
@[simp] theorem prepend_zero {α : Type} {n : ℕ} (a : α) (s : Fin n → α) :
    prepend a s 0 = a := rfl
@[simp] theorem prepend_succ {α : Type} {n : ℕ} (a : α) (s : Fin n → α) (i : Fin n) :
    prepend a s i.succ = s i := by simp [prepend]
@[simp] theorem ofFn_prepend {α : Type} {n : ℕ} (a : α) (s : Fin n → α) :
    List.ofFn (prepend a s) = a :: List.ofFn s := by simp [List.ofFn_succ]

theorem wins_prepend {n : ℕ} (x : Bool) (b : Fin n → Bool) :
    wins (prepend x b) = (if x then 1 else 0) + wins b := by
  have hw {m : ℕ} (c : Fin m → Bool) : wins c = ∑ i, if c i then (1:ℕ) else 0 := by
    simp [wins,mark]
  rw [hw,hw,Fin.sum_univ_succ]
  cases x <;> simp

theorem allowed_prepend {n : ℕ} (a : ℕ) (s : Fin n → ℕ) (x : Bool) (b : Fin n → Bool) :
    allowed (prepend a s) (prepend x b) ↔ dropBit x ≤ a ∧ allowed s b := by
  simp [allowed,Fin.forall_fin_succ]

theorem lower_prepend {n : ℕ} (a : ℕ) (s : Fin n → ℕ) (x : Bool) (b : Fin n → Bool) :
    lower (prepend a s) (prepend x b) = prepend (a-dropBit x) (lower s b) := by
  funext i
  cases i using Fin.cases <;> simp [lower]

end Schrijver.Score
