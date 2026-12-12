import HKV28.Counts
import Mathlib.Data.Finset.Union

open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

/-! Words in the permutations and their inverses. No freeness assumption is made. -/
abbrev Letter (E : Type) := E × Bool
abbrev Word (E : Type) := List (Letter E)

namespace Path

variable {E S T : Type} (π : E → Perm S) (σ : E → Perm T)

def invL (a : Letter E) : Letter E := (a.1,!a.2)
def step (x : S) (a : Letter E) : S :=
  if a.2 then π a.1 x else (π a.1).symm x

def port (x : S) (a : Letter E) : E × S :=
    if a.2 then (a.1,x) else (a.1,(π a.1).symm x)

def walk (x : S) : Word E → S
  | [] => x
  | a :: w => walk (step π x a) w

def rev : Word E → Word E
  | [] => []
  | a :: w => rev w ++ [invL a]

@[simp] lemma step_t (x : S) (e : E) : step π x (e,true) = π e x := rfl
@[simp] lemma step_f (x : S) (e : E) : step π x (e,false) = (π e).symm x := rfl
@[simp] lemma port_t (x : S) (e : E) : port π x (e,true) = (e,x) := rfl
@[simp] lemma port_f (x : S) (e : E) : port π x (e,false) = (e,(π e).symm x) := rfl
@[simp] lemma walk_nil (x : S) : walk π x [] = x := rfl
@[simp] lemma walk_cons (x : S) (a : Letter E) (w : Word E) :
    walk π x (a :: w) = walk π (step π x a) w := rfl
@[simp] lemma walk_one (x : S) (a : Letter E) : walk π x [a] = step π x a := rfl

@[simp] lemma step_back (x : S) (a : Letter E) : step π (step π x a) (invL a) = x := by
  rcases a with ⟨e,b⟩; cases b <;> simp [invL]

@[simp] lemma port_back (x : S) (a : Letter E) :
    port π (step π x a) (invL a) = port π x a := by
  rcases a with ⟨e,b⟩; cases b <;> simp [invL]

@[simp] lemma walk_append (x : S) (v w : Word E) :
    walk π x (v ++ w) = walk π (walk π x v) w := by
  induction v generalizing x with
  | nil => rfl
  | cons a v ih => simp [ih]

@[simp] lemma rev_append (v w : Word E) : rev (v++w) = rev w ++ rev v := by
  induction v <;> simp_all [rev]

@[simp] lemma rev_rev (w : Word E) : rev (rev w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rcases a with ⟨e,b⟩
    simp [rev,ih,invL]

@[simp] lemma length_rev (w : Word E) : (rev w).length = w.length := by
  induction w <;> simp_all [rev]

@[simp] lemma walk_rev (x : S) (w : Word E) : walk π (walk π x w) (rev w) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => simp [rev,ih]

lemma walk_injective (w : Word E) : Function.Injective (fun x => walk π x w) := by
  intro x y h
  exact (Function.LeftInverse.injective (f:=fun x => walk π x w)
    (g:=fun x => walk π x (rev w)) (fun x => walk_rev π x w)) h

lemma walk_back (x y : S) (w : Word E) :
    walk π x (rev w) = y ↔ x = walk π y w := by
  constructor
  · intro h
    rw [← h]
    simpa only [rev_rev] using (walk_rev π x (rev w)).symm
  · rintro rfl
    exact walk_rev _ _ _

lemma port_alternatives (x y : S) (a b : Letter E) (h : port π x a = port π y b) :
    (x = y ∧ a = b) ∨ (x = step π y b ∧ a = invL b) := by
  rcases a with ⟨e,u⟩
  rcases b with ⟨f,v⟩
  have ha : e = f := by cases u <;> cases v <;> exact (Prod.mk.inj h).1
  subst f
  cases u <;> cases v <;> simp [invL] at *
  · exact h
  · exact (π e).symm_apply_eq.mp h
  · exact h
  · exact h

variable [DecidableEq E] [DecidableEq S]

def used (x : S) : Word E → Finset (E × S)
  | [] => ∅
  | a::w => insert (port π x a) (used (step π x a) w)

@[simp] lemma used_nil (x : S) : used π x [] = ∅ := rfl
@[simp] lemma used_cons (x : S) (a : Letter E) (w : Word E) :
    used π x (a::w) = insert (port π x a) (used π (step π x a) w) := rfl
@[simp] lemma used_one (x : S) (a : Letter E) : used π x [a] = {port π x a} := by simp

lemma used_size (x : S) (w : Word E) : (used π x w).card ≤ w.length := by
  induction w generalizing x with
  | nil => simp
  | cons a w ih =>
    rw [used_cons,List.length_cons]
    exact (card_insert_le _ _).trans (Nat.add_le_add_right (ih _) _)

@[simp] lemma used_append (x : S) (v w : Word E) :
    used π x (v++w) = used π x v ∪ used π (walk π x v) w := by
  induction v generalizing x with
  | nil => simp
  | cons a v ih => simp [ih]

@[simp] lemma used_rev (x : S) (w : Word E) :
    used π (walk π x w) (rev w) = used π x w := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    simp [rev,ih,union_comm]

lemma used_decompose (x : S) (w : Word E) (p : E × S)
    (hp : p ∈ used π x w) :
    ∃ u a v, w = u ++ a :: v ∧ port π (walk π x u) a = p := by
  induction w generalizing x with
  | nil => simp at hp
  | cons b w ih =>
    rw [used_cons,mem_insert] at hp
    rcases hp with h|h
    · exact ⟨[],b,w,rfl,h.symm⟩
    · obtain ⟨u,a,v,hv,he⟩ := ih _ h
      exact ⟨b::u,a,v,by simp [hv],he⟩

/-- The source of the port can reach its target in at most L steps without that port. -/
def Bad (L : ℕ) (p : E × S) :=
  ∃ w : Word E, w.length ≤ L ∧ walk π p.2 w = π p.1 p.2 ∧ p ∉ used π p.2 w

lemma reuse_first (x : S) (a : Letter E) (w : Word E) {L : ℕ}
    (hw : w.length ≤ L) (hx : walk π (step π x a) w = x)
    (h : ¬Bad π L (port π x a)) : port π x a ∈ used π (step π x a) w := by
  by_contra! hn
  apply h
  rcases a with ⟨e,b⟩
  cases b
  · refine ⟨w,hw,?_,hn⟩
    change walk π ((π e).symm x) w = π e ((π e).symm x)
    rw [Equiv.apply_symm_apply]
    exact hx
  · change walk π (π e x) w = x at hx
    refine ⟨rev w,by simpa using hw,?_,?_⟩
    · exact (walk_back π x (π e x) w).mpr hx.symm
    · change (e,x) ∉ used π x (rev w)
      have he := used_rev π (π e x) w
      rw [hx] at he
      rw [he]; exact hn

theorem transport {L N : ℕ} (x : S) (w : Word E) (hw : w.length ≤ N) (hN : N ≤ L)
    (hx : walk π x w = x) (h : ∀ p ∈ used π x w, ¬ Bad π L p) (y : T) :
    walk σ y w = y := by
  induction N generalizing x w y with
  | zero =>
    have h0 : w = [] := List.length_eq_zero_iff.mp (by omega)
    rw [h0,walk_nil]
  | succ N ih =>
   cases w with
   | nil => rfl
   | cons a w =>
    have hp := reuse_first π x a w (L:=L) (by simp at hw; omega) hx
      (h _ (mem_insert_self _ _))
    obtain ⟨u,b,v,rfl,he⟩ := used_decompose π (step π x a) w (port π x a) hp
    simp only [List.length_cons,List.length_append] at hw
    rcases port_alternatives π _ _ _ _ he with ⟨hu,hab⟩|⟨hu,hab⟩
    · subst b
      simp only [walk_cons,walk_append,hu] at hx
      simp only [used_cons,used_append,hu,mem_union,mem_insert] at h
      have h1 : walk σ y (a::u) = y :=
        ih x (a::u) (by simp; omega) (by omega) hu (by simp only [used_cons,mem_insert]; grind) y
      have h2 : walk σ y (a::v) = y :=
        ih x (a::v) (by simp; omega) (by omega) hx (by simp only [used_cons,mem_insert]; grind) y
      rw [walk_cons] at h1 h2
      rw [walk_cons,walk_append,h1,walk_cons,h2]
    · subst b
      simp only [walk_cons,walk_append,hu,step_back] at hx
      simp only [used_cons,used_append,hu,port_back,step_back,mem_union,mem_insert] at h
      have h1 : walk σ (step σ y a) u = step σ y a :=
        ih (step π x a) u (by omega) (by omega) hu (by grind) _
      have h2 : walk σ y v = y := ih x v (by omega) (by omega) hx (by grind) y
      rw [walk_cons,walk_append,h1,walk_cons,step_back,h2]

end Path
end HKV
