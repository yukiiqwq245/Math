import HKV28.Endpoints

open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

/-! Switching two images of one permutation preserves a witness walk
when neither changed port is used. The second port can then be recovered. -/
namespace Path
variable {E S : Type} [DecidableEq E] [DecidableEq S] (π : Wiring E S)
    (p : Port E S) (y : S)

def exchange : Wiring E S :=
  fun e => if e = p.1 then (Equiv.swap p.2 y).trans (π e) else π e

@[simp] lemma exchange_twice : exchange (exchange π p y) p y = π := by
  funext e
  ext x
  by_cases he : e = p.1 <;> simp [exchange,he]

lemma exchange_other (e : E) (s : S)
    (hx : p ≠ (e,s)) (hy : (p.1,y) ≠ (e,s)) :
    exchange π p y e s = π e s := by
  by_cases he : e = p.1
  · subst e
    have ha : s ≠ p.2 := fun h => hx (by rw [h])
    have hb : s ≠ y := fun h => hy (by rw [h])
    simp [exchange,Equiv.swap_apply_of_ne_of_ne ha hb]
  · simp [exchange,he]

lemma exchange_step (s : S) (a : Letter E)
    (hx : p ≠ port π s a) (hy : (p.1,y) ≠ port π s a) :
    step (exchange π p y) s a = step π s a := by
  rcases a with ⟨e,b⟩
  cases b
  · rw [step_f,step_f,Equiv.symm_apply_eq]
    rw [exchange_other π p y e _ hx hy,Equiv.apply_symm_apply]
  · exact exchange_other π p y _ _ hx hy

lemma exchange_walk (s : S) (w : Word E)
    (hx : p ∉ used π s w) (hy : (p.1,y) ∉ used π s w) :
    walk (exchange π p y) s w = walk π s w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    simp only [used_cons,mem_insert,not_or] at hx hy
    rw [walk_cons,walk_cons,exchange_step π p y s a hx.1 hy.1]
    exact ih _ hx.2 hy.2

def witness (w : Word E) := walk π p.2 w = π p.1 p.2 ∧ p ∉ used π p.2 w

def recover (w : Word E) := (π p.1).symm (walk π p.2 w)

lemma exchange_recover (w : Word E) (hx : witness π p w)
    (hy : (p.1,y) ∉ used π p.2 w) : recover (exchange π p y) p w = y := by
  rw [recover,exchange_walk π p y p.2 w hx.2 hy,hx.1,Equiv.symm_apply_eq]
  simp [exchange]

lemma exchange_fit {A : Type} (G : Net E A) (a : S → A)
    (hf : G.Fit π a) (ha : a y = a p.2) : G.Fit (exchange π p y) a := by
  intro e s
  unfold exchange
  split
  · rw [Equiv.trans_apply,hf]
    by_cases hx : s = p.2
    · simp [hx,ha]
    by_cases hy : s = y
    · simp [hy,ha]
    rw [Equiv.swap_apply_of_ne_of_ne hx hy]
  · exact hf _ _

end Path
end HKV
