import Schrijver.TwoCost

/-! # A common neighbour of two full vertices has two free terminals -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}

def Clean (G : SimpleGraph V) (S : Finset V) (u : V) :=
  ∀ i ∈ near G S u, Full G S i ∧ deg G i ≤ deg G u

theorem near_same (hv : v ≠ u) (h : v ∉ near G S u) :
    near G (S.erase u) v = near G S v := by
  ext i
  by_cases hi : i = u
  · subst i
    exact iff_of_false (fun x => (mem_erase.mp (mem_near.mp x).2.1).1 rfl) (mt near_sym.mp h)
  · simp [hv,hi]

theorem full_drop (hf : Full G S i) (hi : i ∈ near G S u) :
    ¬Full G (S.erase u) i ∧ size G (S.erase u) i = deg G i - 1 := by
  have h := size_pos hi
  unfold Full at *
  rw [size_drop hi]
  omega

theorem opened_after (hv : v ≠ u) (h : v ∉ near G S u) (hc : Clean G S v) :
    opened G (S.erase u) v = near G S u ∩ near G S v := by
  ext i
  rw [mem_opened,near_same hv h,mem_inter]
  constructor
  · rintro ⟨hi,ho⟩
    refine ⟨?_,hi⟩
    by_contra hn
    have hi' : i ≠ u := by rintro rfl; exact h (near_sym.mp hi)
    exact ho ((size_same hi' hn).trans (hc i hi).1)
  · rintro ⟨hu',hi⟩
    exact ⟨hi,(full_drop (hc i hi).1 hu').1⟩

theorem coeff_after (he : EvenDegrees G) (hf : Full G S i) (hi : i ∈ near G S u) :
    coeff G (S.erase u) i = smallR (deg G i) := by
  have h := nontrivial_deg he hi
  rw [coeff_open (full_drop hf hi).1,(full_drop hf hi).2,r_step (by omega),
    Nat.sub_add_cancel (by omega)]

theorem after_cost (he : EvenDegrees G) (hv : v ≠ u) (h : v ∉ near G S u)
    (hf : Full G S v) (hd : 4 ≤ deg G v) (hc : Clean G S v)
    (hn : (near G S u ∩ near G S v).Nonempty) :
    2*alpha (deg G v) + (near G S u ∩ near G S v).card*(beta (deg G v) - smallR (deg G v)) <
      -(cost G (S.erase u) v + log (H (deg G v))) := by
  rw [← opened_after hv h hc] at hn ⊢
  apply two_cost he ((size_same hv h).trans hf) hd hn
  intro i hi
  rw [opened_after hv h hc,mem_inter] at hi
  refine ⟨?_,(hc i hi.2).2⟩
  have hh := q_size (show i ∈ near G (S.erase u) v from (near_same hv h).symm ▸ hi.2)
  have hh' := (full_drop (hc i hi.2).1 hi.1).2
  have h1 := nontrivial_deg he hi.1
  omega

end Schrijver.Loop
