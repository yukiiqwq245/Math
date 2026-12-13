import Schrijver.SpecialMass
import Schrijver.Kernel

/-! # A free terminal at the unique full neighbour -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}
variable {j : V} {m : Sys V} {r : ℕ} {x : ℝ}

structure Special (G : SimpleGraph V) (S : Finset V) (v j : V) (r : ℕ) : Prop where
  member : j ∈ near G S v
  val : q G S v j = 1
  positive : 1 ≤ r
  others : ∀ i ∈ (near G S v).erase j, q G S v i = r

def rho (r : ℕ) : ℝ := 1/(r:ℝ) - (1/(r:ℝ))^2/2

theorem rho_nn (hr : 1 ≤ r) : 0 ≤ rho r := by
  have h : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hp : (0:ℝ) < r := by linarith
  unfold rho
  field_simp
  linarith

namespace Special
variable (h : Special G S v j r)
include h

theorem mass_limit (hm : m ∈ systems G) {t : ℝ} (ht : 0 ≤ t) :
    Patterns.mass (feasible G S v m) (values G S v t) ≤
      (1+rho r*t^2)*∏ i ∈ (near G S v).erase j, cap G S v i (m i) t := by
  have hh : t/r ≤ t := div_le_self ht (by exact_mod_cast h.positive)
  have hu : ∀ a ∈ live G S v m, a.1 = j → ∀ b ∈ live G S v m, b.1 = j → a = b := by
    rintro ⟨i,a⟩ ha hi ⟨k,b⟩ hb hk
    change i = j at hi
    change k = j at hk
    subst i k
    have hh : (free G S v j).card = 1 := h.val
    exact Prod.ext rfl (card_le_one.mp hh.le _
      (mem_slots.mp (live_sub _ _ _ _ ha)).2 _ (mem_slots.mp (live_sub _ _ _ _ hb)).2)
  have ha (a) (_ : a ∈ live G S v m) (hi : a.1 = j) : values G S v t a = t := by
    rw [values,hi,h.val,Nat.cast_one,div_one]
  have hb (a) (ha : a ∈ live G S v m) (hi : a.1 ≠ j) : values G S v t a = t/r := by
    have h1 : a.1 ∈ near G S v := (mem_slots.mp (live_sub _ _ _ _ ha)).1
    rw [values,h.others _ (mem_erase.mpr ⟨hi,h1⟩)]
  have hw : ∀ a ∈ live G S v m, 0 ≤ values G S v t a := by
    intro a _
    unfold values
    positivity
  refine (Patterns.singleton_bound (valid hm S v) (fun _ hx => feasible_live hm hx)
    hw hu ha hb (by positivity) hh).trans_eq ?_
  rw [show 1+t*(t/(r:ℝ))-(t/r)^2/2 = 1+rho r*t^2 by rw [rho]; ring]
  congr 1
  have hs : (near G S v).erase j ⊆ univ.erase j :=
    erase_subset_erase j (subset_univ _)
  rw [← prod_subset hs (fun i hi hn => no_loc
    (fun hh => hn (mem_erase.mpr ⟨(mem_erase.mp hi).1,hh⟩)) m (values G S v t))]
  exact prod_congr rfl fun i hi => loc_live (mem_erase.mp hi).2 m t

end Special

end Schrijver.Loop
