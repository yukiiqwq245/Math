import Schrijver.FullDelete
import Schrijver.TwoSlots

/-! # The conditional two-terminal improvement at all open neighbours -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}

theorem blend_cost (he : EvenDegrees G) (hf : Full G S v)
    (ho : ∀ i ∈ opened G S v, q G S v i = 2 ∧ deg G i ≤ deg G v) :
    cost G S v + log (H (deg G v)) ≤
      log (mom one (blend (1/((deg G v:ℝ)-1))) (opened G S v).card) := by
  let b := blend (1/((deg G v:ℝ)-1))
  let g := fun i => if i ∈ opened G S v then b else rad (intensity G S v i)
  have h : H (deg G v)*F G S ≤ F G (S.erase v)*mean (integrand G S v g) := by
    apply kernel_bound he
    · intro i _
      unfold g
      split
      · exact blend_cont _
      · exact rad_cont _
    · intro Y hy i hi x hx
      unfold g
      split
      next hn => exact average_two hy hi (ho i hn).1 (ho i hn).2 hx
      next => exact average_amp hy hi hx
  apply (cost_le he h).trans_eq
  unfold mom
  congr 2
  funext x
  rw [integrand,show size G S v = deg G v from hf,Nat.sub_self,pow_zero,one]
  have hh (i : V) (hi : i ∈ near G S v) (hn : i ∉ opened G S v) : g i x = 1 := by
    simp only [g,if_neg hn,intensity_full he hi (opened_else hi hn),rad,one_mul,
      sin_sq_add_cos_sq,sqrt_one]
  rw [← prod_subset (opened_sub G S v) hh]
  rw [prod_congr (s₂:=opened G S v) (g:=fun _ => b x) rfl
    (fun i hi => by simp only [g,if_pos hi]),prod_const]
  
theorem two_cost (he : EvenDegrees G) (hf : Full G S v) (hd : 4 ≤ deg G v)
    (hn : (opened G S v).Nonempty)
    (ho : ∀ i ∈ opened G S v, q G S v i = 2 ∧ deg G i ≤ deg G v) :
    2*alpha (deg G v) + (opened G S v).card*(beta (deg G v) - smallR (deg G v)) <
      -(cost G S v + log (H (deg G v))) := by
  by_cases hc : (opened G S v).card = 1
  · rw [hc,Nat.cast_one]
    linarith only [(max_lt_iff.mp (pairs hd (he v)).1).2,single_cost he hf hc]
  · have hh := card_pos.mpr hn
    have hu : (opened G S v).card ≤ deg G v :=
      (card_le_card (opened_sub G S v)).trans_eq hf
    exact (all_double hd (he v) (by omega) hu).trans_le (neg_le_neg (blend_cost he hf ho))

end Schrijver.Loop
