import Schrijver.EndpointLoad
import Schrijver.Realize

/-! # Averaging the shuffled labels for each fixed set of positions -/
noncomputable section
namespace Schrijver.Cutset
open Real Finset Port Loop Exterior Subdivision
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S U R B W : Finset V}
  {X Y : Row V} {i j : V} {d : ℕ} {D K H T J : Finset (V × V)}
  {m : Sys V} {p q κ : V × V → V × V} {σ : Equiv.Perm (V × V)}

@[reducible] local instance assnDec : DecidableEq (V × V) := fun a b => Classical.propDecidable (a = b)

def allowance (G : SimpleGraph V) (B W : Finset V) (d : ℕ) :=
  exp (fullValue G (B ∪ W) + penalty G B W d)

def positions (G : SimpleGraph V) (U R : Finset V) :=
  targets Prod.fst (Subdivision.boundary G R) (profile (Subdivision.boundary G U))

theorem Division.pos (h : Division G U R) : 0 < (positions G U R).card :=
  card_pos.mpr ⟨_,h.swap.respects⟩

theorem one_assignment (h : DenseBlock G S B W d)
    (hr : Division G (B ∪ W) R) (he : EvenDegrees G) (hc : G.Preconnected)
    (hz : cutSize G B W ≠ 0) (hk : K ∈ positions G (B ∪ W) R) :
    (systems G).card * F G (B ∪ W ∪ R) ≤
      ∑ m ∈ systems G, ways G R m * (factor (Stable (endPair G R m) K) * allowance G B W d) := by
  obtain ⟨κ,hκ,rfl⟩ := realize hk
  let P := shuffles (Subdivision.boundary G (B ∪ W))
  have h0 : (0:ℝ) < P.card := by exact_mod_cast shuffle_pos (Subdivision.boundary G (B ∪ W))
  apply le_of_mul_le_mul_left _ h0
  rw [← nsmul_eq_mul,← sum_const,mul_sum]
  refine (sum_le_sum fun _ hσ => hr.zipped he (hκ.reverse hσ)).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun m hm => ?_
  have h1 := load_average h he hc hz (end_pair hm R) hκ.toInjection
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left h1 (zero_le_one.trans (ways_ge G R m))).trans_eq
    (by unfold allowance; change _ = (P.card:ℝ) * _; dsimp [P]; ring)

end Schrijver.Cutset
