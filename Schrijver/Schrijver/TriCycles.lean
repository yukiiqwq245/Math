import Schrijver.TwoHit

/-! # Counting cyclic triples without enumerating regular tournaments -/
noncomputable section
namespace Schrijver.Triangle
open Real Finset
open scoped Classical

variable {V : Type} [Fintype V] {a b c i j : V} {d : ℕ}

def cyc (p : Tour V) (a b c : V) := hit p a b * hit p b c * hit p c a
def cycles (a b c : V) := ∑ p : Tour V, cyc p a b c

theorem split (p : Tour V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cyc p a b c + cyc p a c b + hit p a b*hit p a c +
      hit p b a*hit p b c + hit p c a*hit p c b = 1 := by
  unfold cyc
  rw [show hit p b a = 1-hit p a b by linarith only [comp p hab],
    show hit p a c = 1-hit p c a by linarith only [comp p hac],
    show hit p c b = 1-hit p b c by linarith only [comp p hbc]]
  ring

theorem cyclic_count (hn : Fintype.card V = d+1) (hd : 1 ≤ d)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    4*((d:ℝ)-1)*(cycles a b c + cycles a c b) =
      ((d:ℝ)+2)*tournament (Fintype.card V) := by
  have h := sum_congr (s₁:=(univ : Finset (Tour V))) rfl (fun p _ => split p hab hac hbc)
  simp only [sum_add_distrib,total] at h
  change cycles a b c + cycles a c b + pair a b c + pair b a c + pair c a b =
    tournament (Fintype.card V) at h
  linarith only [congrArg (fun t => 4*((d:ℝ)-1)*t) h,
    pair_count hn hd hab hac hbc,pair_count hn hd hab.symm hbc hac,
    pair_count hn hd hac.symm hbc.symm hab]

end Schrijver.Triangle
