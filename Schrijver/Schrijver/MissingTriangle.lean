import Schrijver.Frame

/-! # An exact count for a complete graph with a triangle removed -/
noncomputable section
namespace Schrijver.Triangle
open Real Finset
open scoped Classical

variable {V : Type} [Fintype V] {a b c i j : V} {d : ℕ}

variable {H : SimpleGraph V} {W : Finset V}

theorem Missing.exact_count (h : Missing H W) (ht : W.card = 3)
    (hn : Fintype.card V = d+1) (hd : 1 ≤ d) :
    8*((d:ℝ)-1)*epsilon H = ((d:ℝ)+2)*tournament (d+1) := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp ht
  have h' : Missing H {a,c,b} := by
    rwa [show ({a,c,b} : Finset V) = {a,b,c} by ext; simp [or_comm]]
  have hh := cyclic_count hn hd hab hac hbc
  rw [cycles_removed h hab hac hbc,cycles_removed h' hac hab hbc.symm,hn] at hh
  linarith only [hh]

theorem Missing.degrees (h : Missing H W) (ht : W.card = 3)
    (hn : Fintype.card V = d+1) (i : V) : deg H i = if i ∈ W then d-2 else d := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp ht
  have hh := add_deg H i
  rw [tri_degree h hab hac hbc,deg_complete,hn] at hh
  by_cases hi : i ∈ ({a,b,c} : Finset V) <;> simp only [hi,if_true,if_false] at hh ⊢ <;> omega

end Schrijver.Triangle
