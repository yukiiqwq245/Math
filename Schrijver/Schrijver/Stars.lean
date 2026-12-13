import Schrijver.Transport

/-! # Relabelling the out-neighbours of a regular tournament -/
noncomputable section
namespace Schrijver.Triangle
open Real Finset
open scoped Classical

variable {V : Type} [Fintype V] {a b c i j : V} {d : ℕ}

abbrev Tour (V : Type) [Fintype V] := EO (⊤ : SimpleGraph V)
def hit (p : Tour V) (a b : V) : ℝ := if b ∈ p.val a then 1 else 0
def first (a b : V) := ∑ p : Tour V, hit p a b
def pair (a b c : V) := ∑ p : Tour V, hit p a b * hit p a c

theorem total (V : Type) [Fintype V] :
    (∑ _ : Tour V, (1:ℝ)) = tournament (Fintype.card V) := by
  rw [← complete_eq V,epsilon_card,sum_const,card_univ,nsmul_eq_mul,mul_one]

theorem comp (p : Tour V) (hab : a ≠ b) : hit p a b + hit p b a = 1 := by
  have h := p.property.1.reverse ((SimpleGraph.top_adj a b).mpr hab)
  by_cases ha : a ∈ p.val b
  · simp [hit,ha,h]
  · simp [hit,ha,h]

theorem self (p : Tour V) (a : V) : hit p a a = 0 := by
  have hn : a ∉ p.val a := fun hi => (p.property.1.adj hi).ne rfl
  simp [hit,hn]

def move (f : V ≃ V) : Tour V → Tour V :=
  (ofEquiv f (H:=(⊤ : SimpleGraph V)) (G:=(⊤ : SimpleGraph V))
    (fun i j => by simp [SimpleGraph.top_adj])).restrict

theorem bij (f : V ≃ V) : Function.Bijective (move f) := by
  have h : Function.Injective (move f) :=
    (ofEquiv f (H:=(⊤ : SimpleGraph V)) (G:=(⊤ : SimpleGraph V))
      (fun i j => by simp [SimpleGraph.top_adj])).injective f.surjective
  exact (Finite.injective_iff_bijective).mp h

theorem move_hit (f : V ≃ V) (p : Tour V) (a b : V) :
    hit (move f p) a b = hit p (f a) (f b) := by
  simp only [hit,move,Inclusion.mem_restrict,ofEquiv]

theorem first_half (hab : a ≠ b) : 2*first a b = tournament (Fintype.card V) := by
  have he : first a b = first b a := by
    unfold first
    rw [← Equiv.sum_comp (Equiv.ofBijective _ (bij (Equiv.swap a b))) (fun p => hit p a b)]
    simp [move_hit]
  have h := sum_congr (s₁:=(univ : Finset (Tour V))) rfl (fun p _ => comp p hab)
  rw [sum_add_distrib,total] at h
  change first a b + first b a = _ at h
  linarith only [h,he]

theorem pair_same (hac : a ≠ c) (hbc : b ≠ c) (hai : a ≠ i) (hbi : b ≠ i) :
    pair a b c = pair a b i := by
  unfold pair
  rw [← Equiv.sum_comp (Equiv.ofBijective _ (bij (Equiv.swap c i))) (fun p => hit p a b * hit p a c)]
  simp [move_hit,Equiv.swap_apply_of_ne_of_ne hac hai,Equiv.swap_apply_of_ne_of_ne hbc hbi]

end Schrijver.Triangle
