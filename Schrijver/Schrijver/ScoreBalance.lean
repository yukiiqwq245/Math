import Schrijver.PairMass

/-! # Balancing two scores at vertices with the same neighbours -/
noncomputable section
namespace Schrijver.Transfer
open Real Finset
open scoped Classical

open Loop Rows

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
  {X Y : Row V} {P : Duo V} {a b : ℕ} {r : V → ℕ}

omit [Fintype V] in
theorem link_exchange (hx : x ∈ right P) :
    Link G u v P ↔ Link G u v (spread P x) := by
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
  by_cases hu : u = x
  · subst u; simp [Link,spread,h2,h1]
  · simp [Link,spread,hu]

omit [Fintype V] in
theorem debt_exchange (S : Finset V) (hx : x ∈ right P) (i : V) :
    debt S P i = debt S (spread P x) i := by
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
  by_cases he : i = x
  · subst i; simp [debt,spread,h1,h2,add_comm]
  · simp [debt,spread,he]

theorem weight_exchange (G : SimpleGraph V) (u v : V) (r : V → ℕ) (a b : ℕ) :
    Exchange (nbr G v) a b (weight G u v r) := by
  intro P _ x hx
  have he : completes G u v r P = completes G u v r (spread P x) := by
    ext Y
    simp only [mem_completes,link_exchange hx,debt_exchange _ hx]
  rw [weight,weight,he]

theorem weight_nn (G : SimpleGraph V) (u v : V) (r : V → ℕ) (P : Duo V) :
    0 ≤ weight G u v r P := Nat.cast_nonneg _

theorem Twins.balance (h : Twins G u v) {s : V → ℕ} (hu : r u = a+1) (hv : r v = b)
    (hu' : s u = a) (hv' : s v = b+1) (hab : b ≤ a)
    (ho : ∀ i, others u v i → r i = s i) : count G r ≤ count G s := by
  rw [h.split r,h.split s,weight_off (G:=G) ho,hu,hv,hu',hv']
  exact spread_le hab (weight_exchange _ _ _ _ _ _) (weight_nn _ _ _ _)

end Schrijver.Transfer
