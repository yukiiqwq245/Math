import Schrijver.EdgeEnds

/-! # Exact recurrences for the two colours -/
noncomputable section
namespace Schrijver.Network
open Real Finset Port
open scoped Classical

variable {V A : Type} [Fintype V] {g : A → V} {E T R J : Finset A}
  {c : V → ℕ} {i j u : V} {p : A → A} {b : A} {l z : ℕ}


theorem red_mu {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) (hu : k ≤ d) :
    ((d:ℝ)-1)*mu d k = ((k:ℝ)-1)*mu (d-2) (k-2) := by
  obtain ⟨m,rfl⟩ : ∃ m, d = m+2 := ⟨d-2,by omega⟩
  rcases k with _|(_|n)
  · omega
  · simp [mu]
  rw [show n+1+1=n+2 by rfl,mu,mu,Nat.add_sub_cancel,Nat.add_sub_cancel,
    show m+2-(n+2)=m-n by omega,count_step m,count_step n]
  push_cast
  rw [show (m:ℝ)+2-1=m+1 by ring,show (n:ℝ)+2-1=n+1 by ring,div_eq_mul_inv,mul_inv_rev]
  field_simp

theorem blue_mu {d k : ℕ} (hd : 2 ≤ d) (hk : k < d) :
    ((d:ℝ)-1)*mu d k = ((d:ℝ)-1-k)*mu (d-2) k := by
  have he (a b : ℕ) (h : b ≤ a) : mu a b = mu a (a-b) := by
    rw [mu,mu,Nat.sub_sub_self h,mul_comm]
  rw [he _ _ hk.le,red_mu hd (by omega) (by omega)]
  by_cases hu : k ≤ d-2
  · rw [he (d-2) k hu,show d-k-2=d-2-k by omega,Nat.cast_sub hk.le]
    ring
  · have h : (k:ℝ)+1 = d := by exact_mod_cast (by omega : k+1=d)
    rw [show d-k=1 by omega,Nat.cast_one]
    rw [show (d:ℝ)-1-k=0 by linarith]
    ring

theorem move_weight {r r' : V → ℕ} {a b : ℝ} (h : ∀ u, u ≠ i → r u = r' u)
    (he : a * mu (c i) (r i) = b * mu (c i-2) (r' i)) :
    a * wt c r = b * wt (reduce c i) r' := by
  rw [wt,wt,← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ _ (mem_univ i),← mul_assoc,
    ← mul_assoc,show reduce c i i = c i-2 by simp [reduce],he]
  congr 1
  exact prod_congr rfl fun u hu => by
    have hne := (mem_erase.mp hu).1
    simp only [reduce,h u hne,unit_ne hne.symm,mul_zero,Nat.sub_zero]

theorem blue_weight {r : V → ℕ} (hd : 2 ≤ c i) (hk : r i < c i) :
    ((c i:ℝ)-1)*wt c r = ((c i:ℝ)-1-r i)*wt (reduce c i) r :=
  move_weight (fun _ _ => rfl) (blue_mu hd hk)

end Schrijver.Network
