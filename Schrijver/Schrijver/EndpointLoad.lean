import Schrijver.Positions

/-! # Bounding the partition function by conditional local masses -/
noncomputable section
namespace Schrijver.Cutset
open Real Finset Port Loop Exterior Subdivision
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S U R B W : Finset V}
  {X Y : Row V} {i j : V} {d : ℕ} {D K H T J : Finset (V × V)}
  {m : Sys V} {p q κ : V × V → V × V} {σ : Equiv.Perm (V × V)}

@[reducible] local instance denDec : DecidableEq (V × V) := fun a b => Classical.propDecidable (a = b)

def endPair (G : SimpleGraph V) (R : Finset V) (m : Sys V) : V × V → V × V :=
  if hm : m ∈ systems G then Classical.choose (pins (S:=R) hm) else id

theorem end_pair (hm : m ∈ systems G) (R : Finset V) :
    Pairs (Subdivision.boundary G R) (endPair G R m) := by
  rw [endPair,dif_pos hm]
  exact (Classical.choose_spec (pins (S:=R) hm)).1

theorem fibre_endpoint (hm : m ∈ systems G) (hd : D ⊆ Subdivision.boundary G R) (w : ℝ) (hw : 0 ≤ w) :
    w * (fibre G R m D).card ≤
      ways G R m * (if Stable (endPair G R m) D then w else 0) := by
  split
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (fibre_le hd) hw
  · rename_i h
    have hh : fibre G R m D = ∅ := by
      rw [endPair,dif_pos hm] at h
      apply eq_empty_of_forall_notMem
      intro X hx
      obtain ⟨hx,h1⟩ := fibre_mem.mp hx
      apply h
      apply (Classical.choose_spec (pins (S:=R) hm)).2 D
      refine ⟨hd,X,hx,?_⟩
      convert! h1 using 1
      ext x
      simp
    rw [hh,card_empty,Nat.cast_zero,mul_zero,mul_zero]

theorem Division.zipped (h : Division G U R) (he : EvenDegrees G)
    (hk : Places (Subdivision.boundary G U) (Subdivision.boundary G R) κ) :
    (systems G).card * F G (U ∪ R) ≤
      ∑ m ∈ systems G, ways G R m * loadMass G U (endPair G R m) κ := by
  refine (mul_le_mul_of_nonneg_left (h.place he hk) (Nat.cast_nonneg _)).trans ?_
  rw [mul_sum]
  simp only [loadMass,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_le_sum
  intro D hD
  have hd := hk.toInjection.on_subset (mem_powerset.mp hD)
  rw [mul_left_comm,response_eq he hd,mul_sum]
  exact sum_le_sum fun _ hm => fibre_endpoint hm hd _ (response_nn _ _ _)

end Schrijver.Cutset
