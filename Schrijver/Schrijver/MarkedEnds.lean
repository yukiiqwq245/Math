import Schrijver.EdgeWeights
import Schrijver.PairSplit

/-! # Splitting off a marked endpoint in the incidence expansion -/
noncomputable section
namespace Schrijver.Network
open Real Finset Port
open scoped Classical

variable {V A : Type} [Fintype V] {g : A → V} {E T R J : Finset A}
  {c : V → ℕ} {i j u : V} {p : A → A} {b : A} {l z : ℕ}


def shift (r : V → ℕ) (i j u : V) := (r u + unitAt j u) - unitAt i u

omit [Fintype V] in
@[simp] theorem shift_id (r : V → ℕ) (i : V) : shift r i i = r := by
  funext u
  exact Nat.add_sub_cancel _ _

omit [Fintype V] in
theorem shift_occ {r : V → ℕ} (i j u : V) :
    shift (r + marks i u) i j = r + marks u j := by
  funext a
  simp only [shift,marks,Pi.add_apply]
  omega

theorem red_shift {r : V → ℕ} (hd : 2 ≤ c i) (hk : r i + 1 + unitAt j i ≤ c i) :
    ((c i:ℝ)-1)*wt c (r + marks i j) =
    ((r i:ℝ)+unitAt j i)*wt (reduce c i) (shift r i j) := by
  apply move_weight
  · intro u hu
    simp [marks,shift,unit_ne hu.symm]
  · simp only [Pi.add_apply,shift,marks,unit_same]
    have hh := red_mu hd (by omega : 1 ≤ r i + 1 + unitAt j i) hk
    rw [show r i+1+unitAt j i-2=r i+unitAt j i-1 by omega,Nat.cast_add,Nat.cast_add,
      Nat.cast_one,show (r i:ℝ)+1+unitAt j i-1=r i+unitAt j i by ring] at hh
    rwa [← Nat.add_assoc]

/- Count incidences in a selected set by marking a row entry. -/
omit [Fintype V] in
theorem mark_selected (g : A → V) (i : V) (E : Finset A) (p : A → A) (f : Finset A → ℝ) :
    (∑ T ∈ classes E p, (occ g T i:ℝ)*f T) =
      ∑ b ∈ atRow g E i, ∑ T ∈ (classes E p).filter (fun T => b ∈ T), f T := by
  simp_rw [sum_filter]
  rw [sum_comm (s:=atRow g E i)]
  refine sum_congr rfl fun T ht => ?_
  rw [← sum_filter]
  have hh : (atRow g E i).filter (fun b => b ∈ T) = atRow g T i := by
    ext b
    simp only [mem_filter,mem_row]
    have hf : b ∈ T → b ∈ E := fun h => (mem_classes.mp ht).1 h
    tauto
  rw [hh,sum_const,nsmul_eq_mul]
  rfl

omit [Fintype V] in
theorem mark_other (g : A → V) (i : V) (E : Finset A) (p : A → A) (f : Finset A → ℝ) :
    (∑ T ∈ classes E p, ((occ g E i:ℝ)-occ g T i)*f T) =
      ∑ b ∈ atRow g E i, ∑ T ∈ (classes E p).filter (fun T => b ∉ T), f T := by
  simp only [sub_mul,sum_sub_distrib,mark_selected]
  rw [← mul_sum,sub_eq_iff_eq_add]
  rw [← sum_add_distrib]
  rw [show (occ g E i:ℝ) * (∑ T ∈ classes E p, f T) =
    ∑ _ ∈ atRow g E i, ∑ T ∈ classes E p, f T by rw [sum_const,nsmul_eq_mul]; rfl]
  refine sum_congr rfl fun a _ => ?_
  rw [add_comm,sum_filter_add_sum_filter_not]

end Schrijver.Network
