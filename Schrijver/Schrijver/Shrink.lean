import Schrijver.TwinSet
import Schrijver.PartialQ

/-! # Removing any subset of vertices with equal closed neighbourhoods -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}
variable {U : Finset V}

theorem near_diff (h : i ∉ U) : near G (S \ U) i = near G S i \ U := by
  ext j
  simp [h]
  tauto

theorem size_diff (hf : Full G S i) (hs : U ⊆ near G S i) :
    size G (S \ U) i = deg G i - U.card := by
  rw [size,near_diff (fun hi => self_not_near _ _ _ (hs hi)),card_sdiff_of_subset hs]
  exact congrArg (fun k => k-U.card) hf

namespace TwinSet
variable (h : TwinSet G S B W d)
include h

theorem after (hu : U ⊆ B) (hv : v ∈ B \ U) :
    near G (S \ U) v = (B \ U).erase v ∪ W := by
  obtain ⟨hb,hn⟩ := mem_sdiff.mp hv
  rw [near_diff hn,h.split_near hb]
  ext i
  simp only [mem_sdiff,mem_union,mem_erase]
  have hx : i ∈ W → i ∉ U := fun hi hj => h.not_mem hi (hu hj)
  tauto

theorem changes (hu : U ⊆ B) (hv : v ∈ B \ U) :
    size G (S \ U) v = d - U.card := by
  obtain ⟨hb,hn⟩ := mem_sdiff.mp hv
  rw [← h.toBlock.deg_eq hb]
  apply size_diff (h.full _ hb)
  intro i hi
  exact h.toBlock.near_clique hb (hu hi) (fun e => hn (e.symm ▸ hi))

theorem changes_row (he : EvenDegrees G) (hu : U ⊆ B) (hi : i ∈ W) :
    size G (S \ U) i = deg G i - U.card := by
  apply size_diff (h.capacities he hi).1
  exact fun j hj => near_sym.mp (h.row_near (hu hj) hi)

theorem first_bound (he : EvenDegrees G) (hp : Above G p) (hv : v ∈ B) :
    -alpha d + (∑ i ∈ W, (beta (deg G i) - beta d)) ≤ gain G p S v := by
  have hl := full_subset he hp (h.toBlock.sub hv) (h.full _ hv) (N:=W)
    (fun _ hi => h.row_near hv hi) (fun i hi _ => h.toBlock.clean hv i hi)
  have hs := all_full_cost he (h.full _ hv) (fun i hi => (h.toBlock.clean hv i hi).1)
  rw [h.toBlock.deg_eq hv] at hl hs
  have eq (i) (hi : i ∈ W) : coeff G S i - beta d = beta (deg G i) - beta d := by
    rw [coeff_full (h.capacities he hi).1]
  rw [sum_congr rfl eq] at hl
  linarith only [hl,hs]

end TwinSet

end Schrijver.Loop
