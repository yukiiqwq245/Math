import Schrijver.LiftMove

/-! # The bound for one completed block before averaging -/
noncomputable section
namespace Schrijver.Subdivision
open Real Finset Port Loop Network Sum
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
  {X Y : Row V} {i j v : V} {d l z : ℕ} {J R : Finset (V × V)} {b : V × V}
  {p : V × V → V × V}


variable {Y' : Row (Node V)}

open Scalar
def fee (G : SimpleGraph V) (B W : Finset V) (p : V × V → V × V) :=
  totalRate Prod.fst p (boundary G (B ∪ W)) B.card (exterior G B W).card

def fullValue (G : SimpleGraph V) (U : Finset V) := ∑ i ∈ U, potential (deg G i)

namespace BlockEnd
variable (h : TwinSet G S B W d)
include h

theorem after (hp : Pairs (boundary G (B ∪ W)) p) (he : EvenDegrees G) :
    log (F (graph G (B ∪ W) hp) (extSet W (boundary G (B ∪ W)))) ≤
      fee G B W p + ∑ i ∈ W, term potential (deg G i)
        (size G W i+occ Prod.fst (boundary G (B ∪ W)) i) := by
  have hf := boundary_frame G (B ∪ W)
  have hr : W ⊆ B ∪ W := subset_union_right
  have hh := attached_bound he hp (card_pos.mpr h.members) (hf.lower_sub hr)
    (fun _ hb => meets h hb) (fun _ hi => (capacity h hi).le) (fun _ hi => width h hi)
  rw [← hf.suppress hp he hr (fun _ hb => meets h hb)] at hh
  have ht := log_le_log (F_pos (hf.even hp he) _) hh
  rw [log_mul (exp_pos _).ne' (F_pos he _).ne',log_exp] at ht
  exact ht.trans (add_le_add le_rfl (comparison h he))

theorem completed (hp : Pairs (boundary G (B ∪ W)) p) (he : EvenDegrees G) :
    log (attachedMass G (B ∪ W) (boundary G (B ∪ W)) p) ≤
      fullValue G (B ∪ W) + alpha d - (∑ i ∈ W, Q d B.card (deg G i)) + fee G B W p := by
  have hf := boundary_frame G (B ∪ W)
  have hh := drop_old h hp he
  rw [slack,slack,hf.full_budget hp,hf.active_budget hp subset_union_right
    (fun _ hb => meets h hb)] at hh
  rw [← hf.suppress hp he le_rfl hf.live,fullValue]
  linarith only [hh,after h hp he]

theorem completed_pos (hp : Pairs (boundary G (B ∪ W)) p) (he : EvenDegrees G) :
    0 < attachedMass G (B ∪ W) (boundary G (B ∪ W)) p := by
  have hf := boundary_frame G (B ∪ W)
  have := h.total
  rw [← hf.suppress hp he le_rfl hf.live]
  exact F_pos (hf.even hp he) _

end BlockEnd

end Schrijver.Subdivision
