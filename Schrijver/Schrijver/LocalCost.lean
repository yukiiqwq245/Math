import Schrijver.ExteriorCost

/-! # Equation (24) for every completion of a dense block -/
noncomputable section
namespace Schrijver.Exterior
open Real Finset Scalar Loop Network Subdivision
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
  {X Y : Row V} {i j v : V} {d l z E : ℕ} {J R : Finset (V × V)}
  {p : V × V → V × V}

open Port Subdivision.BlockEnd

def multiplicity (G : SimpleGraph V) (B W : Finset V) :=
  (exterior G B W).card

def penalty (G : SimpleGraph V) (B W : Finset V) (d : ℕ) :=
  ceiling d B.card (multiplicity G B W) (cutSize G B W)

def localMass (G : SimpleGraph V) (B W : Finset V) (p : V × V → V × V) :=
  attachedMass G (B ∪ W) (Subdivision.boundary G (B ∪ W)) p

def loopCount (G : SimpleGraph V) (B W : Finset V) (p : V × V → V × V) :=
  (loopEnds Prod.fst p (Subdivision.boundary G (B ∪ W))).card

namespace Block
variable (h : DenseBlock G S B W d)
include h

theorem params (he : EvenDegrees G) (hc : G.Preconnected) (hz : cutSize G B W ≠ 0) :
    Data d B.card (multiplicity G B W) (cutSize G B W) := by
  have h0 := h.large
  have h1 := ((h.open_or_closed he hc).resolve_left (fun hh => hz hh.1)).2.2.1
  exact ⟨by omega,h.toBlock.even he,h.core_size,h1,by have := h.few; have := h.cut_le; omega⟩

theorem term_lower (he : EvenDegrees G) :
    (log (d:ℝ)-153/100)*cutSize G B W/(d:ℝ)^2 ≤ ∑ i ∈ W, Q d B.card (deg G i) := by
  have hd := h.large
  have hb := h.core_size
  have hn := h.narrow
  have h1 := h.deficit_lower he hd (by omega)
  have hr : (20:ℝ) ≤ d := by exact_mod_cast hd
  have hz : 3*(W.card:ℝ) ≤ d := by exact_mod_cast hn
  have ha : 0 ≤ log (d:ℝ)-153/100 := by linarith only [(log_anchor hr).1]
  have h2 : log (d:ℝ)-153/100 ≤ linePhi d W.card := by
    rw [linePhi]
    exact le_add_of_nonneg_right (mul_nonneg (cc_bounds hr).1.le (by linarith))
  have hp : (0:ℝ) < d := by linarith
  rw [div_le_iff₀ (by positivity),mul_comm (∑ _ ∈ _, _),mul_comm]
  exact le_trans (mul_le_mul (by exact_mod_cast h.cut_le) h2 ha (by positivity)) h1

theorem loops_le (p : V × V → V × V) : loopCount G B W p ≤ cutSize G B W :=
  (card_le_card (filter_subset _ _)).trans_eq (cut_card h.toTwinSet)

theorem local_upper (he : EvenDegrees G) (hp : Pairs (Subdivision.boundary G (B ∪ W)) p) :
    log (localMass G B W p) ≤ fullValue G (B ∪ W) +
      (plain d B.card (multiplicity G B W) (cutSize G B W) +
       loopCount G B W p*gapFee B.card (multiplicity G B W)/2) := by
  have h1 := completed h.toTwinSet hp he
  rw [fee,totalRate_eq,cut_card h.toTwinSet] at h1
  rw [localMass,plain,loopCount,gapFee,multiplicity]
  linarith only [h1,term_lower h he]

end Block

end Schrijver.Exterior
