import Schrijver.CoreRatio
import Schrijver.Prices

/-! # Monotone charges on the surviving vertices -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Transfer Scalar

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S B W T : Finset V}
  {i j u v : V} {X Y Z D : Row V} {d m c : ℕ}


variable {p : ℕ → ℝ}

theorem term_mono {a b : ℕ} (he : Even d) (hp : potential d ≤ p d)
    (hs : a ≤ b) (hd : b ≤ d) : term p d a ≤ term p d b := by
  induction b,hs using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    refine (ih (by omega)).trans ?_
    have hh := charge_le hp (show 1 ≤ b+1 by omega) hd
    have hn : 0 ≤ charge d (b+1) := by
      rw [charge]
      split
      · have hb : 2 ≤ d := by obtain ⟨k,hk⟩ := he; omega
        exact (Scalar.sign hb he).2.le
      · exact Open.step_nn (by omega) (by exact_mod_cast (by omega : b+1 ≤ d-1))
    rw [Nat.add_sub_cancel] at hh
    exact sub_nonneg.mp (hn.trans hh)

theorem full_group (he : EvenDegrees G) (hp : Above G p) (hs : T ⊆ S)
    (hf : ∀ i ∈ T, Full G S i) :
    ∑ i ∈ T, p (deg G i) ≤ budget G p S - budget G p (S \ T) := by
  rw [le_sub_iff_add_le',budget,budget,← sum_sdiff hs]
  have hq : ∀ i ∈ T, term p (deg G i) (size G S i) = p (deg G i) :=
    fun i hi => if_pos (show size G S i = deg G i from hf i hi)
  rw [sum_congr rfl hq]
  apply add_le_add_left
  apply sum_le_sum
  intro i _
  apply term_mono (he i) (hp i) _ (size_le G S i)
  apply card_le_card
  intro j hj
  obtain ⟨hi,hj,e⟩ := mem_near.mp hj
  exact mem_near.mpr ⟨(mem_sdiff.mp hi).1,(mem_sdiff.mp hj).1,e⟩

namespace TwinSet
variable (h : TwinSet G S B W d)
include h

theorem core_budget (he : EvenDegrees G) (hp : Above G p) :
    B.card * p d + (∑ i ∈ W, p (deg G i)) ≤
      budget G p S - budget G p (S \ (B ∪ W)) := by
  have hh := full_group he hp h.within (fun _ hi => h.all_full he hi)
  rwa [sum_union h.sep,sum_congr rfl (fun _ hi => congrArg p (h.toBlock.deg_eq hi)),
    sum_const,nsmul_eq_mul] at hh

end TwinSet

end Schrijver.Loop
