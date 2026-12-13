import Schrijver.Choices
import Schrijver.Expansion

/-! # Averaging the location of each distinguished end -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S B : Finset V} {v : V}
  {T : Finset (V × V)} {Y : Row V}

theorem attach_card (hy : Allowed G (S.erase v) Y) (ht : T ∈ terms G S v) (i : V) :
    (attached Y T i).card = (Y i).card + if i ∈ groups T then 1 else 0 := by
  have hd : Disjoint (Y i) (rows T i) := by
    apply disjoint_left.mpr
    intro j hj ht'
    exact disjoint_left.mp (fresh hy (mem_terms.mp ht).1) (mem_bits.mpr hj) (mem_rows.mp ht')
  rw [attached,card_union_of_disjoint hd,(mem_terms.mp ht).2.row_card]

theorem replace_weight (he : EvenDegrees G) (hy : Allowed G (S.erase v) Y)
    (ht : T ∈ terms G S v) :
    weight G (extend v (groups T) Y) = mu (deg G v) T.card * weight G (attached Y T) := by
  have hg := groups_sub (mem_terms.mp ht).1
  have hv : v ∉ groups T := fun h => self_not_near G S v (hg h)
  have hz : (attached Y T v).card = 0 := by
    rw [attach_card hy ht,hy.vacant,card_empty,if_neg hv]
  unfold weight
  rw [← mul_prod_erase _ _ (mem_univ v),← mul_prod_erase _ (fun i =>
    mu (deg G i) (attached Y T i).card) (mem_univ v),hz,mu_zero (he v),one_mul]
  have hx : (extend v (groups T) Y v).card = T.card := by
    simp [extend,(mem_terms.mp ht).2.card_eq]
  rw [hx]
  congr 1
  refine prod_congr rfl (fun i hi => ?_)
  rw [attach_card hy ht,extend,if_neg (mem_erase.mp hi).1]
  split
  · rw [card_insert_of_notMem (hy.avoids i)]
  · rw [Nat.add_zero]

def factorT (G : SimpleGraph V) (S : Finset V) (v : V) (T : Finset (V × V)) :=
  mu (deg G v) T.card * ∏ i ∈ groups T, 1/(q G S v i : ℝ)

theorem replace_star (he : EvenDegrees G) (hy : Allowed G (S.erase v) Y) :
    ∑ B ∈ (near G S v).powerset, weight G (extend v B Y) =
    ∑ T ∈ terms G S v, factorT G S v T * weight G (attached Y T) := by
  have hm (T : Finset (V × V)) (ht : T ∈ terms G S v) :
      groups T ∈ (near G S v).powerset := mem_powerset.mpr (groups_sub (mem_terms.mp ht).1)
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro B hb
  have hB := mem_powerset.mp hb
  have hw (T : Finset (V × V)) (ht : T ∈ (terms G S v).filter (fun T => groups T = B)) :
      factorT G S v T * weight G (attached Y T) =
        weight G (extend v B Y) * ∏ i ∈ B, 1/(q G S v i:ℝ) := by
    obtain ⟨ht1,rfl⟩ := mem_filter.mp ht
    rw [factorT,replace_weight he hy ht1]
    ring
  have hp : 0 < ∏ i ∈ B, (q G S v i:ℝ) :=
    prod_pos fun _ hi => by exact_mod_cast q_pos (hB hi)
  rw [sum_congr rfl hw,sum_const,choices_total hB,nsmul_eq_mul,Nat.cast_prod,
    prod_div_distrib,prod_const_one]
  field_simp

end Schrijver.Loop
