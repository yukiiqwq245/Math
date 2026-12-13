import Schrijver.OpenSums

/-! # The first direction of the ordinary-degree reduction -/
noncomputable section
namespace Schrijver.Open

theorem cost_small {D z m : ℝ} (hm : 1 ≤ m) (hd : m+1 ≤ D) (hz : 0 ≤ z)
    (hu : z ≤ Z D (m+1)) :
    (m+1)*m*(cost D (m+1) z-cost D m z) ≤
      arg D (m+1) / (2*(1-arg D (m+1))) * row D (m+1) := by
  let t := (m+1)*z/D
  let v := m*z/D
  let x := arg D (m+1)
  have hp : 0 < D := by linarith
  have hm0 : 0 < m := by linarith
  have h1 : 1 ≤ m+1 := by linarith
  have ht : 0 ≤ t := by unfold t; positivity
  have hv : v ≤ t := by unfold v t; gcongr; linarith
  have htx : t ≤ x := by unfold t x arg; gcongr
  have hx : x < 1 := arg_lt h1 hd
  have ht' := htx.trans_lt hx
  have hi : 0 < 1-t := by linarith
  have hj : 0 < 1-x := by linarith
  have hc : (m+1)*(t-v) = t := by unfold t v; ring
  have h2 := mul_le_mul_of_nonneg_left (tangent ht' (hv.trans_lt ht')) (by linarith : 0 ≤ m+1)
  rw [← mul_div_assoc,hc] at h2
  have h3 := (div_le_iff₀ (by linarith : 0 < 2-t)).mp (lower ht ht')
  have h4 : t/(1-t)-2*G t ≤ t/(1-t)*G t := by
    rw [sub_le_iff_le_add]
    field_simp
    linarith
  have h5 : t/(1-t)*G t ≤ x/(1-x)*G x := by
    apply mul_le_mul _ (inc htx hx) (nn ht ht') (div_nonneg (ht.trans htx) hj.le)
    have h0 : 0 ≤ x := ht.trans htx
    gcongr
  have he : (m+1)*m*(cost D (m+1) z-cost D m z) = m*G t-(m+1)*G v := by
    change (m+1)*m*(G t/(m+1)-G v/m) = _
    field_simp
  rw [he,row]
  change _ ≤ x/(2*(1-x))*G x
  rw [show x/(2*(1-x)) = x/(1-x)/2 by field_simp]
  linarith only [h2,h4,h5]

theorem rational_small {m q : ℝ} (hm : 1 ≤ m) (hq : 2 ≤ q) :
    (m+2)*m/(2*((m+1)*q-m)) ≤ m - 2*(m-1)*q/(3*(q+1)) := by
  have hp : 0 < q := by linarith
  have hv : 0 < (m+1)*q-m := by nlinarith
  field_simp
  rw [← sub_nonneg]
  obtain ⟨a,ha,rfl⟩ := le_iff_exists_nonneg_add.mp hm
  obtain ⟨b,hb,rfl⟩ := le_iff_exists_nonneg_add.mp hq
  ring_nf
  positivity

theorem scaled_small {D m : ℝ} (hm : 1 ≤ m) (hd : m+1 ≤ D) :
    (m+2)*(arg D (m+1)/(2*(1-arg D (m+1)))) ≤
      m-2*(m-1)*(D+2-(m+1))/(3*(D+2-(m+1)+1)) := by
  let q := D+2-(m+1)
  let x := arg D (m+1)
  have hp : 0 < m := by linarith
  have hv : 0 < D := by linarith
  have hq : 2 ≤ q := by unfold q; linarith
  have hq' : 0 < q := by linarith
  have hx : x < 1 := arg_lt (by linarith) hd
  have h0 : 0 < (m+1)*q-m := by nlinarith
  have hr : x*((m+1)*q) ≤ m := by
    unfold x
    rw [arg_eq,add_sub_cancel_right]
    change ((m+1)*m/(D^2*q))*((m+1)*q) ≤ m
    field_simp
    nlinarith
  refine le_trans ?_ (rational_small hm hq)
  rw [← mul_div_assoc,div_le_div_iff₀ (by linarith : 0 < 2*(1-x)) (by positivity)]
  change (m+2)*x*(2*((m+1)*q-m)) ≤ (m+2)*m*(2*(1-x))
  linarith only [mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ m+2)]

theorem down {D z : ℝ} {m : ℕ} (hm : 1 ≤ (m:ℝ)) (hd : (m:ℝ)+1 ≤ D)
    (hz : 0 ≤ z) (hu : z ≤ Z D (m+1)) :
    excess D (m+1) z ≤ excess D m z := by
  have hp : 0 < (m:ℝ) := by linarith
  have h1 := mul_le_mul_of_nonneg_left (cost_small hm hd hz hu) (by positivity : 0 ≤ (m:ℝ)+2)
  have h2 := mul_le_mul_of_nonneg_right (scaled_small hm hd) (row_nn (by simp) hd)
  have h3 := small_row hm hd
  rw [excess,excess,avg,avg,tot_add]
  push_cast
  have h4 : ((m:ℝ)+1)*m*((m:ℝ)+2)*(cost D (m+1) z-cost D m z) ≤
      (m:ℝ)*row D (m+1)-2*tot D m := by
    have hs : (m:ℝ)-2*((m:ℝ)-1)*(D+2-(m+1))/(3*(D+2-(m+1)+1)) =
        (m:ℝ)-2*(((m:ℝ)-1)*(D+2-(m+1))/(3*(D+2-(m+1)+1))) := by ring
    rw [hs] at h2
    linarith only [h1,h2,h3]
  rw [show (m:ℝ)+1+1 = (m:ℝ)+2 by ring]
  field_simp
  linarith only [h4]

end Schrijver.Open
