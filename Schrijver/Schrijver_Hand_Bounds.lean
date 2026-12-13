import Schrijver.OriginalMove
import Schrijver.ExteriorMove
import Schrijver.GlobalPrices
import Schrijver.Threshold
import Schrijver.TwoRates
import Schrijver.OrderedPairs
import Lean

/-! # An alternative proof with the simplified estimates

This optional supplement follows Sections 6, 7, 8 and 12 of the English manuscript.
It reuses the project's basic lemmas and assembles its own proof of Theorem 1.
Run with 'lake env lean Schrijver_Hand_Bounds.lean' after 'lake build Schrijver'.
-/

/-! ### A shorter terminal comparison for Section 12

After removal of one triple the two elementary inequalities N-E ≥ 2g
and N-2g ≥ 9/2 imply that the total bill is at most one half.
Here N is the remaining order, E the missing degree of one vertex,
and g the original upper bound on the number of missing edges.
-/
noncomputable section
namespace Schrijver.Hand.Short
open Real Finset Circular
open scoped Classical

set_option maxHeartbeats 1000000
variable {N E F : ℝ} {g b d : ℕ}
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S W : Finset V} {o : V}

theorem vertex_bill (hn : 18 ≤ N) (hg : 6 ≤ F) (hs : 3*F ≤ N+2)
    (he : 0 ≤ E) (hu : E+2 ≤ F) :
    bill N E (N-F) ≤ E/(4*F) := by
  have hp : 0 < N := by linarith
  have hf : 0 < F := by linarith
  have hl : 0 < N-F := by linarith
  have hd : 2*F ≤ N-E := by linarith
  have hd' : 0 < N-E := by linarith
  have hc : surcharge (N-E) E (N-F) ≤ 9/8 := by
    have ht : E/(2*(N-F)) ≤ 1/4 := by field_simp; linarith
    unfold surcharge
    refine le_trans (b:=((3:ℝ)/4+1/4)*(1+1/12)) ?_ (by norm_num)
    gcongr
    linarith
  have hx := Deletion.trapezoid ((one_le_div hd').mpr (by linarith : N-E ≤ N))
  rw [log_div hp.ne' hd'.ne'] at hx
  have hy : 0 ≤ (N-F)*(N-E-2*F) + F*(N-2*F-9/2) :=
    add_nonneg (mul_nonneg hl.le (by linarith)) (mul_nonneg hf.le (by linarith))
  have hh : 0 ≤ 1/(N-E)-1/N :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hd' (by linarith))
  rw [bill]
  refine le_trans (add_le_add (div_le_div_of_nonneg_right hx (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_right hc hh)) ?_
  field_simp
  linarith only [mul_nonneg he hy]

omit [Fintype V] in
theorem half_bill (h : Sparse G S W g) (hn : 18 ≤ S.card) (hg : 6 ≤ g)
    (hs : 3*g ≤ S.card+2) :
    graphBill G S ((S.card:ℝ)-g) ≤ 1/2 := by
  have hf : 6 ≤ (g:ℝ) := by exact_mod_cast hg
  have hp : 0 < (g:ℝ) := by linarith
  have hm (i) (hi : i ∈ S) : bill S.card (gaps G S i) ((S.card:ℝ)-g) ≤
      (gaps G S i:ℝ)/(4*g) :=
    vertex_bill (by exact_mod_cast hn) hf (by exact_mod_cast hs)
      (Nat.cast_nonneg _) (by exact_mod_cast h.single i hi)
  have ht : (∑ i ∈ S, (gaps G S i:ℝ)) ≤ 2*g := by exact_mod_cast h.total
  refine (sum_le_sum hm).trans ?_
  rw [← sum_div,div_le_iff₀ (by positivity)]
  linarith only [ht]

theorem common_arc (h : Sparse G S W g) (hn : 18 ≤ S.card)
    (hg : 6 ≤ g) (hs : 3*g ≤ S.card+2) (ho : o ∈ S) (hw : o ∉ W) :
    J G S o ≤ scale S.card * (5/3) := by
  have hm : (g:ℝ) < S.card := by exact_mod_cast (by omega : g < S.card)
  have he := J_confined h.confined (sub_pos.mpr hm)
    (sub_le_sub_left (Nat.cast_le.mpr h.small) _) ho hw
  have ht : exp (graphBill G S ((S.card:ℝ)-g)) ≤ 5/3 :=
    (exp_le_exp.mpr (half_bill h hn hg hs)).trans (by
      linarith only [Exterior.linear_exp (by norm_num : (0:ℝ) ≤ 1/2) le_rfl])
  rw [mul_comm (scale _)]
  exact he.trans (mul_le_mul ht (J_upper ho) (J_nonneg _ _ _) (by norm_num))

theorem two_triangle_rates (hd : 20 ≤ d) (he : Even d) (hg : g = d/3) (hb : b+g = d) :
    ((b:ℝ)+g+1)^2 * stepCost b g (21/5) * (5/3 + stepCost (b-3) g (15/4)*2^g) ≤ 4/3 := by
  obtain ⟨r,hr⟩ := he
  by_cases hh : 16 ≤ b
  · have h1 : ((b:ℝ)+g+1)^2 * stepCost b g (21/5) ≤ 2/5 := by
      rw [show stepCost b g (21/5) = 20/21 * stepCost b g 4 by unfold stepCost; ring]
      linarith only [step_early hh (by omega : 2*g ≤ b)]
    have h2 := step_late (by omega : 13 ≤ b-3) (by omega : 2*g ≤ b-3+3)
    refine (mul_le_mul h1 (add_le_add (le_refl ((5:ℝ)/3)) h2) ?_ (by norm_num)).trans
      (by norm_num)
    have := cost_nn (by omega : 0 < b-3) (by norm_num : (0:ℝ) < 15/4) g
    positivity
  have h0 : d = 20 ∨ d = 22 := by
    have hx : d < 24 := by omega
    omega
  rcases h0 with h0|h0
  · rw [show b = 14 by omega,show g = 6 by omega]
    norm_num [stepCost,weightSum,unitCost]
  · rw [show b = 15 by omega,show g = 7 by omega]
    norm_num [stepCost,weightSum,unitCost]

theorem after_three (h : Sparse G S W g)
    (hd : 20 ≤ d) (he : Even d) (hg : g = d/3) (hb : b+g = d)
    (hn : S.card + 3 = d+1) :
    I G S ≤ scale S.card * (5/3 + stepCost (b-3) g (15/4)*2^g) := by
  obtain ⟨u,hu⟩ := he
  obtain ⟨o,ho,hw⟩ := h.exists_outer (by omega)
  have hh := common_arc h (by omega) (by omega) (by omega) ho hw
  have hl : 18 ≤ (S.card:ℝ) := by exact_mod_cast (by omega : 18 ≤ S.card)
  have ht := h.outer_step (b:=b-3) (q:=15/4) (A:=(2:ℝ)^g)
    ho hw (by omega) (by omega) (by omega) (by positivity) (by norm_num) (by linarith)
    (by
      intro U hU hN
      exact (h.smaller hU).cover_I (by omega) (by omega) (by omega))
  rw [mul_add]
  exact (I_estimate G S o).trans (add_le_add hh ht)

/-- The normalized complementary integral is at most 4/(3n²). -/
theorem outside (hd : 20 ≤ d) (he : Even d) (hn : S.card = d+1) (ho : o ∈ S)
    (hw : o ∉ W) (h : Sparse G S W (d/3)) :
    costOutside G S o ≤ scale S.card * ((4/3)/(S.card:ℝ)^2) := by
  let g := d/3
  let b := d-g
  have hb : b+g = d := by unfold b g; omega
  have h1 : 0 < b-3 := by unfold b g; omega
  have h2 : 6 ≤ g := by unfold g; omega
  have hp := cost_nn h1 (by norm_num : (0:ℝ) < 15/4) g
  have hl : 21 ≤ (S.card:ℝ) := by exact_mod_cast (by omega : 21 ≤ S.card)
  have hh := h.outer_step (b:=b) (q:=21/5) (A:=5/3+stepCost (b-3) g (15/4)*2^g)
    ho hw h2 (by omega) (by omega) (by positivity) (by norm_num) (by linarith)
    (by
      intro U hU hN
      exact after_three (h.smaller hU) hd he rfl hb (by omega))
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (scale_pos _).le)
  have ht := two_triangle_rates hd he rfl hb
  have hx : (S.card:ℝ) = (b:ℝ)+g+1 := by rw [hn,← hb]; push_cast; rfl
  have hpos : 0 < (S.card:ℝ) := by linarith
  rw [le_div_iff₀ (pow_pos hpos _),hx,mul_comm,← mul_assoc]
  exact ht


/-! ### Section 8. A quarter per missing degree

For deficit two the term (u-1)(a-u/2) pays at least (u-1)/4.
The effective surcharge is at most 5/6. Deficits four and above
only need the trivial bound of one on the surcharge. -/
open Loop Scalar
variable {L : ℝ}

theorem quarter (hn : 21 ≤ N) (hl : 2*N ≤ 3*L) (hm : 15 ≤ L)
    (he : E = 2 ∨ 4 ≤ E) (hc : 9*E ≤ 2*(N-1)) :
    1/4 + taxGap N/E ≤
      N/(N-E)*(log N-51/40-(N/(N-E)-1)/2 - surcharge (N-E) E L) := by
  have hp : 0 < N := by linarith
  have hq : 0 < L := by linarith
  have hd : 16 ≤ N-E := by linarith
  have hz : 0 < N-E := by linarith
  have hx := log21_simple hn
  have he' : 0 ≤ E := by rcases he with h|h <;> linarith
  have hu : 1 ≤ N/(N-E) := (one_le_div hz).mpr (by linarith)
  rcases he with he|he
  · subst E
    have hv : N/(N-2) ≤ 21/19 := by field_simp; linarith
    have hs : surcharge (N-2) 2 L - (N/(N-2)-1)/4 ≤ 5/6 := by
      have h1 : 1/4+1/L ≤ 1/4+1/15 := by gcongr
      have h2 : 3/4+1/L ≤ 3/4+1/15 := by gcongr
      have h3 : (1/4+1/L)/(N-2) ≤ (1/4+1/15)/19 := by gcongr; linarith
      rw [surcharge]
      have hf : (3/4+2/(2*L))*(1+1/(N-2)) - (N/(N-2)-1)/4 =
          3/4+1/L+(1/4+1/L)/(N-2) := by field_simp; ring
      linarith only [hf,h2,h3]
    have ha : 1/4 ≤ log N-51/40-surcharge (N-2) 2 L-N/(N-2)/2 := by
      linarith only [hx,hv,hs]
    unfold taxGap
    linarith only [hx,hs,mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu)]
  · have hv : N/(N-E) ≤ 9/7 := by field_simp; linarith
    have hs : surcharge (N-E) E L ≤ 1 := by
      have h1 : E/(2*L) ≤ 1/6 := by field_simp; linarith
      unfold surcharge
      refine le_trans (b:=((3:ℝ)/4+1/6)*(1+1/16)) ?_ (by norm_num)
      gcongr
    have ha : 0 ≤ log N-51/40-surcharge (N-E) E L-N/(N-E)/2 := by
      linarith only [hx,hv,hs]
    have ht := div_le_div_of_nonneg_left (tax_pos hn).le (by norm_num : (0:ℝ) < 4) he
    unfold taxGap at ht ⊢
    linarith only [ht,hx,hs,mul_nonneg (sub_nonneg.mpr hu) ha]

theorem quarter_bill (hn : 21 ≤ N) (hl : 2*N ≤ 3*L) (hm : 15 ≤ L)
    (he : E = 2 ∨ 4 ≤ E) (hc : 9*E ≤ 2*(N-1)) :
    bill N E L + (1/4*E + taxGap N)/N^2 ≤
      Profile.barFun (N-E) - Profile.barFun N := by
  have hp : 0 < N := by linarith
  have he' : 0 < E := by rcases he with h|h <;> linarith
  have hd : 0 < N-E := by linarith
  have hh := mul_le_mul_of_nonneg_left (quarter hn hl hm he hc)
    (show 0 ≤ E/N^2 by positivity)
  rw [← mul_assoc,show E/N^2*(N/(N-E)) = 1/(N-E)-1/N by field_simp;ring,
    show E/N^2*(1/4+taxGap N/E) = (1/4*E+taxGap N)/N^2 by field_simp] at hh
  have hpos := mul_nonneg (show 0 ≤ 1/(4*N) by positivity)
    (sub_nonneg.mpr (one_div_le_one_div_of_le hd (show N-E ≤ N by linarith)))
  rw [bill]
  linarith only [hpos,hh,price_slope hd (by linarith : N-E ≤ N)]

theorem degree_quarter {b : ℕ} (hd : 20 ≤ d) (he : Even d) (hb : b ≤ d)
    (hh : Even b) (hc : 9*(d-b) ≤ 2*d) (hl : 2*((d:ℝ)+1) ≤ 3*L) (hm : 15 ≤ L) :
    bill ((d:ℝ)+1) (d-b:ℕ) L + 1/4*(d-b:ℕ)/((d:ℝ)+1)^2 ≤ logProb b - logProb d := by
  by_cases hn : b = d
  · subst b
    simp [bill_zero]
  have hd' : 21 ≤ (d:ℝ)+1 := by exact_mod_cast (by omega : 21 ≤ d+1)
  have h2 : ((d-b:ℕ):ℝ) = 2 ∨ 4 ≤ ((d-b:ℕ):ℝ) := by
    obtain ⟨r,hr⟩ := he
    obtain ⟨s,hs⟩ := hh
    exact_mod_cast (by omega : d-b = 2 ∨ 4 ≤ d-b)
  have h3 : 9*((d-b:ℕ):ℝ) ≤ 2*(((d:ℝ)+1)-1) := by rw [add_sub_cancel_right]; exact_mod_cast hc
  have h4 := quarter_bill hd' hl hm h2 h3
  rw [show (d:ℝ)+1-(d-b:ℕ) = b+1 by rw [Nat.cast_sub hb]; ring,
    ← Profile.bar_large (by omega : 12 < b),← Profile.bar_large (by omega : 12 < d),
    add_div] at h4
  linarith only [h4,tax_clique hd he,regular_tournament_bound hh]

theorem quarter_log (he : EvenDegrees G) (hn : NarrowCase G d)
    (hl : 2*((d:ℝ)+1) ≤ 3*L) (hm : 15 ≤ L) :
    graphBill G univ L + (5/2)/((Fintype.card V:ℝ)^2) +
      log (signed (⊤ : SimpleGraph V)) ≤ priceSum G := by
  have ho := hn.order
  have h1 (i : V) : deg G i ≤ d := by have := deg_lt G i; omega
  have h2 := sum_le_sum (s:=univ) (fun i _ =>
    degree_quarter hn.large hn.even (h1 i) (he i) (hn.individual i) hl hm)
  rw [sum_add_distrib,← sum_div,← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at h2
  have h3 : (10:ℝ) ≤ ∑ i, ((d-deg G i:ℕ):ℝ) := by exact_mod_cast hn.ten
  have h4 : (5/2:ℝ)/((d:ℝ)+1)^2 ≤
      1/4*(∑ i, ((d-deg G i:ℕ):ℝ))/((d:ℝ)+1)^2 :=
    div_le_div_of_nonneg_right (by linarith only [h3]) (sq_nonneg _)
  rw [top_price hn.even ho,priceSum,graphBill,card_univ]
  simp only [gaps_all ho,ho,Nat.cast_add,Nat.cast_one] at h2 ⊢
  linarith only [h2,h4]

theorem absorb {A B P Y Z : ℝ} (hn : 0 < N) (hs : 0 < Z) (hp : 0 < P)
    (ha : 0 ≤ A) (hg : A + (5/2)/N^2 + log P ≤ B)
    (hf : Z * exp (allowance N) ≤ P)
    (hy : Y ≤ exp A * (P + Z*(1/(6*N^2))) + Z*((4/3)/N^2)) :
    Y < exp B := by
  have ht := exp_le_exp.mpr hg
  rw [exp_add,exp_add,exp_log hp] at ht
  have hh := mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left (add_one_lt_exp (by positivity : (5/2:ℝ)/N^2 ≠ 0)) (exp_pos A)) hp
  refine lt_of_le_of_lt hy (lt_of_le_of_lt ?_ (hh.trans_le ht))
  have he : 1 ≤ exp A := one_le_exp ha
  have h1 := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (allowance_lower hn) hs.le).trans hf) (exp_pos A).le
  field_simp
  linarith only [h1,mul_le_mul_of_nonneg_right he hs.le,hs]

theorem narrow (he : EvenDegrees G) (hn : NarrowCase G d) : (epsilon G:ℝ) < target G := by
  obtain ⟨o,ho⟩ := hn.universal
  have hm : o ∉ rare G d := by simp [rare,ho]
  have hs := narrow_sparse he hn
  have hd := hn.large
  have hr := hn.order
  have hc : (univ:Finset V).card = d+1 := by rw [card_univ,hr]
  have ht : 21 ≤ Fintype.card V := by omega
  have ht' : 21 ≤ (univ:Finset V).card := by omega
  have hh : EvenDegrees (⊤ : SimpleGraph V) := by
    intro i; rw [deg_complete,hr,Nat.add_sub_cancel]; exact hn.even
  let L : ℝ := (Fintype.card V:ℝ) - (rare G d).card
  have hl : 2*((d:ℝ)+1) ≤ 3*L := by
    have hsmall : 3*(rare G d).card ≤ d := by have := hs.small; omega
    have he' : 3*((rare G d).card:ℝ) ≤ d := by exact_mod_cast hsmall
    unfold L
    rw [hr,Nat.cast_add,Nat.cast_one]
    linarith
  have hp : 0 < L := by linarith [show (0:ℝ) ≤ d by positivity]
  have hJ := J_confined hs.confined hp (by rw [card_univ]) (mem_univ o) hm
  have hc' : 0 < ((univ:Finset V).card:ℝ) := Nat.cast_pos.mpr (by omega)
  have hfrac : (3:ℝ)/(100*((univ:Finset V).card:ℝ)^2) ≤ 1/(6*((univ:Finset V).card:ℝ)^2) := by
    field_simp
    norm_num
  have ha := (signed_estimate hh o).trans (add_le_add le_rfl
    ((outside_clique (mem_univ o) ht').trans (mul_le_mul_of_nonneg_left hfrac (Circular.scale_pos _).le)))
  have hb := (I_estimate G univ o).trans (add_le_add
    (hJ.trans (mul_le_mul_of_nonneg_left ha (exp_pos _).le))
    (outside hd hn.even hc (mem_univ o) hm hs))
  rw [card_univ] at hb
  have hn' : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr (by omega)
  have hm' : 15 ≤ L := by
    have h' : (rare G d).card + 15 ≤ Fintype.card V := by have := hs.small; omega
    exact le_sub_iff_add_le'.mpr (by exact_mod_cast h')
  exact signed_to_strict he ((signed_le_I G).trans_lt
    (absorb hn' (Circular.scale_pos _) (signed_pos hh) (graphBill_nn (by omega) hp)
      (quarter_log he hn hl hm') (signed_clique_lower hh ht) hb))


end Schrijver.Hand.Short
end

noncomputable section
namespace Schrijver.Hand
open Real Finset Scalar Loop Exterior
open scoped Classical

set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {S B W : Finset V} {p : ℕ → ℝ} {i v : V} {d t l z E : ℕ}

/-- The last increment in the hand argument, including degree eighteen. -/
theorem last_increment (hd : 18 ≤ d) :
    (d:ℝ)*smallR d < 3/8 - 1/(d:ℝ) := by
  have h : 18 ≤ (d:ℝ) := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) := by linarith
  have hT : 2/3 < openSum 18 := by
    have hh := Bound.lt (x:=Bound.exactQ (2/3)) (y:=T 18) (by decide +kernel)
    rw [T_eq] at hh
    simpa [Bound.exactQ] using hh
  have hv := hT.trans_le (Profile.T_mono (by norm_num) hd)
  have hr : 2/(3*(d:ℝ)) < openSum d/((d:ℝ)-1) := by
    rw [div_lt_div_iff₀ (by positivity) (by linarith)]
    linarith only [mul_lt_mul_of_pos_right hv hp]
  have hu : 35/100 - 2/(3*(d:ℝ)) < 3/8 - 1/(d:ℝ) := by
    field_simp
    linarith
  have h1 : 17/9 ≤ 2*((d:ℝ)-1)/d := (le_div_iff₀ hp).mpr (by linarith)
  have h2 : 2*((d:ℝ)-1)/d ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
  rw [Profile.r_formula (by omega : 2 ≤ d)]
  linarith only [hu,hr,(Profile.r_core h1 h2).2]

/-- The exact upper price needed for the five-group cutoff in Section 7. -/
theorem tenth (hd : 16 ≤ d) (he : Even d) : beta d < 1/10 := by
  refine (beta_mono (by norm_num : 2 ≤ 16) hd (by decide) he).trans_lt ?_
  have hh := Bound.lt (x:=bb 16) (y:=Bound.exactQ (1/10)) (by decide +kernel)
  rw [beta_cell ⟨by decide,by decide⟩] at hh
  simpa [Bound.exactQ] using hh


/-- The inequality below (19) after the order of the first two deletions
is reversed. A strict margin of 1/16 is retained after scaling by d. -/
theorem pair_bound {x A D u e r : ℝ} (hd : 18 ≤ x)
    (ha : 1/4 < log x/2-A) (hb : log x/2 < D)
    (hu : 3/2*A < x*u) (h0 : 0 ≤ u)
    (he : 2 ≤ e) (ht : 2*e+1 ≤ r) :
    1/16 < -A + e*(1/2+(log x-153/100)/x-D) + r*(D+u-1+1/x) := by
  have hp : 0 < x := by linarith
  have hl := (Est.range18 hd).1
  have hc : 389/100*x-18 < log x*x := by
    have hh := (div_le_iff₀ hp).mp (Est.support hp (by norm_num : (0:ℝ) < 18))
    linarith only [hh,mul_lt_mul_of_pos_right Est.eighteen.1 hp]
  have h1 : 0 < D+u-1+1/x := by
    linarith only [hb,h0,hl,show 0 < 1/x by positivity]
  have h2 : 3/2 < D + 2*(1/x) := by
    have hx := mul_lt_mul_of_pos_right hb hp
    field_simp
    linarith only [hx,hc,hd]
  have h3 : 0 < 1/2+(log x-153/100)/x-D+2*(D+u-1+1/x) := by
    have hh : 0 < (log x-153/100)/x := div_pos (by linarith only [hl]) hp
    linarith only [hh,h0,h2]
  have hm : 1/16 < -A+2*(1/2+(log x-153/100)/x-D)+5*(D+u-1+1/x) := by
    have hx := mul_lt_mul_of_pos_right hb hp
    have hy := mul_lt_mul_of_pos_right ha (show 0 < x-15/2 by linarith)
    field_simp
    linarith only [hx,hy,hu,hc,hl,hd]
  linarith only [hm,mul_le_mul_of_nonneg_right ht h1.le,mul_le_mul_of_nonneg_right he h3.le]

/-- The 5/8 bound for the logarithmic loss and the improved open increment
give a combined loss bounded by 1 - 1/d per new full neighbour. -/
theorem next_gain (h : Stage G S v d t) (he : EvenDegrees G)
    (hp : Above G p) (hd : 18 ≤ d) (ht : 3*t ≤ d) :
    t*(d*beta d+d*gap d-1+1/(d:ℝ)) ≤ d*gain G p S v := by
  have h0 := h.raw he hp (by omega)
  have h1 := Angle.upper_logH (by omega : 1 ≤ d-t) (Nat.sub_le d t) (by omega)
  rw [Nat.cast_sub (by omega : t ≤ d),sub_sub_cancel] at h1
  rw [gap]
  linarith only [mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg (α:=ℝ) d),h1,
    mul_le_mul_of_nonneg_left (last_increment hd).le (Nat.cast_nonneg (α:=ℝ) t)]

/-- A graph-level lower bound for the two gains, with the neighbour deleted first. -/
theorem reversed_order (h : TwinSet G S B W d) (he : EvenDegrees G)
    (hp : Above G p) (hd : 18 ≤ d) (hb : ∀ i ∈ S, size G S i ≤ d)
    (hk : 3*W.card ≤ d) (hi : i ∈ W) (ho : d-deg G i < (exits G B W i).card)
    (hv : v ∈ B) :
    1/16 < (d:ℝ)*(gain G p S i + gain G p (S.erase i) v) := by
  have he' := h.toBlock.even he
  have hh := h.miss_count hi
  have hn := h.total
  obtain ⟨h1,h2⟩ := h.missed_le he hi hk
  obtain ⟨hf,ha,hu⟩ := h.capacities he hi
  have h3 := original_initial he hp (h.row_sub hi) hf hd he' (by omega) h2 hb
  have h4 := next_gain (h.next_stage he hv hi) he hp hd h1
  have ht : (2:ℝ)*((d:ℝ)-deg G i)+1 ≤ (missed G W i).card := by
    have h0 : 2*d+1 ≤ (missed G W i).card + 2*deg G i := by omega
    have hc : 2*(d:ℝ)+1 ≤ (missed G W i).card + 2*deg G i := by exact_mod_cast h0
    linarith only [hc]
  have hl : (2:ℝ) ≤ (d:ℝ)-deg G i := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (by omega : 2+deg G i ≤ d)
  have hx := Profile.bounds (by omega : 16 ≤ d) he'
  have hb' : log d/2 < d*beta d := by
    linarith only [lower_beta (by exact_mod_cast (by omega : 16 ≤ d)) hx.lower]
  have hy := tests (by omega : 4 ≤ d) he'
  have hg : 3/2*(d*alpha d) < (d:ℝ)*(d*gap d) := by
    rw [← mul_assoc (d:ℝ) (d:ℝ),← pow_two]
    exact hy.diff
  have hz := pair_bound (by exact_mod_cast hd : 18 ≤ (d:ℝ)) hx.AV hb' hg
    (mul_nonneg (by positivity) (hy.nonneg (by omega)).2.le) hl ht
  rw [mul_add]
  rw [neg_mul] at h3
  exact hz.trans_le (add_le_add h3 h4)

theorem reversed_descent (h : TwinSet G S B W d) (he : EvenDegrees G)
    (hp : Above G p) (hd : 18 ≤ d) (hb : ∀ i ∈ S, size G S i ≤ d)
    (hk : 3*W.card ≤ d) (hi : i ∈ W) (ho : d-deg G i < (exits G B W i).card) :
    Descends G p S := by
  obtain ⟨v,hv⟩ := h.members
  apply descent_two (v:=v) (h.row_sub hi)
  exact pos_of_mul_pos_right ((by norm_num : (0:ℝ) < 1/16).trans
    (reversed_order h he hp hd hb hk hi ho hv)) (Nat.cast_nonneg _)

open Network

/-- Retaining the negative deficit term in both alternatives of (24)
gives an absolute bound of one half. -/
theorem half_cut {x a w r : ℝ}
    (hd : 16 ≤ x) (ha : 1/4 < log x/2-x*a)
    (hl : 2*x+3 ≤ 3*w) (he : 0 ≤ r) (hu : 3*r ≤ 2*x) :
    a - (log x-153/100)*r/x^2 + r*(1/(w+1))/2 < 1/2 := by
  have hp : 0 < x := by linarith
  have hw : 0 < w := by linarith
  have hc : x^2/(2*(w+1)) ≤ 3*x/4-3/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hd,mul_le_mul_of_nonneg_right hl (show 0 ≤ x-2 by linarith)]
  have hv : 0 ≤ 3*x/4-3/2-(log x-153/100) := by
    linarith only [top_log hd,hd]
  have hm := mul_le_mul_of_nonneg_left hc he
  rw [← mul_div_assoc] at hm
  rw [div_le_iff₀ (by positivity)] at hm
  have hy : r*(3*x/4-3/2-(log x-153/100)) ≤
      2*x/3*(3*x/4-3/2-(log x-153/100)) := by
    exact mul_le_mul_of_nonneg_right (by linarith) hv
  have ht : r*(1/(w+1))/2*x^2 ≤ r*(3*x/4-3/2) := by
    field_simp
    linarith only [hm]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ x^2 by positivity)
  rw [add_mul,sub_mul,div_mul_cancel₀ _ (by positivity : x^2 ≠ 0)]
  linarith only [ht,hy,mul_lt_mul_of_pos_right ha hp,
    mul_lt_mul_of_pos_right (range16 hd).1 hp,hp]

/-- The charge from (24) with R replaced by the smaller cut size E.
The second alternative uses the original exponential chord. -/
def Y (d l z E : ℕ) : ℝ :=
  plain d l z E + min (gapFee l z*E/2)
    ((extraLoops z:ℝ)/E * (exp (gapFee l z*E/2) - 1))

theorem cut_limit (h : Data d l z E) (he : 0 < E) :
    Y d l z E < z*beta d ∧ Y d l z E < 1/2 := by
  have hp : 0 < (E:ℝ) := by exact_mod_cast he
  obtain ⟨hg,hu⟩ := h.gap_range
  constructor
  · have hx := linear_exp (show 0 ≤ gapFee l z*E/2 by positivity) hu
    have hm : mid d l z E < z*beta d := by
      by_cases hz : z = 1
      · exact h.mid_single hz
      · exact h.mid_many (by have := h.pos; omega)
    refine lt_of_le_of_lt ?_ hm
    rw [Y,mid]
    apply add_le_add le_rfl
    refine (min_le_right _ _).trans ?_
    have hs : exp (gapFee l z*E/2)-1 ≤ 13/20*gapFee l z*E := by linarith only [hx]
    refine (mul_le_mul_of_nonneg_left hs (show 0 ≤ (extraLoops z:ℝ)/E by positivity)).trans_eq ?_
    field_simp
  · have ht := half_cut (by exact_mod_cast h.large : 16 ≤ (d:ℝ)) h.profile.AV
      (by exact_mod_cast h.width : 2*(d:ℝ)+3 ≤ 3*l)
      (Nat.cast_nonneg E) (by exact_mod_cast h.cut)
    rw [Y,plain,gapFee,capLoop]
    refine lt_of_le_of_lt (add_le_add le_rfl (min_le_left _ _)) ?_
    linarith only [ht]

/-- The exact square-root rate in (23) suffices for the cutoff at five.
No rational approximation to this rate enters the comparison. -/
theorem saving {x : ℝ} (o : ℕ) (ho : x < (o:ℝ)/10) (hx : x < 1/2) :
    (1 + (√(1/2))^o)/2 * exp x < 1 := by
  let q : ℝ := √(1/2)
  have hq : 0 < q := by unfold q; positivity
  have hq' : q ≤ 4/5 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have h5 : q^5 ≤ 1/5 := by
    have hq2 : q^2 = 1/2 := sq_sqrt (by norm_num)
    rw [show q^5 = (q^2)^2*q by ring,hq2]
    linarith
  have he : exp (1/2) + exp (1/2+5*log q) ≤ 2 := by
    rw [exp_add,show (5:ℝ) = (5:ℕ) by norm_num,exp_nat_mul,exp_log hq]
    linarith only [linear_exp (by norm_num : (0:ℝ) ≤ 1/2) le_rfl,
      mul_le_mul_of_nonneg_left h5 (exp_pos (1/2)).le]
  let r := min ((o:ℝ)/5) 1
  have hr : 0 ≤ r := by unfold r; positivity
  have hu : r ≤ 1 := min_le_right _ _
  have hz : x < r*(1/2) := by
    unfold r
    rw [min_def]
    split <;> linarith
  have hy : x + o*log q < r*(1/2 + 5*log q) := by
    have hs : 5*r ≤ o := by linarith only [show r ≤ (o:ℝ)/5 from min_le_left _ _]
    linarith only [hz,mul_le_mul_of_nonpos_right hs (log_nonpos hq.le (by linarith))]
  have hw := exp_lt_exp.mpr hy
  rw [exp_add,exp_nat_mul,exp_log hq] at hw
  change (1+q^o)/2*exp x < 1
  linarith only [hw,exp_lt_exp.mpr hz,chord hr hu (1/2),chord hr hu (1/2 + 5*log q),
    mul_le_mul_of_nonneg_left he hr]

theorem strict_cut (h : Data d l z E) (he : 0 < E) {f o : ℕ} (hz : z = f+o) :
    (1 + (√(1/2))^o)/2 * exp (Y d l z E) < exp (f*beta d) := by
  rw [← div_lt_one (exp_pos _),mul_div_assoc,← exp_sub]
  obtain ⟨h1,h2⟩ := cut_limit h he
  apply saving
  · rw [show (z:ℝ) = (f:ℝ)+o by exact_mod_cast hz] at h1
    linarith only [h1,mul_le_mul_of_nonneg_left (tenth h.large h.even).le
      (Nat.cast_nonneg (α:=ℝ) o)]
  · have hb := (Scalar.sign (by have := h.large; omega : 2 ≤ d) h.even).2.le
    linarith only [h2,mul_nonneg (Nat.cast_nonneg (α:=ℝ) f) hb]

/-- Average over the label permutations at fixed positions. L counts
loop endpoints, so it is twice the number of loops in the paper. -/
theorem mean_cut {A : Type} {s : Finset A} {w : A → ℝ} {L : A → ℕ} {v : ℝ}
    (h : Data d l z E) (he : 0 < E)
    (hw : ∀ i ∈ s, w i ≤ exp (v + (plain d l z E + L i*gapFee l z/2)))
    (hs : ∀ i ∈ s, L i ≤ E)
    (hl : ∑ i ∈ s, (L i:ℝ) ≤ s.card*(extraLoops z:ℝ)) :
    ∑ i ∈ s, w i ≤ (s.card:ℝ)*exp (v+Y d l z E) := by
  have hp : 0 < (E:ℝ) := by exact_mod_cast he
  have hg := h.gap_range.1
  rw [Y,min_def]
  split
  · rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun i hi => (hw i hi).trans (exp_le_exp.mpr ?_)
    linarith only [mul_le_mul_of_nonneg_left (show (L i:ℝ) ≤ E by exact_mod_cast hs i hi) hg]
  let b := exp (gapFee l z*E/2) - 1
  have hb : 0 ≤ b := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
  have ha (i : A) (hi : i ∈ s) :
      w i ≤ exp (v+plain d l z E) * (1 + b/E*L i) := by
    refine (hw i hi).trans ?_
    rw [← add_assoc,exp_add]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    have hi' : (L i:ℝ)/E ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast hs i hi)
    have hh := chord (by positivity) hi' (gapFee l z*E/2)
    rw [show (L i:ℝ)/E*(gapFee l z*E/2) = L i*gapFee l z/2 by field_simp] at hh
    refine hh.trans_eq ?_
    unfold b
    field_simp
    ring
  have hu := sum_le_sum ha
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum] at hu
  refine hu.trans ?_
  rw [← add_assoc,exp_add (v+plain d l z E),mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have hj := mul_le_mul_of_nonneg_left hl (show 0 ≤ b/E by positivity)
  have hk := mul_le_mul_of_nonneg_left (add_one_le_exp ((extraLoops z:ℝ)/E*b))
    (Nat.cast_nonneg (α:=ℝ) s.card)
  rw [show (extraLoops z:ℝ)/E*b = b/E*extraLoops z by ring] at hk
  change _ ≤ _ * exp ((extraLoops z:ℝ)/E*b)
  rw [show (extraLoops z:ℝ)/E*b = b/E*extraLoops z by ring]
  linarith only [hj,hk]

/-! ### Graph-level version

The next lemmas pass the sharper estimate through both finite averages.
The shuffling and endpoint identities are the ones in the project.
The exact closure factor is used throughout this proof. -/

open Port Subdivision Cutset

variable {R : Finset V} {K H : Finset (V × V)} {q κ : V × V → V × V}

/-- The bound in (25) for the cut parameters of a particular graph. -/
def charge (G : SimpleGraph V) (B W : Finset V) (d : ℕ) :=
  Y d B.card (Exterior.multiplicity G B W) (cutSize G B W)

theorem boundary_mean {A : Type} {s : Finset A} {p : A → V × V → V × V}
    (h : DenseBlock G S B W d) (he : EvenDegrees G) (hc : G.Preconnected)
    (hz : cutSize G B W ≠ 0)
    (hp : ∀ i ∈ s, Pairs (Subdivision.boundary G (B ∪ W)) (p i))
    (hm : ∑ i ∈ s, (loopCount G B W (p i):ℝ) ≤ s.card*(extraLoops (Exterior.multiplicity G B W):ℝ)) :
    ∑ i ∈ s, localMass G B W (p i) ≤
      (s.card:ℝ)*exp (fullValue G (B ∪ W) + charge G B W d) := by
  refine mean_cut (Exterior.Block.params h he hc hz) (Nat.pos_of_ne_zero hz) ?_ (fun _ _ => Exterior.Block.loops_le h _) hm
  intro i hi
  exact (Real.log_le_iff_le_exp
    (BlockEnd.completed_pos h.toTwinSet (hp i hi) he)).mp
      (Exterior.Block.local_upper h he (hp i hi))

theorem boundary_shuffles {μ : V × V → V × V} (h : DenseBlock G S B W d) (he : EvenDegrees G) (hc : G.Preconnected)
    (hz : cutSize G B W ≠ 0) (hp : Pairs (Subdivision.boundary G (B ∪ W)) μ) :
    ∑ σ ∈ shuffles (Subdivision.boundary G (B ∪ W)), localMass G B W (transport μ σ) ≤
      ((shuffles (Subdivision.boundary G (B ∪ W))).card:ℝ) *
      exp (fullValue G (B ∪ W) + charge G B W d) := by
  refine boundary_mean h he hc hz (fun _ hs => transport_pairs hp hs) ?_
  rw [Exterior.multiplicity,← outer_groups h.toTwinSet]
  exact loop_sum hp

@[reducible] local instance pairDec : DecidableEq (V × V) :=
  fun a b => Classical.propDecidable (a = b)

theorem load_cut (h : DenseBlock G S B W d) (he : EvenDegrees G) (hc : G.Preconnected)
    (hz : cutSize G B W ≠ 0) (hq : Pairs H q) (hk : Injection (Subdivision.boundary G (B ∪ W)) H κ) :
    ∑ σ ∈ shuffles (Subdivision.boundary G (B ∪ W)), loadMass G (B ∪ W) q (reflect κ σ) ≤
      Cutset.factor (Stable q ((Subdivision.boundary G (B ∪ W)).image κ)) *
      ((shuffles (Subdivision.boundary G (B ∪ W))).card *
        exp (fullValue G (B ∪ W) + charge G B W d)) := by
  have ht : Even (Subdivision.boundary G (B ∪ W)).card := by
    rw [BlockEnd.cut_card h.toTwinSet]
    exact h.cut_even he
  obtain ⟨p,hp,hs⟩ := pin_pairs ht hk hq
  exact (sum_le_sum (fun _ hσ => load_shuffle hp hs hσ)).trans (by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (boundary_shuffles h he hc hz hp) (Cutset.factor_nonneg _))

def permitted (G : SimpleGraph V) (B W : Finset V) (d : ℕ) :=
  exp (fullValue G (B ∪ W) + charge G B W d)

theorem fixed_positions (h : DenseBlock G S B W d)
    (hr : Division G (B ∪ W) R) (he : EvenDegrees G) (hc : G.Preconnected)
    (hz : cutSize G B W ≠ 0) (hk : K ∈ positions G (B ∪ W) R) :
    (systems G).card * F G (B ∪ W ∪ R) ≤
      ∑ m ∈ systems G, ways G R m * (Cutset.factor (Stable (endPair G R m) K) * permitted G B W d) := by
  obtain ⟨κ,hκ,rfl⟩ := realize hk
  let P := shuffles (Subdivision.boundary G (B ∪ W))
  have h0 : (0:ℝ) < P.card := by exact_mod_cast shuffle_pos (Subdivision.boundary G (B ∪ W))
  apply le_of_mul_le_mul_left _ h0
  rw [← nsmul_eq_mul,← sum_const,mul_sum]
  refine (sum_le_sum fun _ hσ => hr.zipped he (hκ.reverse hσ)).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun m hm => ?_
  have h1 := load_cut h he hc hz (end_pair hm R) hκ.toInjection
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left h1 (zero_le_one.trans (ways_ge G R m))).trans_eq
    (by unfold permitted; change _ = (P.card:ℝ) * _; dsimp [P]; ring)

theorem exact_factor {A : Type} [Fintype A] {T : Finset A} {μ : A → A}
    (hp : Pairs T μ) (g : A → V) (b : V → ℕ) :
    ∑ K ∈ targets g T b, Cutset.factor (Stable μ K) ≤
      (targets g T b).card * ((1+(√(1/2))^(Closure.partialRows g T b).card)/2) := by
  have h2 := Closure.closed_bound hp g b
  have h3 (K : Finset A) : Cutset.factor (Stable μ K) =
      1/2 + (if Stable μ K then (1:ℝ) else 0)/2 := by
    unfold Cutset.factor
    split <;> norm_num
  simp_rw [h3]
  rw [sum_add_distrib,← sum_div,← sum_div,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  unfold Closure.closed at h2
  linarith

def rebate (G : SimpleGraph V) (U R : Finset V) :=
  (1+(√(1/2))^(mixed G U R).card)/2

theorem cut_average (h : DenseBlock G S B W d) (hr : Division G (B ∪ W) R)
    (he : EvenDegrees G) (hc : G.Preconnected) (hz : cutSize G B W ≠ 0) :
    F G (B ∪ W ∪ R) ≤ F G R * (rebate G (B ∪ W) R * permitted G B W d) := by
  let T := positions G (B ∪ W) R
  have h0 : (0:ℝ) < T.card := by exact_mod_cast hr.pos
  have h1 : (0:ℝ) < (systems G).card := by exact_mod_cast systems_pos he
  apply le_of_mul_le_mul_left _ h1
  rw [← mul_assoc (↑(systems G).card : ℝ) (F G R),show (systems G).card * F G R = total G R by
    rw [F,mul_div_cancel₀ _ h1.ne']]
  apply le_of_mul_le_mul_left _ h0
  rw [← nsmul_eq_mul,← sum_const,total,sum_mul,mul_sum]
  refine (sum_le_sum fun K hK => fixed_positions h hr he hc hz hK).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun m hm => ?_
  have ha : 0 ≤ permitted G B W d := (exp_pos _).le
  have h2 : ∑ K ∈ T, Cutset.factor (Stable (endPair G R m) K) ≤ T.card * rebate G (B ∪ W) R :=
    exact_factor (end_pair hm R) Prod.fst (profile (Subdivision.boundary G (B ∪ W)))
  rw [← mul_sum,← sum_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 ha)
    (zero_le_one.trans (ways_ge G R m))).trans_eq (by ring)

theorem boundary_discount (h : DenseBlock G S B W d) (he : EvenDegrees G)
    (hc : G.Preconnected) (hz : cutSize G B W ≠ 0) (R : Finset V) :
    rebate G (B ∪ W) R * permitted G B W d <
      exp (fullValue G (B ∪ W) + (sealed G (B ∪ W) R).card * beta d) := by
  have heq : Exterior.multiplicity G B W =
      (sealed G (B ∪ W) R).card+(mixed G (B ∪ W) R).card := by
    unfold Exterior.multiplicity
    rw [← outer_groups h.toTwinSet]
    exact sealed_count _ _ _
  rw [rebate,permitted,exp_add,exp_add,mul_left_comm]
  exact mul_lt_mul_of_pos_left (strict_cut (Exterior.Block.params h he hc hz) (Nat.pos_of_ne_zero hz) heq) (exp_pos _)

/-- Strict descent using (25) and the exact closure probability. -/
theorem cut_descent (h : DenseBlock G S B W d) (he : EvenDegrees G) (hp : Above G p)
    (hc : G.Preconnected) (hz : cutSize G B W ≠ 0) : Descends G p S := by
  let U := B ∪ W
  let R := S \ U
  have hd := division h.toTwinSet he
  have hs : B ∪ W ∪ R = S := union_sdiff_of_subset h.within
  have htop : ∀ i ∈ R, size G (B ∪ W ∪ R) i ≤ d := fun i hi => by
    rw [hs]
    exact h.top i (mem_sdiff.mp hi).1
  have h1 := cut_average h hd he hc hz
  have h2 := (boundary_discount h he hc hz R).trans_le
    (exp_le_exp.mpr (exterior_budget hd he hp (h.toBlock.even he) htop))
  have h3 := h1.trans_lt (mul_lt_mul_of_pos_left h2 (F_pos he _))
  rw [hs] at h3
  have hr : R.card < S.card := by
    obtain ⟨i,hi⟩ := h.members
    have hi' : i ∈ U := mem_union_left _ hi
    exact card_lt_card ⟨sdiff_subset,fun hh => (mem_sdiff.mp (hh (h.within hi'))).2 hi'⟩
  have hu : slack G p R < slack G p S := by
    have hh := log_lt_log (F_pos he S) h3
    rw [log_mul (F_pos he _).ne' (exp_pos _).ne',log_exp] at hh
    unfold slack
    change log (F G S) < log (F G R) + (budget G p S - budget G p R) at hh
    linarith
  exact ⟨R,hr,hu.le,fun _ => hu⟩

/-! ### Reassembling the main theorem

This proof uses both new deletion comparisons and the revised terminal comparison.
It shares the finite tournament certificates and the other analytic lemmas.
The file does not import the project's final theorem. -/

theorem connected (he : EvenDegrees G) (hc : G.Preconnected) : Sharp G := by
  by_cases hh : CliqueComponents G
  · exact sharp_of_cliques he hh
  by_cases hn : ∃ d, NarrowCase G d
  · obtain ⟨m,hm⟩ := hn
    have hlt : (epsilon G:ℝ) < target G :=
      Short.narrow he hm
    exact ⟨hlt.le, iff_of_false hlt.ne hh⟩
  have hp := true_prices he
  apply sharp_of_strict he hh
  apply strict_descent he hh
  intro S hs
  by_contra hu
  obtain ⟨B,d,hb,h⟩ := max_residual he hp hc hh hs hu
  obtain ⟨W,hw⟩ := h.twins he hp
  have hd := h.twenty he hp hc
  have hf : 3*deficit G W d ≤ 2*d :=
    le_of_not_gt (fun hx => hu (hw.deficit_move he hp hd h.dense hx))
  have hk : 3*W.card ≤ d := by have := hw.double_le he; omega
  have block : DenseBlock G S B W d :=
    ⟨hw,hd,hb,hk,hf,fun _ hi => le_of_not_gt fun hx =>
      hu (reversed_descent hw he hp (by omega) hb hk hi hx)⟩
  have hz : cutSize G B W = 0 := Classical.byContradiction
    (fun h0 => hu (cut_descent block he hp hc h0))
  obtain ⟨hall,hs',_⟩ := block.all_of_zero hc hz
  have near := block.close he hc hz
  subst S
  by_cases hsmall : W.card ≤ 4
  · exact hu (block.exact_thin he hp (by omega) hsmall (le_refl _) (prices_decrease near.even hd))
  exact hn ⟨d,block.narrow_case he hall near (by omega)⟩

theorem all_cases (he : EvenDegrees G) : Sharp G := by
  refine by_components (fun _ _ _ => True) (fun _ _ _ _ _ _ _ => trivial) ?_ he trivial
  intro W _ H hc hh _
  exact connected hh hc

/-- Theorem 1 with the hand estimates for Sections 6, 7, 8 and 12. -/
theorem full [DecidableRel G.Adj] (he : ∀ i, Even (G.degree i)) :
    (arcCount G:ℝ) ≤
      ∏ i, (arcCount (⊤ : SimpleGraph (Fin (G.degree i + 1))):ℝ)^(((G.degree i:ℝ)+1)⁻¹) ∧
    ((arcCount G:ℝ) =
      ∏ i, (arcCount (⊤ : SimpleGraph (Fin (G.degree i + 1))):ℝ)^(((G.degree i:ℝ)+1)⁻¹) ↔
      ∀ i j, G.Reachable i j → i ≠ j → G.Adj i j) := by
  have h := all_cases (G:=G) (fun i => by rw [deg_eq_degree]; exact he i)
  have h1 : target G =
      ∏ i, (epsilon (K (G.degree i + 1)):ℝ)^(((G.degree i:ℝ)+1)⁻¹) := by
    rw [target]
    apply prod_congr rfl
    intro i _
    rw [deg_eq_degree]
    rfl
  rw [Sharp,h1] at h
  simp only [arcCount_eq]
  exact h

#print axioms Schrijver.Hand.last_increment
#print axioms Schrijver.Hand.tenth
#print axioms Schrijver.Hand.pair_bound
#print axioms Schrijver.Hand.next_gain
#print axioms Schrijver.Hand.reversed_order
#print axioms Schrijver.Hand.reversed_descent
#print axioms Schrijver.Hand.cut_limit
#print axioms Schrijver.Hand.strict_cut
#print axioms Schrijver.Hand.mean_cut
#print axioms Schrijver.Hand.cut_descent
#print axioms Schrijver.Hand.Short.half_bill
#print axioms Schrijver.Hand.Short.outside
#print axioms Schrijver.Hand.Short.quarter
#print axioms Schrijver.Hand.Short.quarter_log
#print axioms Schrijver.Hand.Short.absorb
#print axioms Schrijver.Hand.Short.narrow
#print axioms Schrijver.Hand.full
end Schrijver.Hand
end

/-! ### Local dependency check

Read the proof terms after elaborating the alternative proof. Require all
four estimates and the final comparison. Reject the old moves or
any import of the modules containing the final theorems. -/
open Lean

set_option maxHeartbeats 0 in
#eval show CoreM Unit from do
  let env := (← getEnv).setExporting false
  let mods := env.header.moduleNames
  let mut imported : Std.HashSet Name := {}
  for i in [:mods.size] do
    let modName := mods[i]!
    if #[`Schrijver.ConjectureB, `Schrijver.SchrijverArcs,
        `Schrijver.LastError, `Schrijver.TotalOutside, `Schrijver].contains modName then
      throwError "Unexpected final theorem module {modName}"
    if (`Schrijver).isPrefixOf modName then
      for ci in env.header.moduleData[i]!.constants do
        imported := imported.insert ci.name
  let mut todo := #[`Schrijver.Hand.full]
  let mut visited : Std.HashSet Name := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if visited.contains n then continue
    visited := visited.insert n
    let some ci := env.find? n | throwError "Cannot inspect {n}"
    if ci.isUnsafe || ci.isPartial || (ci.isTheorem && (ci.value? true).isNone) then
      throwError "Unexpected declaration {n}"
    let refs := match ci.value? true with
      | none => ci.type.getUsedConstants
      | some body => ci.type.getUsedConstants ++ body.getUsedConstants
    for next in refs ++ ci.all.toArray do
      if imported.contains next || (env.getModuleIdxFor? next).isNone then
        todo := todo.push next
  let required := #[`Schrijver.Hand.reversed_order, `Schrijver.Hand.cut_limit,
    `Schrijver.Hand.mean_cut, `Schrijver.Hand.cut_descent, `Schrijver.Closure.closed_bound,
    `Schrijver.Hand.Short.half_bill, `Schrijver.Hand.Short.outside,
    `Schrijver.Hand.Short.quarter, `Schrijver.Hand.Short.absorb, `Schrijver.arcCount_eq]
  for n in required do
    unless visited.contains n do throwError "Required dependency missing {n}"
  let excluded := #[`Schrijver.Loop.TwinSet.outer_move, `Schrijver.Loop.TwinSet.original_move,
    `Schrijver.Cutset.exterior_move, `Schrijver.Exterior.decay, `Schrijver.Exterior.ceiling,
    `Schrijver.Circular.total_outside, `Schrijver.Circular.two_rates,
    `Schrijver.Circular.positive_margin, `Schrijver.Circular.per_vertex_gain,
    `Schrijver.Circular.compare_log, `Schrijver.Circular.strict_of_outer, `Schrijver.Circular.absorb_cost,
    `Schrijver.only_narrow, `Schrijver.strict_reduction, `Schrijver.sharp_all,
    `Schrijver.conjectureB, `Schrijver.schrijver, `Schrijver.schrijver_arcs]
  for n in excluded do
    if visited.contains n then throwError "Unexpected proof dependency {n}"
  let axs ← collectAxioms `Schrijver.Hand.full
  for n in axs do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do
      throwError "Unexpected axiom {n}"
  IO.println "All four new estimates occur in the proof of Schrijver.Hand.full."
  IO.println "The final theorem modules are absent. The former moves and rounded closure rate are unused."
  IO.println "Alternative proof check complete."
