import HKV28.Potential

open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

open Polynomial Filter Topology
open scoped ComplexConjugate

open HKV.Path

def sheets (S : Type) [Fintype S] : ℝ := Fintype.card S
lemma sheets_pos (S : Type) [Fintype S] [Nonempty S] : 0 < sheets S :=
  Nat.cast_pos.mpr Fintype.card_pos
@[simp] lemma sheets_one : sheets Unit = 1 := by simp [sheets]
@[simp] lemma sheets_two (S : Type) [Fintype S] : sheets (S × Bool) = 2*sheets S := by
  simp [sheets,mul_comm]

variable {E A S T : Type} [Fintype E] [Fintype A] [Fintype S] [Fintype T]
    [DecidableEq E] [DecidableEq S] [DecidableEq T]

def defect (π : Wiring E S) (L : ℕ) := flaws π L / sheets S
def sparsity (π : Wiring E S) (L : ℕ) := ((bad π L).card:ℝ) / sheets S

namespace Net
variable (G : Net E A) (π : Wiring E S)

def press (π : Wiring E S) (t : ℝ) := Real.log (G.Zt π t) / sheets S

omit [Fintype A] [DecidableEq E] in
theorem eps_zero {t : ℝ} (ht : 0 < t) (h1 : t < 1) :
    Tendsto (fun n => G.eps t n) atTop (𝓝 0) := by
  simpa only [mul_zero, eps] using (tendsto_pow_atTop_nhds_zero_of_lt_one ht.le h1).const_mul
    (G.B t + G.B t)

variable [Nonempty A] [Nonempty S] {π : Wiring E S} {t δ : ℝ} {d L : ℕ}

lemma improve (h : G.sound) (ht : 0 < t) (h1 : t < 1)
    (hl : L ≤ 2*d) (hδ : 0 < δ) (hd : 2*G.eps t d ≤ δ)
    {U : Finset (Port E S)} (hs : U ⊆ bad π L) (hr : separated π (2*d) U) :
    G.press (cross π U) t + δ * defect (cross π U) L ≤ G.press π t + δ * defect π L ∧
    defect (cross π U) L + (U.card:ℝ)/sheets S ≤ defect π L := by
  have hc := flaws_drop π U hl hs hr
  have hN := sheets_pos S
  constructor
  · have hz := G.many_switches h ht h1 hr
    unfold press defect
    rw [sheets_two]
    field_simp
    linarith only [hz,mul_le_mul_of_nonneg_left hc hδ.le,
      mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) U.card)]
  · unfold defect
    rw [sheets_two]
    field_simp
    linarith only [hc]

def candidates (t δ : ℝ) (L : ℕ) : Set ℝ := {v | ∃ (T : Type) (_ : Fintype T)
    (_ : DecidableEq T) (_ : Nonempty T) (σ : Wiring E T),
    v = defect σ L ∧ G.press σ t + δ * v ≤
      G.press (identityW E Unit) t + δ * defect (identityW E Unit) L}

omit [Nonempty A] in
lemma candidates_lower : BddBelow (G.candidates t δ L) := by
  use 0
  rintro x ⟨T,ft,dt,nt,σ,rfl,_⟩
  exact div_nonneg (flaws_nonneg _ _) (sheets_pos T).le

omit [Nonempty A] in
lemma candidates_ne : (G.candidates t δ L).Nonempty :=
  ⟨_,Unit,inferInstance,inferInstance,inferInstance,identityW E Unit,rfl,le_rfl⟩

theorem thin_cover (h : G.sound) (ht : 0 < t) (h1 : t < 1)
    (L : ℕ) (hδ : 0 < δ) {η : ℝ} (hη : 0 < η) :
    ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (_ : Nonempty T) (σ : Wiring E T),
      sparsity σ L ≤ η ∧ G.press σ t ≤
        G.press (identityW E Unit) t + δ * defect (identityW E Unit) L := by
  have he := ((G.eps_zero ht h1).const_mul 2)
  rw [mul_zero] at he
  obtain ⟨d,hd1,hd2⟩ := ((eventually_ge_atTop L).and (he.eventually (gt_mem_nhds hδ))).exists
  let C : ℝ := (Fintype.card E:ℝ) * sizeW E (2*d)
  have hC : 0 ≤ C := by unfold C; positivity
  let X := G.candidates t δ L
  obtain ⟨v,hv,hnear⟩ := exists_lt_of_csInf_lt (s:=X) G.candidates_ne
    (lt_add_of_pos_right _ (show 0 < η/(C+1) by positivity))
  obtain ⟨T,ft,dt,nt,σ,rfl,hp⟩ := hv
  refine ⟨T,ft,dt,nt,σ,?_,(le_add_of_nonneg_right (mul_nonneg hδ.le
    (div_nonneg (flaws_nonneg σ L) (sheets_pos T).le))).trans hp⟩
  obtain ⟨U,hs,hr,hk⟩ := pack σ L (2*d)
  have hd : 2 * G.eps t d < δ := hd2
  obtain ⟨hpr,hde⟩ := G.improve h ht h1 (by omega) hδ hd.le hs hr
  have hm : defect (cross σ U) L ∈ X :=
    ⟨T × Bool,inferInstance,inferInstance,inferInstance,cross σ U,rfl,hpr.trans hp⟩
  have hN := sheets_pos T
  have hn : (U.card:ℝ)/sheets T < η/(C+1) := by
    linarith only [csInf_le G.candidates_lower hm,hde,hnear]
  rw [lt_div_iff₀ (by positivity : 0 < C+1)] at hn
  have hcard : ((bad σ L).card:ℝ) ≤ U.card * C := by unfold C; exact_mod_cast hk
  calc
    sparsity σ L ≤ U.card * C / sheets T := div_le_div_of_nonneg_right hcard hN.le
    _ = (U.card:ℝ)/sheets T * C := by ring
    _ ≤ (U.card:ℝ)/sheets T * (C+1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ η := hn.le

end Net
end HKV
