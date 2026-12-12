import HKV28.Polar

open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

open Polynomial Filter Topology
open scoped ComplexConjugate

/-!
Uniform root estimates on a line. They give the specialization and coefficient
limit statements needed below without assuming a multivariate Hurwitz theorem.
-/

lemma root_ratio (S : Multiset ℂ) {R : ℝ} (hR : 0 < R)
    (h : ∀ z ∈ S, R ≤ ‖z‖) (w : ℂ) :
    ‖(S.map fun z => w-z).prod‖ ≤
      (1 + ‖w‖/R) ^ S.card * ‖(S.map fun z => 0-z).prod‖ := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons z S ih =>
    have hz := h z (Multiset.mem_cons_self _ _)
    have hb := ih (fun z' hz' => h z' (Multiset.mem_cons_of_mem hz'))
    have ha : ‖w-z‖ ≤ (1+‖w‖/R)*‖0-z‖ := by
      rw [zero_sub,norm_neg,add_mul,one_mul]
      refine (norm_sub_le _ _).trans ?_
      have hi := mul_le_mul_of_nonneg_left hz (div_nonneg (norm_nonneg w) hR.le)
      rw [div_mul_cancel₀ _ hR.ne'] at hi
      linarith
    rw [Multiset.map_cons,Multiset.prod_cons,Multiset.map_cons,Multiset.prod_cons,
        norm_mul,norm_mul,Multiset.card_cons,pow_succ]
    exact (mul_le_mul ha hb (norm_nonneg _) (by positivity)).trans_eq (by ring)

lemma disk_ratio (p : ℂ[X]) {R : ℝ} (hR : 0 < R) (hf : ∀ z, ‖z‖ < R → p.eval z ≠ 0)
    {d : ℕ} (hd : p.natDegree ≤ d) (w : ℂ) :
    ‖p.eval w‖ ≤ (1 + ‖w‖/R)^d * ‖p.eval 0‖ := by
  have hp0 : p ≠ 0 := by
    intro h
    simpa [h] using hf 0 (by simpa)
  have hr : ∀ z ∈ p.roots, R ≤ ‖z‖ :=
    fun z hz => le_of_not_gt fun hl => hf z hl ((mem_roots hp0).mp hz)
  have hs := IsAlgClosed.splits p
  rw [hs.eval_eq_prod_roots w,hs.eval_eq_prod_roots 0,norm_mul,norm_mul,← mul_assoc,
    mul_comm _ ‖p.leadingCoeff‖,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (root_ratio _ hR hr w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (by rwa [← hs.natDegree_eq_card_roots])

variable {I A : Type} [Fintype I] [Fintype A]

def polyVal (k : I → A → ℕ) (w : A → ℂ) (z : I → ℂ) :=
    ∑ a, w a * ∏ i, z i ^ k i a

def Stable (k : I → A → ℕ) (w : A → ℂ) :=
    ∀ z : I → ℂ, (∀ i, Up (z i)) → polyVal k w z ≠ 0

def linePoly (k : I → A → ℕ) (w : A → ℂ) (z v : I → ℂ) : ℂ[X] :=
    ∑ a, C (w a) * ∏ i, (C (z i) + X*C (v i-z i)) ^ k i a

lemma line_eval (k : I → A → ℕ) (w : A → ℂ) (z v : I → ℂ) (t : ℂ) :
    (linePoly k w z v).eval t = polyVal k w (fun i => z i + t*(v i - z i)) := by
  simp only [polyVal,linePoly,eval_finsetSum,eval_prod,eval_pow,eval_add,eval_mul,eval_C,eval_X]

lemma line_degree (k : I → A → ℕ) (w : A → ℂ) (z v : I → ℂ) :
    (linePoly k w z v).natDegree ≤ ∑ a, ∑ i, k i a := by
  apply natDegree_sum_le_of_forall_le
  intro a ha
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  refine le_trans ?_ (single_le_sum (f:=fun b => ∑ i, k i b) (fun _ _ => Nat.zero_le _) ha)
  apply sum_le_sum
  intro i _
  rw [natDegree_pow]
  refine (Nat.mul_le_mul_left (k i a) (show _ ≤ 1 from ?_)).trans_eq (Nat.mul_one _)
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · simp
  · exact natDegree_mul_le.trans (by simp)

lemma line_disk (z v : I → ℂ) (hz : ∀ i, Up (z i)) :
    ∃ R : ℝ, 0 < R ∧ ∀ t : ℂ, ‖t‖ < R → ∀ i, Up (z i + t*(v i - z i)) := by
  have ha : ∀ᶠ t : ℂ in 𝓝 0, ∀ i, Up (z i + t*(v i-z i)) := by
    apply eventually_all.mpr
    intro i
    have hc : Continuous fun t : ℂ => (z i + t*(v i - z i)).im := by fun_prop
    exact (hc.tendsto 0).eventually (lt_mem_nhds (by simpa [Up] using hz i : 0 < (z i + 0*(v i-z i)).im))
  obtain ⟨R,hR,h⟩ := Metric.mem_nhds_iff.mp ha
  exact ⟨R,hR,fun t ht => h (by simpa using ht : t ∈ Metric.ball 0 R)⟩

lemma stable_lim {B : Type} {l : Filter B} [l.NeBot] (k : I → A → ℕ)
    {u : B → A → ℂ} {w : A → ℂ}
    (hs : ∀ᶠ t in l, Stable k (u t))
    (hw : ∀ a, Tendsto (fun t => u t a) l (𝓝 (w a)))
    (h1 : polyVal k w (fun _ => 1) ≠ 0) :
    Stable k w := by
  intro z hz bad
  let v : I → ℂ := fun _ => 1
  obtain ⟨R,hR,hr⟩ := line_disk z v hz
  let T := (1 + ‖(1:ℂ)‖/R) ^ (∑ a, ∑ i, k i a)
  have ht (x : I → ℂ) : Tendsto (fun t => polyVal k (u t) x) l (𝓝 (polyVal k w x)) :=
    tendsto_finsetSum _ (fun a _ => (hw a).mul_const _)
  have hb : ‖polyVal k w v‖ ≤ T * ‖polyVal k w z‖ := by
    refine le_of_tendsto_of_tendsto (ht v).norm ((ht z).norm.const_mul T) ?_
    filter_upwards [hs] with t hu
    have he := disk_ratio (linePoly k (u t) z v) hR
      (fun b hb => by rw [line_eval]; exact hu _ (hr b hb))
      (line_degree k _ _ _) 1
    simpa only [T,line_eval,one_mul,zero_mul,add_zero,add_sub_cancel] using he
  rw [bad,norm_zero,mul_zero] at hb
  exact h1 (norm_le_zero_iff.mp hb)

lemma stable_pos_limit (k : I → A → ℕ) (w : A → ℝ)
    (hw : ∀ a, 0 ≤ w a) (ha : ∃ a, 0 < w a)
    (u : ℝ → A → ℂ) (hc : ∀ a, ContinuousAt (fun t => u t a) 0)
    (hu : ∀ a, u 0 a = w a) (hs : ∀ t, 0 < t → Stable k (u t)) :
    Stable k (fun a => (w a : ℂ)) := by
  apply stable_lim (l:=𝓝[>] (0:ℝ)) k (u:=u)
  · exact eventually_mem_nhdsWithin.mono fun t ht => hs t ht
  · intro a
    rw [← hu a]
    exact (hc a).continuousWithinAt
  · simp only [polyVal, one_pow,prod_const_one,mul_one,← Complex.ofReal_sum]
    obtain ⟨a,ha⟩ := ha
    exact Complex.ofReal_ne_zero.mpr (sum_pos' (fun i _ => hw i) ⟨a,mem_univ a,ha⟩).ne'

lemma poly_sep (k : I → A → ℕ) (w : A → ℂ) (i : I) (z : I → ℂ) :
    polyVal k w z =
      ∑ a, (w a * ∏ j ∈ univ.erase i, z j ^ k j a) * z i ^ k i a := by
  apply sum_congr rfl
  intro a _
  rw [← prod_erase_mul _ _ (mem_univ i),mul_assoc]

lemma real_mul_up {z : ℂ} (hz : Up z) {t : ℝ} (ht : 0 < t) : Up ((t:ℂ)*z) := by
  unfold Up at *
  rw [Complex.im_ofReal_mul]
  exact mul_pos ht hz

lemma mix_self {d k : ℕ} (hd : 0 < d) (hk : k ≤ d) (x : ℂ) (t : ℝ) :
    mix d k x (t*x) = (((d-k:ℕ):ℂ)/d + (k:ℂ)/d * t) * x^k := by
  rw [mix_eq hd hk]
  cases k with
  | zero => simp [show (d:ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hd.ne']
  | succ k =>
    rw [Nat.cast_sub hk,pow_succ,Nat.succ_sub_one]
    have hd' : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    field_simp
    ring

lemma Stable.cut {k : I → A → ℕ} {w : A → ℝ} (h : Stable k (fun a => (w a : ℂ)))
    (i : I) {d : ℕ} (hd : 0 < d) (hk : ∀ a, w a ≠ 0 → k i a ≤ d)
    (hw : ∀ a, 0 ≤ w a) (ha : ∃ a, 0 < w a ∧ k i a < d) :
    Stable k (fun a => ((w a * ((d-k i a:ℕ):ℝ) / d : ℝ) : ℂ)) := by
  let u := fun (t : ℝ) a => (w a:ℂ) *
      (((d-k i a:ℕ):ℂ)/d + (k i a:ℂ)/d * t)
  apply stable_pos_limit k _ _ _ u
  · intro a
    unfold u
    fun_prop
  · intro a
    simp [u,mul_div_assoc]
  · intro t ht z hz
    let b := fun a => (w a:ℂ) * ∏ j ∈ univ.erase i, z j ^ k j a
    let m := fun a => min (k i a) d
    have hp : ∀ x, Up x → (∑ a, b a * x ^ m a) ≠ 0 := by
      intro x hx
      have hh := h (Function.update z i x) (by
        intro j
        by_cases hji : j = i
        · simpa [hji]
        · simpa [hji] using hz j)
      rw [poly_sep _ _ i] at hh
      refine ne_of_eq_of_ne (sum_congr rfl ?_) hh
      intro a _
      by_cases he : w a = 0
      · simp [b,he]
      have hprod : (∏ j ∈ univ.erase i, Function.update z i x j ^ k j a) =
          ∏ j ∈ univ.erase i, z j ^ k j a := by
        exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
      simp only [b,m,min_eq_left (hk a he),hprod,Function.update_self]
    rw [poly_sep _ _ i]
    have hp' := polar_mix hd b m (fun _ => min_le_right _ _) hp (hz i) (real_mul_up (hz i) ht)
    refine ne_of_eq_of_ne (sum_congr rfl ?_) hp'
    intro a _
    by_cases he : w a = 0
    · simp [b,u,he]
    simp only [u,b,m,min_eq_left (hk a he),mix_self hd (hk a he)]
    ring
  · intro a
    exact div_nonneg (mul_nonneg (hw _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · obtain ⟨a,hpos,hlt⟩ := ha
    exact ⟨a,div_pos (mul_pos hpos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt))) (Nat.cast_pos.mpr hd)⟩

end HKV
