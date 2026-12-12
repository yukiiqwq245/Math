import HKV28.BooleanPolar
import HKV28.Kernel

open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

open Polynomial Filter Topology
open scoped ComplexConjugate

/-! Reflected evaluations and contraction of one whole group. -/

def ReflPair (H : ℂ → Prop) (u v : ℂ) :=
  H u ∧ ∀ z, ¬ H z → ‖v-z‖ ≤ ‖u-z‖

lemma up_refl (u : ℂ) (hu : Up u) : ReflPair Up u (conj u) := by
  refine ⟨hu,?_⟩
  intro z hz
  unfold Up at *
  have h := reflected u z
  have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4*u.im by positivity) (le_of_not_gt hz)
  nlinarith [norm_nonneg (u-z),norm_nonneg (conj u-z)]

lemma rt_refl : ReflPair Rt 1 (-1) := by
  refine ⟨by simp [Rt],?_⟩
  intro z hz
  unfold Rt at hz
  have he : ‖(-1:ℂ) - z‖^2 - ‖(1:ℂ)-z‖^2 = 4*z.re := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.neg_re,Complex.neg_im,Complex.one_re,Complex.one_im]
    ring
  nlinarith [norm_nonneg ((1:ℂ)-z),norm_nonneg ((-1:ℂ)-z)]

variable {H : ℂ → Prop} {u v α β : ℂ} {A : Type} [Fintype A]

lemma ReflPair.prod (hp : ReflPair H u v) (S : Multiset ℂ) (h : ∀ z ∈ S, ¬ H z) :
    ‖(S.map fun z => v-z).prod‖ ≤ ‖(S.map fun z => u-z).prod‖ := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons z S ih =>
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons,norm_mul,norm_mul]
    exact mul_le_mul (hp.2 z (h z (Multiset.mem_cons_self _ _)))
      (ih fun z' hz' => h z' (Multiset.mem_cons_of_mem hz')) (norm_nonneg _) (norm_nonneg _)

lemma ReflPair.control (hp : ReflPair H u v) (p : ℂ[X]) (h : ∀ z, H z → p.eval z ≠ 0) :
    ‖p.eval v‖ ≤ ‖p.eval u‖ := by
  have hp' : p ≠ 0 := by intro he; simpa [he] using h u hp.1
  have hs := IsAlgClosed.splits p
  rw [hs.eval_eq_prod_roots v,hs.eval_eq_prod_roots u,norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left
    (hp.prod p.roots fun z hz h0 => h z h0 ((mem_roots hp').mp hz)) (norm_nonneg _)

lemma ReflPair.combine (hp : ReflPair H u v) (hab : ‖β‖ < ‖α‖)
    (w : A → ℂ) (k : A → ℕ)
    (h : ∀ z, H z → (∑ a, w a * z ^ k a) ≠ 0) :
    α * (∑ a, w a * u ^ k a) + β * (∑ a, w a * v ^ k a) ≠ 0 := by
  have hc := hp.control (univar w k) (fun z hz => by rw [eval_univar]; exact h z hz)
  rw [eval_univar,eval_univar] at hc
  have he := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hc (norm_nonneg β))
    (mul_lt_mul_of_pos_right hab (norm_pos_iff.mpr (h u hp.1)))
  rw [← norm_mul, ← norm_mul] at he
  intro h0
  rw [← neg_eq_iff_add_eq_zero.mpr h0,norm_neg] at he
  exact lt_irrefl _ he

def reflects (u v α β : ℂ) : PairW ℂ :=
    fun x y => α * u ^ (x.toNat + y.toNat) + β * v ^ (x.toNat + y.toNat)

lemma refl_contract {I : Type} [Fintype I] (hp : ReflPair H u v) (hab : ‖β‖ < ‖α‖)
    (w : A → ℂ) (x y : I → A → Bool)
    (h : ∀ z : I → ℂ, (∀ i, H (z i)) →
       (∑ a, w a * ∏ i, z i ^ ((x i a).toNat + (y i a).toNat)) ≠ 0) :
    (∑ a, w a * ∏ i, reflects u v α β (x i a) (y i a)) ≠ 0 := by
  let W := reflects u v α β
  let k := fun i a => (x i a).toNat + (y i a).toNat
  let g := fun (s : Finset I) (z : I → ℂ) a i =>
    if i ∈ s then W (x i a) (y i a) else z i ^ k i a
  have hall (s : Finset I) (z : I → ℂ) (hz : ∀ i, H (z i)) :
      (∑ a, w a * ∏ i, g s z a i) ≠ 0 := by
    induction s using Finset.induction_on generalizing z with
    | empty => simpa [g,k] using h z hz
    | @insert i s hi ih =>
      let B := fun a => w a * ∏ j ∈ univ.erase i, g s z a j
      have hu (p : ℂ) (h0 : H p) : (∑ a, B a * p ^ k i a) ≠ 0 := by
        have he := ih (Function.update z i p) (by
          intro j
          by_cases hj : j = i
          · simpa [hj]
          · simpa [hj] using hz j)
        refine ne_of_eq_of_ne (sum_congr rfl ?_) he
        intro a _
        have hb : (∏ j ∈ univ.erase i, g s (Function.update z i p) a j) =
            ∏ j ∈ univ.erase i, g s z a j := by
          apply prod_congr rfl
          intro j hj
          simp [g,(mem_erase.mp hj).1]
        rw [← prod_erase_mul _ _ (mem_univ i),hb]
        simp [g,B,hi,mul_assoc]
      have hr := hp.combine hab B (k i) hu
      rw [mul_sum,mul_sum,← sum_add_distrib] at hr
      refine ne_of_eq_of_ne (sum_congr rfl ?_) hr
      intro a _
      have hb : (∏ j ∈ univ.erase i, g (insert i s) z a j) =
          ∏ j ∈ univ.erase i, g s z a j := by
        apply prod_congr rfl
        intro j hj
        simp [g,(mem_erase.mp hj).1]
      rw [← prod_erase_mul _ _ (mem_univ i),hb]
      rw [show g (insert i s) z a i = α*u^k i a+β*v^k i a by simp [g,W,reflects,k]]
      unfold B
      ring
  simpa [g,W] using hall univ (fun _ => u) (fun _ => hp.1)

def Contract (H : ℂ → Prop) (W : PairW ℂ) :=
  ∀ {A : Type} [Fintype A] (d : ℕ) (w : A → ℂ) (k l : A → ℕ),
    (∀ a, k a ≤ d) → (∀ a, l a ≤ d) →
    (∀ x y, H x → H y → (∑ a, w a * x ^ k a * y ^ l a) ≠ 0) →
    (∑ a, w a * avgK d W (k a) (l a)) ≠ 0

lemma contraction (hc : HasPolar H) (hp : ReflPair H u v) (hab : ‖β‖ < ‖α‖) :
    Contract H (reflects u v α β) := by
  intro B inst d w k l hk hl h
  let p := fun a : B × Bits d × Bits d =>
    w a.1 * ((mass (k a.1) a.2.1:ℂ) * (mass (l a.1) a.2.2:ℂ))
  let x := fun i (a : B × Bits d × Bits d) => a.2.1 i
  let y := fun i (a : B × Bits d × Bits d) => a.2.2 i
  have he (z : Fin d → ℂ) (hz : ∀ i, H (z i)) :
      (∑ a, p a * ∏ i, z i ^ ((x i a).toNat + (y i a).toNat)) ≠ 0 := by
    have hu := polar_pair hc d w k l hk hl h z z hz hz
    rw [Fintype.sum_prod_type]
    refine ne_of_eq_of_ne (sum_congr rfl ?_) hu
    intro a _
    rw [Fintype.sum_prod_type,pol,pol,mul_sum _ _ (w a),sum_mul]
    apply sum_congr rfl
    intro b _
    rw [mul_sum]
    apply sum_congr rfl
    intro c _
    simp only [x,y,p,pow_add,prod_mul_distrib]
    ring
  have hr := refl_contract hp hab p x y he
  rw [Fintype.sum_prod_type] at hr
  refine ne_of_eq_of_ne (sum_congr rfl ?_) hr
  intro a _
  rw [Fintype.sum_prod_type,avgK,mul_sum]
  apply sum_congr rfl
  intro b _
  rw [mul_sum]
  apply sum_congr rfl
  intro c _
  simp only [p,x,y,show ∀ r : ℝ, algebraMap ℝ ℂ r = (r:ℂ) from fun _ => rfl,mul_assoc]

lemma disk_contract (t : ℂ) (ht : ‖t‖ < 1) : Contract Rt (soft t) := by
  have he : soft t = reflects 1 (-1) (1/2) (-t/2) := by
    funext a b
    cases a <;> cases b <;> norm_num [soft,reflects] <;> ring
  rw [he]
  apply contraction rt_polar rt_refl
  rw [norm_div,norm_neg,norm_div,norm_one]
  exact div_lt_div_of_pos_right ht (by norm_num)

lemma unit_above {a b : ℝ} (hb : 0 < b) (ha : b < a) :
    ∃ z : ℂ, Up z ∧ z * conj z = 1 ∧ (z + conj z) * a = 2*b := by
  have hp : 0 < a := hb.trans ha
  have h : 0 < 1 - (b/a)^2 := by
    have h1 := (div_lt_one hp).mpr ha
    nlinarith [div_pos hb hp]
  refine ⟨⟨b/a,Real.sqrt (1-(b/a)^2)⟩,Real.sqrt_pos.mpr h,?_,?_⟩
  · rw [Complex.mul_conj,Complex.normSq_apply]
    norm_cast
    simp only [← pow_two,Real.sq_sqrt h.le]
    ring
  · rw [Complex.add_conj,← Complex.ofReal_mul]
    change ((2*(b/a)*a:ℝ):ℂ) = _
    rw [mul_assoc,div_mul_cancel₀ _ hp.ne',Complex.ofReal_mul,Complex.ofReal_ofNat]

lemma reflected_soft {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    ∃ z a : ℂ, Up z ∧ a ≠ 0 ∧ soft (t:ℂ) = reflects z (conj z) a (conj a) := by
  obtain ⟨z,hz,hn,hm⟩ := unit_above (a:=(1+t)/2) (b:=(1-t)/2) (by linarith) (by linarith)
  have hd : z - conj z ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have hh := congrArg Complex.im he
    rw [Complex.conj_im] at hh
    unfold Up at hz
    linarith
  let b : ℂ := (1-(t:ℂ))/2
  let a : ℂ := (1+(t:ℂ))/2
  have hb : conj b = b := by simp [b,map_ofNat]
  have ha : conj a = a := by simp [a,map_ofNat]
  have hm' : (z + conj z)*a = 2*b := by simpa [a,b] using hm
  let A := (a - b * conj z)/(z - conj z)
  have hc : conj A = (b * z - a)/(z - conj z) := by
    simp only [A,map_div₀,map_sub,map_mul,hb,ha,starRingEnd_self_apply]
    rw [← neg_sub z,← neg_sub (b*z) a,neg_div_neg_eq]
  have e0 : A + conj A = b := by rw [hc]; unfold A; field_simp; ring
  have e1 : A*z + conj A*conj z = a := by rw [hc]; unfold A; field_simp; ring
  have e2 : A*z^2 + conj A*(conj z)^2 = b := by
    calc
      _ = (z+conj z)*(A*z + conj A*conj z) - z*conj z*(A+conj A) := by ring
      _ = _ := by rw [e1,hm',hn,e0]; ring
  have hp : b ≠ 0 := by
    apply div_ne_zero _ (by norm_num)
    exact sub_ne_zero.mpr (by exact_mod_cast h1.ne')
  refine ⟨z,A,hz,fun h => hp (by simp [← e0,h]),?_⟩
  funext i j
  cases i <;> cases j <;> norm_num [soft,reflects]
  · exact e0.symm
  · exact e1.symm
  · exact e1.symm
  · exact e2.symm

lemma approx_contract {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    ∃ W : ℝ → PairW ℂ, W 0 = soft (t:ℂ) ∧ (∀ x y, Continuous fun s => W s x y) ∧
      ∀ s, 0 < s → Contract Up (W s) := by
  obtain ⟨z,a,hz,ha,he⟩ := reflected_soft h0 h1
  refine ⟨fun s => reflects z (conj z) ((1+(s:ℂ))*a) (conj a),by simp [he],?_,?_⟩
  · intro x y
    unfold reflects
    fun_prop
  · intro s hs
    apply contraction up_polar (up_refl z hz)
    rw [Complex.norm_conj,norm_mul,← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (by linarith : 0 < 1+s)]
    exact lt_mul_of_one_lt_left (norm_pos_iff.mpr ha) (by linarith)

end HKV
