import HKV28.Bits
import HKV28.Polar

open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

open Polynomial Filter Topology
open scoped ComplexConjugate

/-! Symmetric multi-affine polarization, including empty groups. -/

variable {A : Type} [Fintype A] {d : ℕ}

def pol (k : ℕ) (z : Fin d → ℂ) :=
    ∑ s : Bits d, (mass k s:ℂ) * ∏ i, z i ^ (s i).toNat

lemma pol_cons (k : ℕ) (z : Fin (d+1) → ℂ) :
    pol k z = ∑ b : Bool, (headMass (d+1) k b:ℂ) * z 0 ^ b.toNat *
      pol (k-b.toNat) (fun i : Fin d => z i.succ) := by
  rw [pol,← (Fin.consEquiv (fun _ : Fin (d+1) => Bool)).sum_comp,
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro b _
  rw [pol,mul_sum]
  apply sum_congr rfl
  intro s _
  change (mass k (bcons b s) : ℂ) *
    (∏ i, z i ^ (bcons b s i).toNat) = _
  rw [Fin.prod_univ_succ,mass_cons,Complex.ofReal_mul,bcons_zero]
  simp only [bcons_succ]
  ring

lemma mass_total_C {k : ℕ} (hk : k ≤ d) :
    ∑ s : Bits d, (mass k s:ℂ) = 1 := by rw [← Complex.ofReal_sum,mass_sum hk,Complex.ofReal_one]

lemma pol_diag {k : ℕ} (hk : k ≤ d) (x : ℂ) :
    pol k (fun _ : Fin d => x) = x^k := by
  rw [pol]
  calc
    _ = ∑ s : Bits d, (mass k s:ℂ) * x ^ k := by
      apply sum_congr rfl
      intro s _
      by_cases h : wt s = k
      · unfold wt at h; rw [prod_pow_eq_pow_sum,h]
      · simp [mass_of_ne h]
    _ = _ := by rw [← sum_mul,mass_total_C hk,one_mul]

lemma pol_scale (k : ℕ) (z : Fin d → ℂ) (x : ℂ) :
    pol k (fun i => x*z i) = x^k * pol k z := by
  rw [pol,pol,mul_sum]
  apply sum_congr rfl
  intro s _
  by_cases h : wt s = k
  · simp only [mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum]
    unfold wt at h
    rw [h]; ring
  · simp [mass_of_ne h]

lemma split_mono (d k : ℕ) (x y : ℂ) :
    (∑ b : Bool, (headMass d k b:ℂ) * y ^ b.toNat * x ^ (k-b.toNat)) =
      mix d k x y := by
  rw [Fintype.sum_bool]
  simp only [headMass, if_true, Bool.false_eq_true, if_false, Bool.toNat_true,
    Bool.toNat_false, pow_one,pow_zero, Nat.sub_zero,Complex.ofReal_div,Complex.ofReal_natCast,
    mul_one,mix]
  ring

lemma polar_mix' {d : ℕ} (hd : 0 < d) (w : A → ℂ) (k : A → ℕ)
    (hk : ∀ a, w a ≠ 0 → k a ≤ d)
    (h : ∀ z, Up z → (∑ a, w a * z^(k a)) ≠ 0)
    {x y : ℂ} (hx : Up x) (hy : Up y) :
    (∑ a, w a * mix d (k a) x y) ≠ 0 := by
  have hs : ∀ z, Up z → (∑ a, w a * z^(min (k a) d)) ≠ 0 := by
    intro z hz
    refine ne_of_eq_of_ne (sum_congr rfl ?_) (h z hz)
    intro a _
    by_cases h0 : w a = 0
    · simp [h0]
    · rw [min_eq_left (hk a h0)]
  refine ne_of_eq_of_ne (sum_congr rfl ?_)
    (polar_mix hd w (fun a => min (k a) d) (fun _ => min_le_right _ _) hs hx hy)
  intro a _
  by_cases h0 : w a = 0
  · simp [h0]
  · rw [min_eq_left (hk a h0)]

lemma polar_up (d : ℕ) (w : A → ℂ) (k : A → ℕ)
    (hk : ∀ a, w a ≠ 0 → k a ≤ d)
    (h : ∀ x, Up x → (∑ a, w a * x ^ k a) ≠ 0)
    (z : Fin d → ℂ) (hz : ∀ i, Up (z i)) :
    (∑ a, w a * pol (k a) z) ≠ 0 := by
  induction d generalizing A with
  | zero =>
    have he := h Complex.I (by simp [Up])
    refine ne_of_eq_of_ne (sum_congr rfl ?_) he
    intro a _
    by_cases h0 : w a = 0
    · simp [h0]
    · rw [show z = (fun _ => Complex.I) from funext fun i => Fin.elim0 i,pol_diag (hk a h0)]
  | succ d ih =>
    let v := fun x : A × Bool => w x.1 * ((headMass (d+1) (k x.1) x.2:ℂ) * z 0 ^ x.2.toNat)
    let l := fun x : A × Bool => k x.1 - x.2.toNat
    have hl : ∀ x, v x ≠ 0 → l x ≤ d := by
      intro x hx
      exact residual_le (hk x.1 (left_ne_zero_of_mul hx)) x.2
        (Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul (right_ne_zero_of_mul hx)))
    have hs : ∀ x, Up x → (∑ a, v a * x ^ l a) ≠ 0 := by
      intro x hx
      rw [Fintype.sum_prod_type]
      refine ne_of_eq_of_ne (sum_congr rfl ?_) (polar_mix' (Nat.succ_pos d) w k hk h hx (hz 0))
      intro a _
      simp only [v,l,← split_mono,mul_sum,mul_assoc]
    have hp := ih v l hl hs (fun i => z i.succ) (fun i => hz i.succ)
    rw [Fintype.sum_prod_type] at hp
    refine ne_of_eq_of_ne (sum_congr rfl ?_) hp
    intro a _
    simp only [pol_cons, v,l, mul_sum,mul_assoc]

lemma polar_rt (d : ℕ) (w : A → ℂ) (k : A → ℕ) (hk : ∀ a, w a ≠ 0 → k a ≤ d)
    (h : ∀ x, Rt x → (∑ a, w a * x ^ k a) ≠ 0)
    (z : Fin d → ℂ) (hz : ∀ i, Rt (z i)) :
    (∑ a, w a * pol (k a) z) ≠ 0 := by
  let v := fun a => w a * (-Complex.I)^k a
  have hs : ∀ x, Up x → (∑ a, v a * x ^ k a) ≠ 0 := by
    intro x hx
    have hh := h (-Complex.I*x) (by simpa [Up,Rt] using hx)
    simpa only [v,mul_pow,mul_assoc] using hh
  have hp := polar_up d v k (fun a ha => hk a (left_ne_zero_of_mul ha)) hs
    (fun i => Complex.I * z i) (fun i => disk_up (hz i))
  refine ne_of_eq_of_ne (sum_congr rfl ?_) hp
  intro a _
  rw [pol_scale]
  unfold v
  rw [mul_assoc,← mul_assoc _ _ (pol _ _),← mul_pow,neg_mul,Complex.I_mul_I,neg_neg,one_pow,one_mul]

def HasPolar (H : ℂ → Prop) : Prop :=
  ∀ {B : Type} [Fintype B] (d : ℕ) (w : B → ℂ) (k : B → ℕ),
    (∀ b, w b ≠ 0 → k b ≤ d) →
    (∀ x, H x → (∑ b, w b * x ^ k b) ≠ 0) →
    ∀ z : Fin d → ℂ, (∀ i, H (z i)) → (∑ b, w b * pol (k b) z) ≠ 0

lemma up_polar : HasPolar Up := @polar_up
lemma rt_polar : HasPolar Rt := @polar_rt

lemma polar_pair {H : ℂ → Prop} (hp : HasPolar H) (d : ℕ) (w : A → ℂ) (k l : A → ℕ)
    (hk : ∀ a, k a ≤ d) (hl : ∀ a, l a ≤ d)
    (h : ∀ x y, H x → H y → (∑ a, w a * x ^ k a * y ^ l a) ≠ 0)
    (z u : Fin d → ℂ) (hz : ∀ i, H (z i)) (hu : ∀ i, H (u i)) :
    (∑ a, w a * pol (k a) z * pol (l a) u) ≠ 0 := by
  apply hp d (fun a => w a * pol (k a) z) l (fun a _ => hl a) _ u hu
  intro y hy
  have hs := hp d (fun a => w a * y ^ l a) k (fun a _ => hk a) (fun x hx =>
    ne_of_eq_of_ne (sum_congr rfl fun _ _ => mul_right_comm _ _ _) (h x y hx hy)) z hz
  exact ne_of_eq_of_ne (sum_congr rfl fun _ _ => mul_right_comm _ _ _) hs

end HKV
