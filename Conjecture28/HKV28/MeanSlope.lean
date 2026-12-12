import HKV28.Improve

open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

open Polynomial Filter Topology
open scoped ComplexConjugate

open HKV.Path
variable {E A S T : Type} [Fintype E] [Fintype A] [Fintype S] [Fintype T]

def avg (f : S → ℝ) := (∑ x, f x) / sheets S

lemma avg_le [Nonempty S] {f g : S → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun x _ => h x)) (sheets_pos S).le

lemma avg_const [Nonempty S] (a : ℝ) : avg (fun _ : S => a) = a := by
  rw [avg,sum_const,card_univ,nsmul_eq_mul,div_eq_iff (sheets_pos S).ne']
  exact mul_comm _ _

lemma avg_add (f g : S → ℝ) : avg (fun x => f x + g x) = avg f + avg g := by
  simp only [avg,sum_add_distrib,add_div]

lemma avg_sub (f g : S → ℝ) : avg (fun x => f x - g x) = avg f - avg g := by
  simp only [avg,sum_sub_distrib,sub_div]

lemma avg_abs [Nonempty S] {f g : S → ℝ} (h : ∀ x, |f x| ≤ g x) : |avg f| ≤ avg g := by
  rw [avg,abs_div,abs_of_pos (sheets_pos S)]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun x _ => h x)) (sheets_pos S).le

lemma avg_compare [Nonempty S] [Nonempty T] (f a : S → ℝ) (g b : T → ℝ)
    (c : ℝ) (h : ∀ x y, |f x - g y| ≤ c + a x + b y) :
    |avg f - avg g| ≤ c + avg a + avg b := by
  have ha (x : S) : |f x - avg g| ≤ c + a x + avg b := by
    have hh := avg_abs (f:=fun y => f x - g y) (g:=fun y => c + a x + b y) (h x)
    rwa [avg_sub,avg_const,avg_add,avg_const] at hh
  have hb := avg_abs (f:=fun x => f x - avg g) (g:=fun x => c + a x + avg b) ha
  rwa [avg_sub,avg_const,avg_add,avg_add,avg_const,avg_const] at hb

variable [DecidableEq E] [DecidableEq S] [DecidableEq T] [Nonempty S] [Nonempty T]

def penalty (π : Wiring E S) (L : ℕ) (b : ℝ) (x : S) :=
  if x ∈ poor π L then 2*b else 0

lemma avg_penalty (π : Wiring E S) (L : ℕ) {b η : ℝ} (hb : 0 ≤ b) (hs : sparsity π L ≤ η) :
    avg (penalty π L b) ≤ 2*b * sizeW E L * η := by
  have hN := sheets_pos S
  have hh : ((poor π L).card:ℝ) ≤ (bad π L).card * (sizeW E L:ℝ) := by
    exact_mod_cast poor_bound π L
  have h0 := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*b * (sizeW E L:ℝ))
  refine le_trans ?_ h0
  rw [avg]; unfold penalty sparsity
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hh hb]

namespace Net
variable (G : Net E A) (π : Wiring E S) (σ : Wiring E T) {t v η : ℝ}

def rate (π : Wiring E S) (v : ℝ) :=
  ∑ e, avg (fun x => G.slopeP π (fun _ => v) (e,x))

omit [Nonempty S] in
lemma rate_deriv [Nonempty A] (hv : 0 ≤ v) (hu : v < 1) :
    HasDerivAt (G.press π) (G.rate π v) v := by
  have hh := (G.logZt_deriv π hv hu).div_const (sheets S)
  rw [Fintype.sum_prod_type,sum_div] at hh
  exact hh

omit [Nonempty S] [Nonempty T] in
lemma rate_aux (h : G.sound) (h1 : t < 1) (hv : |v| ≤ t) (d : ℕ)
    (e : E) (x : S) (y : T) :
    |G.slopeP π (fun _ => v) (e,x) - G.slopeP σ (fun _ => v) (e,y)| ≤
      G.eps t d + penalty π (4*d+3) (G.B t) x + penalty σ (4*d+3) (G.B t) y := by
  have hb := G.B_nonneg h1
  have he := G.eps_nonneg ((abs_nonneg v).trans hv) h1 d
  have ha := (abs_sub _ _).trans (add_le_add (G.slope_bound π h (a:=fun _ => v)
    h1 (fun _ => hv) (e,x)) (G.slope_bound σ h (a:=fun _ => v) h1 (fun _ => hv) (e,y)))
  simp only [penalty,mem_poor]
  split <;> split
  · linarith
  · linarith
  · linarith
  · next hx hy =>
    simpa only [add_zero] using G.good_slope h h1 hv e d (not_not.mp hx) (not_not.mp hy)

def rateError (t : ℝ) (d : ℕ) (η : ℝ) :=
  (Fintype.card E:ℝ) * (G.eps t d + 4 * G.B t * sizeW E (4*d+3) * η)

lemma rate_compare (h : G.sound) (h1 : t < 1) (hv : |v| ≤ t) (d : ℕ)
    (hx : sparsity π (4*d+3) ≤ η) (hy : sparsity σ (4*d+3) ≤ η) :
    |G.rate π v - G.rate σ v| ≤ G.rateError t d η := by
  unfold rate rateError
  rw [← sum_sub_distrib,← card_univ,← nsmul_eq_mul,← sum_const]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro e _
  refine (avg_compare _ _ _ _ _ (G.rate_aux π σ h h1 hv d e)).trans ?_
  linarith only [avg_penalty _ _ (G.B_nonneg h1) hx,avg_penalty _ _ (G.B_nonneg h1) hy]

end Net
end HKV
