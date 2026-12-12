import HKV28.Network
import HKV28.Quota

open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

/-! Two independent lists of stars form the state of one sheet. -/

lemma prod_sum_coordinate {I : Type} [Fintype I] [DecidableEq I] {A : I → Type} [∀ i, Fintype (A i)]
    (p : (i : I) → A i → ℝ) (hp : ∀ i, ∑ a, p i a = 1) (i : I) (f : A i → ℝ) :
    (∑ a : (i : I) → A i, (∏ j, p j (a j)) * f (a i)) =
      ∑ a, p i a * f a := by
  let b := fun j (a : A j) => p j a * if h : j = i then f (h ▸ a) else 1
  have hb (a : (i : I) → A i) : (∏ j, b j (a j)) = (∏ j, p j (a j)) * f (a i) := by
    simp only [b,prod_mul_distrib]
    congr 1
    rw [prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  simp_rw [← hb]
  rw [← Fintype.prod_sum, prod_eq_single i]
  · simp [b]
  · intro j _ hj; simp [b,hj,hp]
  · simp

variable {n r s : ℕ}

abbrev Profile (r : ℕ) (C : Sq n ℕ) := (i : Fin n) → Star r (C i)

def loads {C : Sq n ℕ} (x : Profile r C) : Sq n ℕ := fun i => count (x i)
def shifts {C : Sq n ℕ} (s : ℕ) (x : Profile r C) : Sq n ℕ :=
  fun i j => idx s (C i j) (loads x i j)
def freq {C : Sq n ℕ} (x : Profile r C) := ∏ i, mult (x i)
def lawProfile {C : Sq n ℕ} (s : ℕ) (x : Profile r C) := ∏ i, starProb s (x i)

lemma loads_le {C : Sq n ℕ} (x : Profile r C) (i j : Fin n) : loads x i j ≤ C i j :=
  (x i).property j

lemma shifts_le {C : Sq n ℕ} (s : ℕ) (x : Profile r C) (i j : Fin n) :
    shifts s x i j ≤ wd r s (C i j) :=
  idx_le (le_min (loads_le x i j) (comp_le (x i).val j))

lemma decode {C : Sq n ℕ} (h : ∀ i, ∑ j, C i j = r+s)
    (x : Profile r C) (i j : Fin n) :
    shifts s x i j + (C i j - s) = loads x i j :=
  idx_add (star_bound (h i) (x i) j).1

lemma profile_full {C : Sq n ℕ} (h : ∀ i, ∑ j, C i j = r+s)
    (i j : Fin n) (k : ℕ) (hk : k ≤ wd r s (C i j)) :
    ∃ x : Profile r C, shifts s x i j = k := by
  let b : Profile r C := fun i => Classical.choice (star_nonempty (h i))
  obtain ⟨y,hy⟩ := star_full (h i) j k hk
  exact ⟨Function.update b i y,by simp [shifts,loads,hy]⟩

lemma freq_pos {C : Sq n ℕ} (x : Profile r C) : 0 < freq x :=
  prod_pos fun _ _ => star_pos _

lemma lawProfile_eq {C : Sq n ℕ} (s : ℕ) (x : Profile r C) :
    lawProfile s x = (freq x : ℝ) / normJ r s ^ n := by
  simp [lawProfile,starProb,freq,prod_div_distrib]

lemma lawProfile_sum {C : Sq n ℕ} (h : ∀ i, ∑ j, C i j = r+s) :
    ∑ x : Profile r C, lawProfile s x = 1 := by
  unfold lawProfile
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun i _ => star_total (h i)

lemma profile_marginal {C : Sq n ℕ} (h : ∀ i, ∑ j, C i j = r+s) (i j : Fin n)
    (k : ℕ) (hk : k ≤ wd r s (C i j)) :
    (∑ x : Profile r C, if shifts s x i j = k then lawProfile s x else 0) =
      law r s (C i j) (k + (C i j - s)) := by
  have hb := decode_le (rowBound (h i) j) hk
  have ht := prod_sum_coordinate (fun i (x : Star r (C i)) => starProb s x)
      (fun u => star_total (h u)) i
      (fun a => if count a j = k + (C i j - s) then (1:ℝ) else 0)
  simp only [mul_ite,mul_one,mul_zero] at ht
  rw [← star_law (h i) j _ (by omega), ← ht]
  apply sum_congr rfl
  intro x _
  have he : shifts s x i j = k ↔ count (x i) j = k + (C i j - s) := by
    have hx := decode h x i j
    change shifts s x i j + _ = count (x i) j at hx
    omega
  rw [if_congr he rfl rfl]
  rfl

abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev State (r s : ℕ) (C : Sq n ℕ) := Profile r C × Profile s (trans C)

namespace Model

variable (r s : ℕ) (C : Table n (r+s))

def cap (e : Cell n) := C.val e.1 e.2
def q (e : Cell n) := wd r s (cap r s C e)
def X (e : Cell n) (a : State r s C.val) := shifts s a.1 e.1 e.2
def Y (e : Cell n) (a : State r s C.val) := q r s C e - shifts r a.2 e.2 e.1
def U (e : Cell n) (i : ℕ) := factor r (cap r s C e)
    (i + (cap r s C e - s)) / adjust r s (cap r s C e)
def V (e : Cell n) (j : ℕ) := factor s (cap r s C e)
    (q r s C e - j + (cap r s C e - r))
def P (e : Cell n) (i : ℕ) := law r s (cap r s C e) (i + (cap r s C e - s))
def prob (a : State r s C.val) := lawProfile s a.1 * lawProfile r a.2
def weight (a : State r s C.val) := prob r s C a *
    ∏ e, U r s C e (X r s C e a) * V r s C e (Y r s C e a)

lemma hrow (i) : ∑ j, C.val i j = r+s := C.property.1 i
lemma hcol (j) : ∑ i, trans C.val j i = s+r := (C.property.2 j).trans (Nat.add_comm r s)
lemma cap_le (e : Cell n) : cap r s C e ≤ r+s := rowBound (hrow r s C e.1) e.2

lemma xp (e : Cell n) (a : State r s C.val) : X r s C e a ≤ q r s C e :=
  shifts_le s a.1 e.1 e.2
lemma yp (e : Cell n) (a : State r s C.val) : Y r s C e a ≤ q r s C e := Nat.sub_le _ _
lemma bcol (e : Cell n) (b : Profile s (trans C.val)) :
    shifts r b e.2 e.1 ≤ q r s C e := by
  rw [q,wd_symm]
  exact shifts_le r b e.2 e.1

lemma xy_full (e : Cell n) (i : ℕ) (hi : i ≤ q r s C e) (j : ℕ) (hj : j ≤ q r s C e) :
    ∃ a, X r s C e a = i ∧ Y r s C e a = j := by
  obtain ⟨x,hx⟩ := profile_full (hrow r s C) e.1 e.2 _ hi
  have hb : q r s C e - j ≤ wd s r (trans C.val e.2 e.1) := by
    rw [wd_symm]; exact Nat.sub_le _ _
  obtain ⟨y,hy⟩ := profile_full (hcol r s C) e.2 e.1 _ hb
  exact ⟨(x,y),hx,by change q r s C e - shifts r y _ _ = j; rw [hy,Nat.sub_sub_self hj]⟩

lemma prob_pos (a : State r s C.val) : 0 < prob r s C a := by
  rw [prob, lawProfile_eq,lawProfile_eq]
  exact mul_pos (div_pos (Nat.cast_pos.mpr (freq_pos _)) (pow_pos (J_pos _ _) _))
    (div_pos (Nat.cast_pos.mpr (freq_pos _)) (pow_pos (J_pos _ _) _))

lemma U_pos (e i) : 0 < U r s C e i := div_pos (factor_pos _ _ _) (adjust_pos _ _ _)
lemma V_pos (e i) : 0 < V r s C e i := factor_pos _ _ _

def G : Net (Cell n) (State r s C.val) where
  q := q r s C
  x := X r s C
  y := Y r s C
  w := weight r s C
  bx := xp r s C
  by' := yp r s C
  pos a := mul_pos (prob_pos r s C a)
    (prod_pos fun _ _ => mul_pos (U_pos r s C _ _) (V_pos r s C _ _))
  full := xy_full r s C

lemma Dpos : 0 < ((r+s).choose r) ^ (2*n) := pow_pos (Nat.choose_pos (Nat.le_add_right _ _)) _

lemma prob_eq (a : State r s C.val) :
    prob r s C a = ((freq a.1 * freq a.2 : ℕ) : ℝ) / (((r+s).choose r ^ (2*n) : ℕ) : ℝ) := by
  rw [prob,lawProfile_eq,lawProfile_eq,J_symm s r,Nat.cast_mul, Nat.cast_pow]
  change _ = _ / normJ r s ^ (2*n)
  rw [mul_comm (2:ℕ),pow_mul,pow_two,div_mul_div_comm]

lemma prob_total : (∑ a, prob r s C a) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [prob,← mul_sum,lawProfile_sum (hcol r s C), mul_one,lawProfile_sum (hrow r s C)]

lemma freq_total : (∑ a : State r s C.val, freq a.1 * freq a.2) =
     (r+s).choose r ^ (2*n) := by
  have h := prob_total r s C
  simp_rw [prob_eq] at h
  rw [← sum_div,← Nat.cast_sum,div_eq_iff (Nat.cast_ne_zero.mpr
    (Dpos (n:=n) r s).ne'), one_mul] at h
  exact_mod_cast h

lemma left (e : Cell n) (i : ℕ) (hi : i ≤ q r s C e) :
    (∑ a, if X r s C e a = i then prob r s C a else 0) = P r s C e i := by
  rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ (profile_marginal (hrow r s C) e.1 e.2 i hi)
  apply sum_congr rfl
  intro x _
  by_cases he : shifts s x e.1 e.2 = i <;>
    simp [X,prob,he,← mul_sum, lawProfile_sum (hcol r s C)]

lemma right (e : Cell n) (i : ℕ) (hi : i ≤ q r s C e) :
    (∑ a, if Y r s C e a = i then prob r s C a else 0) = P r s C e i := by
  have he (a : State r s C.val) :
      Y r s C e a = i ↔ shifts r a.2 e.2 e.1 = q r s C e - i := by
    have := bcol r s C e a.2
    unfold Y
    omega
  simp_rw [he]
  rw [Fintype.sum_prod_type, sum_comm]

  have hb : q r s C e - i ≤ wd s r (trans C.val e.2 e.1) := by rw [wd_symm]; exact Nat.sub_le _ _
  trans (∑ x : Profile s (trans C.val), if shifts r x e.2 e.1 = q r s C e - i then lawProfile r x else 0)
  · apply sum_congr rfl
    intro x _
    by_cases hx : shifts r x e.2 e.1 = q r s C e - i <;>
      simp [prob,hx,← sum_mul,lawProfile_sum (hrow r s C)]
  rw [profile_marginal (hcol r s C) _ _ _ hb,P]
  have H := cap_le r s C e
  change law s r (cap r s C e) (q r s C e - i + (cap r s C e - r)) = _
  unfold q at *
  unfold wd at *
  apply law_symm <;> omega

lemma balance (e : Cell n) (i : ℕ) (hi : i ≤ q r s C e) :
    P r s C e i * U r s C e i * V r s C e i = bin (q r s C e) i := by
  have H := cap_le r s C e
  unfold P U V q
  unfold q wd at hi
  have he : i + (cap r s C e - s) + (wd r s (cap r s C e) - i + (cap r s C e - r)) =
      cap r s C e := by unfold wd; omega
  rw [edge_balance he (by omega) (by unfold wd; omega),idx,Nat.add_sub_cancel]

def calibrated : Calib (G r s C) where
  h a := freq a.1 * freq a.2
  D := (r+s).choose r ^ (2*n)
  Dpos := Dpos r s
  hpos a := mul_pos (freq_pos _) (freq_pos _)
  total := freq_total r s C
  px := P r s C
  u := U r s C
  v := V r s C
  upos := U_pos r s C
  vpos := V_pos r s C
  left e i hi := by
    rw [← left r s C e i hi]
    refine sum_congr ?_ ?_
    · ext a; simp
    · intro a _; rw [prob_eq]; rfl
  right e i hi := by
    rw [← right r s C e i hi]
    refine sum_congr ?_ ?_
    · ext a; simp
    · intro a _; rw [prob_eq]; rfl
  balance := balance r s C
  weights a := by simp only [G,weight,prob_eq]
end Model
end HKV
