import HKV28.Local
import HKV28.Double

open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

open Polynomial Filter Topology
open scoped ComplexConjugate

open HKV.Path

lemma compare_changes {f g f' g' : ℝ → ℝ} {t : ℝ} (ht : 0 < t) (h1 : t < 1)
    (hf : ∀ x ∈ Set.Icc 0 t, HasDerivAt f (f' x) x)
    (hg : ∀ x ∈ Set.Icc 0 t, HasDerivAt g (g' x) x)
    {b : ℝ} (hb : 0 ≤ b)
    (he : ∀ x ∈ Set.Ioo 0 t, |f' x - g' x| ≤ b) :
    |(f t - f 0) - (g t - g 0)| ≤ b := by
  have h (x : ℝ) (hx : x ∈ Set.Icc 0 t) :
      HasDerivAt (fun y => f y - g y) (f' x - g' x) x :=
    (hf x hx).sub (hg x hx)
  obtain ⟨x,hx,hr⟩ := exists_hasDerivAt_eq_slope _ (fun y => f' y - g' y) ht
    (fun y hy => (h y hy).continuousAt.continuousWithinAt)
    (fun y hy => h y (Set.Ioo_subset_Icc_self hy))
  have hh := he x hx
  rw [hr,sub_zero,abs_div,abs_of_pos ht,div_le_iff₀ ht] at hh
  rw [show f t - f 0 - (g t - g 0) = (f t - g t)-(f 0 - g 0) by ring]
  exact hh.trans (mul_le_of_le_one_right hb h1.le)

variable {E S A : Type} [DecidableEq E] [DecidableEq S]

def remote (π : Wiring E S) (L : ℕ) (p : Port E S) (U : Finset (Port E S)) :=
  ∀ q ∈ U, L < level π L p.2 q.2

def lifted (π : Wiring E S) (L : ℕ) (x : S) (u : S × Bool) := level π L x u.1

lemma radial_lift (π : Wiring E S) (L : ℕ) (x : S) (U : Finset (Port E S)) :
    Radial (cross π U) (lifted π L x) :=
  fun e u => radial_level π L x e u.1

lemma lift_patch {π : Wiring E S} {x : S} {U V : Finset (Port E S)}
    {L : ℕ} (hc : ∀ e y, level π L x y ≤ L → ((e,y) ∈ U ↔ (e,y) ∈ V))
    (a : Port E (S × Bool) → ℝ) (b : Bool) (R : ℕ) (hR : R ≤ L) :
    Nonempty (Patch (cross π U) (cross π V) (lifted π L x) (lifted π L x) a a (x,b) (x,b) R) := by
  refine ⟨⟨Subtype.val,Subtype.val_injective,interior_range _ _,fun _ => rfl,
    fun _ _ => rfl,⟨⟨(x,b),by simp [lifted]⟩,rfl,rfl⟩,?_⟩⟩
  intro e i hi
  have he : lifted π L x (cross π U e i.val) ≤ R :=
    (radial_lift π L x U e i.val).2.trans hi
  refine ⟨⟨_,he⟩,rfl,?_⟩
  change cross π V e i.val = cross π U e i.val
  simp only [cross,Equiv.coe_fn_mk,toggle]
  simp only [hc e i.val.1 (i.property.trans hR)]

namespace Net

variable [Fintype E] [Fintype S] [Fintype A] [Nonempty A] (G : Net E A) {π : Wiring E S}
    {U V : Finset (Port E S)} {p : Port E S} {x : S} {t : ℝ} {d : ℕ}

omit [Nonempty A] in
lemma local_cross (h : G.sound) (ht : 0 < t) (h1 : t < 1)
    (hc : ∀ e y, level π (2*d) x y ≤ 2*d → ((e,y) ∈ U ↔ (e,y) ∈ V))
    (a : Port E (S × Bool) → ℝ) (ha : ∀ q, a q ∈ Set.Icc 0 t)
    (hbase : ∀ q, q.2.1 ≠ x → a q = t)
    (e : E) (b : Bool) :
    |G.slopeP (cross π U) a (e,x,b) - G.slopeP (cross π V) a (e,x,b)| ≤ G.eps t d := by
  have hav (q) : |a q| ≤ t := by rw [abs_of_nonneg (ha q).1]; exact (ha q).2
  have hb (q : Port E (S × Bool)) (hq : lifted π (2*d) x q.2 ≠ 0) : a q = t :=
    hbase q (by intro he; apply hq; simp [lifted,he])
  exact G.local_slope (x:=(x,b)) (y:=(x,b)) h (radial_lift π _ _ U) (radial_lift π _ _ V) h1
    (abs_of_pos ht).le hav hav hb hb (level_self _ _ _) (level_self _ _ _) e d
    (fun n hn => lift_patch hc a b (2*n+1) (by omega))

lemma port_change (h : G.sound) (ht : 0 < t) (h1 : t < 1)
    (hc : ∀ e y, level π (2*d) x y ≤ 2*d → ((e,y) ∈ U ↔ (e,y) ∈ V))
    (a : Port E (S × Bool) → ℝ) (ha : ∀ q, a q ∈ Set.Icc 0 t)
    (hbase : ∀ q, q.2.1 ≠ x → a q = t)
    (e : E) (b : Bool) (he : a (e,x,b) = t) :
    |(Real.log (G.Z (cross π U) a) -
      Real.log (G.Z (cross π U) (Function.update a (e,x,b) 0))) -
     (Real.log (G.Z (cross π V) a) -
      Real.log (G.Z (cross π V) (Function.update a (e,x,b) 0)))| ≤ G.eps t d := by
  let u := fun y => Function.update a (e,x,b) y
  have hh (y : ℝ) (hy : y ∈ Set.Icc 0 t) (q) : u y q ∈ Set.Icc 0 t := by
    by_cases hq : q = (e,x,b)
    · simpa only [u,hq,Function.update_self] using hy
    · simpa only [u,Function.update_of_ne hq] using ha q
  have hp (W) (y : ℝ) (hy : y ∈ Set.Icc 0 t) : 0 < G.Z (cross π W) (u y) :=
    G.Z_pos _ _ (fun q => (hh _ hy q).1) (fun q => (hh _ hy q).2.trans_lt h1)
  have hd (W) (y : ℝ) (hy : y ∈ Set.Icc 0 t) :
      HasDerivAt (fun v => Real.log (G.Z (cross π W) (u v)))
        (G.slopeP (cross π W) (u y) (e,x,b)) y :=
    G.logZ_port _ _ _ _ (hp W y hy)
  have he' (y : ℝ) (_hy : y ∈ Set.Ioo 0 t) (q : Port E (S × Bool)) (hne : q.2.1 ≠ x) : u y q = t := by
    rw [show u y q = a q from Function.update_of_ne (by intro e'; apply hne; rw [e']) _ _]
    exact hbase _ hne
  have hcmp := compare_changes ht h1 (hd U) (hd V) (G.eps_nonneg ht.le h1 d)
    (fun y hy => G.local_cross h ht h1 hc (u y) (hh y (Set.Ioo_subset_Icc_self hy)) (he' y hy) e b)
  have hut : u t = a := by rw [show u t = Function.update a (e,x,b) t from rfl,← he,Function.update_eq_self]
  rw [hut] at hcmp
  exact hcmp

def off (t : ℝ) (p : Port E S) : Port E (S × Bool) → ℝ :=
   Function.update (Function.update (fun _ => t) (upPort p true) 0) (upPort p false) 0

def gain (π : Wiring E S) (U : Finset (Port E S)) (t : ℝ) (p : Port E S) :=
  Real.log (G.Zt (cross π U) t) - Real.log (G.Z (cross π U) (off t p))

lemma gain_compare (h : G.sound) (ht : 0 < t) (h1 : t < 1)
    (hc : ∀ e y, level π (2*d) p.2 y ≤ 2*d → ((e,y) ∈ U ↔ (e,y) ∈ V)) :
    |G.gain π U t p - G.gain π V t p| ≤ 2 * G.eps t d := by
  let a := Function.update (fun _ : Port E (S × Bool) => t) (upPort p true) 0
  have ha (q) : a q ∈ Set.Icc 0 t := by
    by_cases he : q = upPort p true
    · simp [a,he,ht.le]
    · rw [show a q = t from Function.update_of_ne he _ _]
      exact ⟨ht.le,le_rfl⟩
  have hb (q : Port E (S × Bool)) (he : q.2.1 ≠ p.2) : a q = t :=
    Function.update_of_ne (show q ≠ upPort p true from fun hq => he (by rw [hq];rfl)) _ _
  have ht' := G.port_change h ht h1 hc (fun _ => t) (fun _ => ⟨ht.le,le_rfl⟩)
    (fun _ _ => rfl) p.1 true rfl
  have hf := G.port_change h ht h1 hc a ha hb p.1 false
    (Function.update_of_ne (by simp [upPort]) _ _)
  rw [abs_le] at ht' hf
  unfold gain Zt off upPort
  unfold a upPort at hf
  rw [abs_le]
  constructor <;> linarith only [ht'.1,ht'.2,hf.1,hf.2]

omit [Nonempty A] in
lemma off_eq (t : ℝ) (U : Finset (Port E S)) (π : Wiring E S) (p : Port E S) :
    G.Z (cross π (insert p U)) (off t p) = G.Z (cross π U) (off t p) := by
  rw [Z_real,Z_real]
  apply sum_congr rfl
  intro a _
  congr 1
  apply prod_congr rfl
  rintro ⟨e,y,b⟩ _
  by_cases hp : (e,y) = p
  · subst p
    have he : off t (e,y) (e,y,b) = 0 := by cases b <;> simp [off,upPort]
    rw [he]
    exact (kernel_zero (G.out_le _ _) (G.inc_le _ _ _)).trans
      (kernel_zero (G.out_le _ _) (G.inc_le _ _ _)).symm
  · simp only [portW,inc,cross_apply,toggle,mem_insert,hp,false_or]

lemma add_switch (h : G.sound) (ht : 0 < t) (h1 : t < 1) (hr : remote π (2*d) p U) :
    Real.log (G.Zt (cross π (insert p U)) t) - Real.log (G.Zt (cross π U) t) ≤ 4*G.eps t d := by
  have hc (e y) (hy : level π (2*d) p.2 y ≤ 2*d) : (e,y) ∉ U :=
    fun he => (not_lt_of_ge hy) (hr (e,y) he)
  have h0 := G.gain_compare (π:=π) (U:=U) (V:=∅) (p:=p) (d:=d) h ht h1 (by
    intro e y hy; simp [hc e y hy])
  have h2 := G.gain_compare (π:=π) (U:=insert p U) (V:={p}) (p:=p) (d:=d) h ht h1 (by
    intro e y hy; simp [hc e y hy])
  have hs : Real.log (G.Zt (cross π {p}) t) ≤ Real.log (G.Zt (cross π ∅) t) := by
    apply Real.log_le_log (G.Zt_pos _ ht.le h1)
    rw [Zt_parallel]
    exact G.single_switch π h p ht h1
  have hi : G.Z (cross π {p}) (off t p) = G.Z (cross π ∅) (off t p) := G.off_eq t ∅ π p
  rw [abs_le] at h0 h2
  unfold gain at h0 h2
  rw [G.off_eq t U π p,hi] at h2
  linarith only [h0.1,h2.2,hs]

end Net

def separated (π : Wiring E S) (L : ℕ) (U : Finset (Port E S)) :=
  ∀ p ∈ U, ∀ q ∈ U, q ≠ p → L < level π L p.2 q.2

omit [DecidableEq E] [DecidableEq S] in
lemma separated_mono {π : Wiring E S} {L : ℕ} {U V : Finset (Port E S)}
    (h : separated π L U) (hs : V ⊆ U) : separated π L V :=
  fun p hp q hq => h p (hs hp) q (hs hq)

namespace Net
variable [Fintype E] [Fintype S] [Fintype A] [Nonempty A] (G : Net E A) {π : Wiring E S}
    {U : Finset (Port E S)} {t : ℝ} {d : ℕ}

theorem many_switches (h : G.sound) (ht : 0 < t) (h1 : t < 1) (hr : separated π (2*d) U) :
    Real.log (G.Zt (cross π U) t) ≤ 2 * Real.log (G.Zt π t) + U.card * (4*G.eps t d) := by
  induction U using Finset.induction_on with
  | empty => simp [Zt_parallel,Real.log_pow]
  | @insert p U hp ih =>
    have hsub := subset_insert p U
    have hh := ih (separated_mono hr hsub)
    have hu : remote π (2*d) p U := fun q hq =>
      hr p (mem_insert_self _ _) q (hsub hq) (fun he => hp (he ▸ hq))
    rw [card_insert_of_notMem hp,Nat.cast_add,Nat.cast_one]
    linarith only [G.add_switch h ht h1 hu,hh]

end Net
end HKV
