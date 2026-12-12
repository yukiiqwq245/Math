import HKV28.Inputs
import HKV28.ContractAll
import HKV28.KernelTP

open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

open Polynomial Filter Topology
open scoped ComplexConjugate

/-! An S-sheeted cover consists of one permutation per group. -/

abbrev Wiring (E S : Type) := E → Perm S
abbrev Port (E S : Type) := E × S

def identityW (E S : Type) : Wiring E S := fun _ => Equiv.refl S

namespace Net
variable {E S A : Type} [Fintype E] [Fintype S] [Fintype A] (G : Net E A)

def width (p : Port E S) := G.q p.1
def out (p : Port E S) (a : S → A) := G.x p.1 (a p.2)
def inc (π : Wiring E S) (p : Port E S) (a : S → A) := G.q p.1 - G.y p.1 (a (π p.1 p.2))
def base (a : S → A) := ∏ i, G.w (a i)

omit [Fintype E] [Fintype S] [Fintype A] in
lemma out_le (p : Port E S) (a : S → A) : G.out p a ≤ G.width p := G.bx _ _
omit [Fintype E] [Fintype S] [Fintype A] in
lemma inc_le (π : Wiring E S) (p : Port E S) (a : S → A) : G.inc π p a ≤ G.width p :=
  Nat.sub_le _ _
omit [Fintype E] [Fintype A] in
lemma base_pos (a : S → A) : 0 < G.base a := prod_pos fun _ _ => G.pos _

variable [DecidableEq S] (π : Wiring E S)

def evalCover (z u : Port E S → ℂ) :=
    ∑ a : S → A, (G.base a:ℂ) * ∏ p : Port E S, z p ^ G.out p a * u p ^ G.inc π p a

def portW {R : Type} [Field R] [Algebra ℝ R] (t : R) (p : Port E S) (a : S → A) :=
    kernel (G.width p) t (G.out p a) (G.inc π p a)

def Z {R : Type} [Field R] [Algebra ℝ R] (t : Port E S → R) :=
    ∑ a, algebraMap ℝ R (G.base a) * ∏ p, G.portW π (t p) p a

def Zt (t : ℝ) := G.Z π (fun _ => t)

lemma evalCover_eq (z u : Port E S → ℂ) :
    G.evalCover π z u = ∏ i : S, G.valAt (fun e => z (e,i)) (fun e => u (e,(π e).symm i)) := by
  rw [evalCover]
  simp only [valAt]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro a _
  have he (e : E) : (∏ i, u (e,(π e).symm i) ^ (G.q e - G.y e (a i))) =
      ∏ i, u (e,i) ^ G.inc π (e,i) a := by
    rw [← Equiv.prod_comp (π e) (fun i => u (e,(π e).symm i) ^ (G.q e - G.y e (a i)))]
    simp [inc]
  rw [Fintype.prod_prod_type]
  simp only [base,Complex.ofReal_prod,prod_mul_distrib,out]
  rw [prod_comm (f:=fun i e => z (e,i) ^ G.x e (a i)),
      prod_comm (f:=fun i e => u (e,(π e).symm i) ^ (G.q e - G.y e (a i)))]
  simp_rw [he]

lemma evalCover_ne {H : ℂ → Prop} (h : G.avoids H) (z u : Port E S → ℂ)
    (hz : ∀ i, H (z i)) (hu : ∀ i, H (u i)) : G.evalCover π z u ≠ 0 := by
  rw [evalCover_eq]
  exact prod_ne_zero_iff.mpr fun _ _ => h _ _ (fun _ => hz _) (fun _ => hu _)

lemma Z_real (t : Port E S → ℝ) :
    G.Z π t = ∑ a, G.base a * ∏ p, G.portW π (t p) p a := by simp [Z]

lemma Z_cast (t : Port E S → ℝ) :
    ((G.Z π t : ℝ):ℂ) = G.Z π (fun p => (t p:ℂ)) := by
  rw [Z_real]
  simp only [Z,portW,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_prod,ofReal_ker,
    show ∀ r : ℝ, algebraMap ℝ ℂ r = (r:ℂ) from fun _ => rfl]

omit [DecidableEq S] [Fintype S] [Fintype E] [Fintype A] in
lemma port_pos (p : Port E S) (a : S → A) {t : ℝ} (ht : 0 ≤ t) (hu : t < 1) :
    0 < G.portW π t p a := kernel_pos (G.out_le p a) (G.inc_le π p a) ht hu

lemma Z_pos [Nonempty A] (t : Port E S → ℝ) (ht : ∀ p, 0 ≤ t p) (hu : ∀ p, t p < 1) :
    0 < G.Z π t := by
  rw [Z_real]
  exact sum_pos (fun a _ => mul_pos (G.base_pos _) (prod_pos fun p _ =>
    G.port_pos π p a (ht p) (hu p))) univ_nonempty

lemma Zt_pos [Nonempty A] {t : ℝ} (ht : 0 ≤ t) (hu : t < 1) : 0 < G.Zt π t :=
  G.Z_pos π _ (fun _ => ht) (fun _ => hu)

theorem Z_disk (h : G.sound) (t : Port E S → ℂ) (ht : ∀ p, ‖t p‖ < 1) :
    G.Z π t ≠ 0 := by
  have he := mixed_ne G.width (fun p => soft (t p)) G.out (G.inc π)
    (fun a => (G.base a:ℂ)) G.out_le (G.inc_le π) (fun i => disk_contract _ (ht i))
    (G.evalCover_ne π h.2) univ (fun _ => 1) (fun _ => 1)
    (by simp [Rt]) (by simp [Rt])
  simpa [mixed,Z,portW,kernel,show ∀ r : ℝ, algebraMap ℝ ℂ r = (r:ℂ) from fun _ => rfl] using he

variable [DecidableEq E]

def cutW (t : ℝ) (p : Port E S) (a : S → A) :=
  G.base a * ∏ j ∈ univ.erase p, G.portW π t j a

def cutComp (W : PairW ℂ) (p : Port E S) (a : S → A) :=
  (G.base a:ℂ) * ∏ j ∈ univ.erase p,
    avgK (G.width j) W (G.out j a) (G.inc π j a)

omit [Fintype A] in
lemma cut_pos (p : Port E S) (a : S → A) {t : ℝ} (ht : 0 ≤ t) (hu : t < 1) :
    0 < G.cutW π t p a :=
  mul_pos (G.base_pos a) (prod_pos fun j _ => G.port_pos π j a ht hu)

omit [Fintype A] in
lemma cut_cast (t : ℝ) (p : Port E S) (a : S → A) :
    G.cutComp π (soft (t:ℂ)) p a = (G.cutW π t p a:ℂ) := by
  simp only [cutComp,cutW,portW,Complex.ofReal_mul,Complex.ofReal_prod,ofReal_ker]
  rfl

lemma cutComp_bi (h : G.sound) (p : Port E S) (W : PairW ℂ) (hW : Contract Up W) :
    Bi (G.out p) (G.inc π p) (G.cutComp π W p) := by
  intro x y hx hy
  have he := mixed_ne G.width (fun _ => W) G.out (G.inc π)
    (fun a => (G.base a:ℂ)) G.out_le (G.inc_le π) (fun _ => hW)
    (G.evalCover_ne π h.1) (univ.erase p) (fun _ => x) (fun _ => y)
    (fun _ => hx) (fun _ => hy)
  refine ne_of_eq_of_ne (sum_congr rfl ?_) he
  intro a _
  rw [← prod_erase_mul _ _ (mem_univ p)]
  let f := mixed G.width (fun _ => W) G.out (G.inc π) (univ.erase p)
      (fun _ => x) (fun _ => y) a
  have hb : (∏ j ∈ univ.erase p, f j) = ∏ j ∈ univ.erase p,
      avgK (G.width j) W (G.out j a) (G.inc π j a) := by
    apply prod_congr rfl
    intro j hj
    exact if_pos hj
  have hc : f p = x ^ G.out p a * y ^ G.inc π p a := if_neg (notMem_erase p _)
  unfold f at hb hc
  rw [hb,hc]
  simp only [cutComp,mul_assoc]

theorem cut_bi [Nonempty A] (h : G.sound) (p : Port E S)
    {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    Bi (G.out p) (G.inc π p) (fun a => (G.cutW π t p a:ℂ)) := by
  obtain ⟨W,hW0,hc,hW⟩ := approx_contract ht hu
  have he : Bi (G.out p) (G.inc π p) (G.cutComp π (W 0) p) := by
    refine bi_lim _ _ (p:=fun t => G.cutComp π (W t) p)
      (fun t h0 => G.cutComp_bi π h p _ (hW t h0)) ?_ ?_
    · intro a
      exact continuous_const.mul (continuous_finsetProd _ fun _ _ => avgK_cont _ _ _ hc)
    · simp_rw [hW0,cut_cast]
      rw [← Complex.ofReal_sum]
      exact Complex.ofReal_ne_zero.mpr (sum_pos (fun a _ => G.cut_pos π p a ht.le hu) univ_nonempty).ne'
  rw [hW0] at he
  exact (show G.cutComp π (soft (t:ℂ)) p = (fun a => (G.cutW π t p a:ℂ))
    from funext (G.cut_cast π t p)) ▸ he

def cutM (t : ℝ) (p : Port E S) :=
  entry (G.out p) (G.inc π p) (G.cutW π t p)

lemma cutM_pos (p : Port E S) {t : ℝ} (ht : 0 ≤ t) (hu : t < 1)
    (i : ℕ) (hi : i ≤ G.width p) (j : ℕ) (hj : j ≤ G.width p) :
    0 < G.cutM π t p i j := by
  refine entry_pos _ _ _ (fun a => G.cut_pos π p a ht hu) _ _ ?_
  obtain ⟨a,hx,hy⟩ := G.full p.1 i hi (G.width p - j) (Nat.sub_le _ _)
  exact ⟨fun _ => a,hx,by
    change G.width p - G.y p.1 a = j
    rw [hy,Nat.sub_sub_self hj]⟩

theorem cut_anti [Nonempty A] (h : G.sound) (p : Port E S) {t : ℝ}
    (ht : 0 < t) (hu : t < 1) : AntiTP (G.width p) (G.cutM π t p) :=
  bi_anti (k:=G.out p) (l:=G.inc π p) (w:=G.cutW π t p)
    (G.out_le p) (G.inc_le π p) (G.cut_bi π h p ht hu) (G.cutM_pos π p ht.le hu)

end Net
end HKV
