import HKV28.Endpoints
import HKV28.Types

open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

open Polynomial Filter Topology
open scoped ComplexConjugate

open HKV.Types HKV.Path
namespace Calib
variable {E A S : Type} [Fintype E] [Fintype A] [Fintype S]
    [DecidableEq E] [DecidableEq A] [DecidableEq S] {G : Net E A} (c : Calib G)

def countA (k : ℕ) (i : A) := c.h i * k
def pa (i : A) := (c.h i:ℝ)/c.D
def pe (e : E) (i : Fin (G.q e+1)) := c.px e i
def X (G : Net E A) (a : S → A) (e : E) (s : S) : Fin (G.q e+1) :=
  ⟨G.x e (a s), Nat.lt_succ_of_le (G.bx _ _)⟩
def Y (G : Net E A) (a : S → A) (e : E) (s : S) : Fin (G.q e+1) :=
  ⟨G.y e (a s), Nat.lt_succ_of_le (G.by' _ _)⟩

omit [DecidableEq E] [DecidableEq A] in
lemma count_total (k : ℕ) : ∑ i, c.countA k i = c.D * k := by
  simp [countA,← sum_mul,c.total]

omit [DecidableEq E] [DecidableEq A] in
lemma pa_pos (i : A) : 0 < c.pa i :=
  div_pos (Nat.cast_pos.mpr (c.hpos _)) (Nat.cast_pos.mpr c.Dpos)

omit [DecidableEq E] [DecidableEq A] in
lemma pe_pos (e : E) (i : Fin (G.q e+1)) : 0 < c.pe e i := by
  have he := c.balance e i (Nat.le_of_lt_succ i.isLt)
  have hh := bin_pos (Nat.le_of_lt_succ i.isLt)
  rw [← he] at hh
  exact pos_of_mul_pos_left (pos_of_mul_pos_left hh (c.vpos e i).le) (c.upos e i).le

variable {k : ℕ} {a : S → A}

omit [DecidableEq E] [DecidableEq S] in
lemma sum_typed (f : A → ℝ) (ha : hist a = c.countA k) :
    ∑ s, f (a s) = ∑ i, (c.countA k i:ℝ) * f i := by
  rw [← Fintype.sum_fiberwise a (fun s => f (a s)),← ha]
  apply sum_congr rfl
  intro i _
  calc
    _ = ∑ _ : {s // a s = i}, f i := by
      apply sum_congr rfl
      intro s _
      rw [s.property]
    _ = _ := by simp [hist]

omit [DecidableEq S] in
lemma typed_size (ha : hist a = c.countA k) : Fintype.card S = c.D * k :=
  (hist_sum a).symm.trans (by rw [ha,c.count_total])

lemma hist_typed {B : Type} [Fintype B] [DecidableEq B] (f : A → B) (i : B)
    (ha : hist a = c.countA k) :
    (hist (fun s => f (a s)) i:ℝ) =
      (Fintype.card S:ℝ) * ∑ j, if f j = i then c.pa j else 0 := by
  have he := c.sum_typed (fun j => if f j = i then 1 else 0) ha
  have hh : (∑ s, if f (a s) = i then (1:ℝ) else 0) = (hist (fun s => f (a s)) i:ℝ) := by
    simp [hist,Fintype.card_subtype]
  rw [← hh,he,c.typed_size ha,mul_sum]
  apply sum_congr rfl
  intro j _
  have hn : 0 < (c.D:ℝ) := Nat.cast_pos.mpr c.Dpos
  split <;> simp [countA,pa]; field_simp

lemma freq_x (e : E) (ha : hist a = c.countA k) (i : Fin (G.q e+1)) :
    (hist (X G a e) i:ℝ) = (Fintype.card S:ℝ) * c.pe e i := by
  unfold pe
  rw [← c.left e i (Nat.le_of_lt_succ i.isLt)]
  simpa only [X,pa,Fin.ext_iff] using! c.hist_typed
    (fun j => (⟨G.x e j, Nat.lt_succ_of_le (G.bx e j)⟩ : Fin (G.q e+1))) i ha

lemma freq_y (e : E) (ha : hist a = c.countA k) (i : Fin (G.q e+1)) :
    (hist (Y G a e) i:ℝ) = (Fintype.card S:ℝ) * c.pe e i := by
  unfold pe
  rw [← c.right e i (Nat.le_of_lt_succ i.isLt)]
  simpa only [Y,pa,Fin.ext_iff] using! c.hist_typed
    (fun j => (⟨G.y e j, Nat.lt_succ_of_le (G.by' e j)⟩ : Fin (G.q e+1))) i ha

lemma marginals (e : E) (ha : hist a = c.countA k) : hist (X G a e) = hist (Y G a e) := by
  funext i
  exact Nat.cast_injective (R:=ℝ) ((c.freq_x e ha i).trans (c.freq_y e ha i).symm)

lemma pe_sum [Nonempty S] (e : E) (ha : hist a = c.countA k) : ∑ i, c.pe e i = 1 := by
  have hN : 0 < (Fintype.card S:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply mul_left_cancel₀ hN.ne'
  rw [mul_one,mul_sum]
  simp_rw [← c.freq_x e ha]
  exact_mod_cast hist_sum (X G a e)

omit [DecidableEq E] [DecidableEq A] [DecidableEq S] in
lemma pa_eq [Nonempty S] (hs : Fintype.card S = c.D * k) : c.pa = prob S (c.countA k) := by
  have hn := Fintype.card_pos (α:=S)
  rw [hs] at hn
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left hn)
  have hd : 0 < (c.D:ℝ) := Nat.cast_pos.mpr c.Dpos
  funext i
  simp only [pa,prob,countA,hs,Nat.cast_mul]
  field_simp

omit [DecidableEq E] [DecidableEq S] in
lemma many_same (ha : hist a = c.countA k) (x : S) :
    k ≤ (univ.filter (fun y => a y = a x)).card := by
  have he := congrFun ha (a x)
  simp only [hist,Fintype.card_subtype,countA] at he
  rw [he]
  exact Nat.le_mul_of_pos_left k (c.hpos _)

end Calib
end HKV
