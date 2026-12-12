import HKV28.Packing

open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

/-! A short-walk potential on the base of a double lift. -/
namespace Path
variable {E S : Type} [DecidableEq E] [DecidableEq S] (π : Wiring E S)
    (U : Finset (Port E S))

lemma walk_proj (x : S) (b : Bool) (w : Word E) :
    (walk (cross π U) (x,b) w).1 = walk π x w := by
  induction w generalizing x b with
  | nil => rfl
  | cons a w ih => rcases a with ⟨e,u⟩; cases u <;> simp only
      [walk_cons,step_t,step_f,cross_apply,cross_symm,ih]

lemma walk_preserve (x : S) (b : Bool) (w : Word E)
    (h : ∀ q ∈ used π x w, q ∉ U) :
    walk (cross π U) (x,b) w = (walk π x w,b) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    have ha := h _ (mem_insert_self _ _)
    have hw := ih (step π x a) (fun p hp => h _ (mem_insert_of_mem hp))
    rcases a with ⟨e,u⟩
    cases u <;> simp only [port_t,port_f] at ha <;>
      simpa only [walk_cons,step_t,step_f,cross_apply,cross_symm,toggle,if_neg ha] using hw

def hit (p : Port E S) (w : Word E) : ℝ :=
  if walk π p.2 w = π p.1 p.2 then 1 else 0

lemma hit_le (p : Port E S) (b : Bool) (w : Word E) :
    hit (cross π U) (upPort p b) w ≤ hit π p w := by
  unfold hit
  split
  · next he =>
    have hh := congrArg Prod.fst he
    simp only [upPort,cross_apply,walk_proj] at hh
    rw [if_pos hh]
  · split <;> norm_num

variable [Fintype E] [Fintype S]

def flaws (L : ℕ) := ∑ p : Port E S, ∑ w ∈ words L, hit π p w

lemma flaws_nonneg (L : ℕ) : 0 ≤ flaws π L :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by unfold hit; split <;> norm_num

lemma lose_one {L R : ℕ} (hl : L ≤ R) (hs : U ⊆ bad π L) (hr : separated π R U)
    (p : Port E S) (b : Bool) :
    (if p ∈ U then (1:ℝ) else 0) ≤
      (∑ w ∈ words L, hit π p w) - ∑ w ∈ words L, hit (cross π U) (upPort p b) w := by
  rw [← sum_sub_distrib]
  have hnn (w : Word E) (_ : w ∈ words L) := sub_nonneg.mpr (hit_le π U p b w)
  split
  · next hp =>
    obtain ⟨w,hw,he,hu⟩ := (mem_bad _ _ _).mp (hs hp)
    refine le_trans ?_ (single_le_sum hnn ((mem_words w L).mpr hw))
    have ha : ∀ q ∈ used π p.2 w, q ∉ U := by
      intro q hq huq
      have hn : q ≠ p := fun h => hu (h ▸ hq)
      exact (hr p hp q huq hn).not_ge (((used_reach π R p.2 w hq).trans hw).trans hl)
    have hn : b ≠ !b := by cases b <;> decide
    simp [hit,upPort,walk_preserve π U p.2 b w ha,he,toggle,hp,hn]
  · exact sum_nonneg hnn

theorem flaws_drop {L R : ℕ} (hl : L ≤ R) (hs : U ⊆ bad π L) (hr : separated π R U) :
    flaws (cross π U) L + 2 * U.card ≤ 2 * flaws π L := by
  let f (p : Port E (S × Bool)) := ∑ w ∈ words L, hit (cross π U) p w
  have ha (b : Bool) :
      (U.card : ℝ) ≤ flaws π L - ∑ p : Port E S, f (upPort p b) := by
    have he := sum_le_sum (s:=univ) (fun p _ => lose_one π U hl hs hr p b)
    simp only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
      mul_one,sum_sub_distrib] at he
    exact he
  have hb : flaws (cross π U) L =
      (∑ p : Port E S, f (upPort p true)) + ∑ p : Port E S, f (upPort p false) := by
    change (∑ p, f p) = _
    rw [← (Equiv.prodAssoc E S Bool).sum_comp f,Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool,sum_add_distrib]
    rfl
  linarith only [ha true,ha false,hb]

end Path
end HKV
