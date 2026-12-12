import HKV28.Balls

open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

namespace Path

variable {E S T : Type} (π : E → Perm S) (σ : E → Perm T)

abbrev Node (L : ℕ) (x : S) (R : ℕ) := {s : S // level π L x s ≤ R}

variable {L R : ℕ} {x : S} {y : T}

def code (hR : R ≤ L) (a : Node π L x R) : Word E :=
  (level_witness π (a.property.trans hR)).choose

lemma code_length (hR : R ≤ L) (a : Node π L x R) :
    (code π hR a).length = level π L x a.val :=
  (level_witness π (a.property.trans hR)).choose_spec.1

lemma code_le (hR : R ≤ L) (a : Node π L x R) :
    (code π hR a).length ≤ R := (code_length π hR a).trans_le a.property

lemma code_walk (hR : R ≤ L) (a : Node π L x R) : walk π x (code π hR a) = a.val :=
  (level_witness π (a.property.trans hR)).choose_spec.2

def via (hR : R ≤ L) (y : T) (a : Node π L x R) := walk σ y (code π hR a)

lemma via_le (hR : R ≤ L) (y : T) (a : Node π L x R) :
    level σ L y (via π σ hR y a) ≤ level π L x a.val :=
  (level_le σ (L:=L) (x:=y) (w:=code π hR a) rfl).trans_eq (code_length π hR a)

variable [DecidableEq E] [DecidableEq S] [DecidableEq T]

omit [DecidableEq T] in
lemma via_word (hR : R ≤ L) (h : GoodAt π L x) (a : Node π L x R) (w : Word E)
    (hw : R+w.length ≤ L) (he : walk π x w = a.val) (y : T) :
    via π σ hR y a = walk σ y w :=
  agrees π σ h y ((Nat.add_le_add_right (code_le π hR a) _).trans hw)
    ((code_walk π hR a).trans he.symm)

omit [DecidableEq S] in
lemma via_inj (hR : R ≤ L) (hL : R+R ≤ L) (hy : GoodAt σ L y) :
    Function.Injective (via π σ (x:=x) hR y) := by
  intro a b he
  have hh := agrees σ π hy x (v:=code π hR a) (w:=code π hR b)
    ((Nat.add_le_add (code_le _ _ _) (code_le _ _ _)).trans hL) he
  rw [code_walk,code_walk] at hh
  exact Subtype.ext hh

omit [DecidableEq S] in
lemma via_level (hR : R ≤ L) (hL : R+R ≤ L) (hy : GoodAt σ L y) (a : Node π L x R) :
    level σ L y (via π σ hR y a) = level π L x a.val := by
  have h := via_le π σ hR y a
  refine le_antisymm h ?_
  obtain ⟨w,hw,he⟩ := level_witness σ (h.trans (a.property.trans hR))
  have hg := agrees σ π hy x (v:=w) (w:=code π hR a)
    ((Nat.add_le_add (hw.trans_le (h.trans a.property)) (code_le π hR a)).trans hL) he
  rw [code_walk] at hg
  exact (level_le π hg).trans_eq hw

omit [DecidableEq T] in
lemma via_range (hR : R ≤ L) (hL : R+R ≤ L) (h : GoodAt π L x) (y z : T) :
    z ∈ Set.range (via π σ (x:=x) hR y) ↔ level σ L y z ≤ R := by
  constructor
  · rintro ⟨a,rfl⟩
    exact (via_le π σ hR y a).trans a.property
  · intro hz
    obtain ⟨w,hw,he⟩ := level_witness σ (hz.trans hR)
    have hw' := hw.trans_le hz
    have hx : level π L x (walk π x w) ≤ R := (level_le π rfl).trans hw'
    exact ⟨⟨_,hx⟩, (via_word π σ hR h _ w ((Nat.add_le_add_left hw' R).trans hL)
      rfl y).trans he⟩

omit [DecidableEq T] in
lemma via_step (hR : R ≤ L) (hL : R+R+1 ≤ L) (h : GoodAt π L x)
    (a b : Node π L x R) (e : E) (he : π e a.val = b.val) (y : T) :
    σ e (via π σ hR y a) = via π σ hR y b := by
  have hw : R+(code π hR a ++ [(e,true)]).length ≤ L := by
    have := code_le π hR a
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have ht := via_word π σ hR h b _ hw (by simp [code_walk,he]) y
  rw [walk_append,walk_one,step_t] at ht
  exact ht.symm

end Path
end HKV
