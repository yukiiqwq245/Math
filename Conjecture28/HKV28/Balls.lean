import HKV28.Walk

open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

namespace Path

variable {E S T : Type} (π : E → Perm S) (σ : E → Perm T)

def reaches (x y : S) (r : ℕ) := ∃ w : Word E, w.length ≤ r ∧ walk π x w = y
lemma reaches_rev {x y : S} {r : ℕ} (h : reaches π x y r) : reaches π y x r := by
  obtain ⟨w,hw,rfl⟩ := h
  exact ⟨rev w,by simpa using hw,walk_rev _ _ _⟩

lemma cap_ex (L : ℕ) (x y : S) : ∃ r, reaches π x y r ∨ r = L+1 := ⟨L+1,Or.inr rfl⟩

def level (L : ℕ) (x y : S) := Nat.find (cap_ex π L x y)

lemma level_bound (L : ℕ) (x y : S) : level π L x y ≤ L+1 :=
  Nat.find_min' (cap_ex π L x y) (Or.inr rfl)

lemma level_le {L : ℕ} {x y : S} {w : Word E} (h : walk π x w = y) :
    level π L x y ≤ w.length := Nat.find_min' (cap_ex π L x y) (Or.inl ⟨w,le_rfl,h⟩)

lemma level_witness {L : ℕ} {x y : S} (h : level π L x y ≤ L) :
    ∃ w : Word E, w.length = level π L x y ∧ walk π x w = y := by
  have he : reaches π x y (level π L x y) ∨ level π L x y = L+1 := Nat.find_spec (cap_ex π L x y)
  obtain ⟨w,hw,hv⟩ := he.resolve_right (by omega)
  exact ⟨w,le_antisymm hw (level_le π hv),hv⟩

@[simp] lemma level_self (L : ℕ) (x : S) : level π L x x = 0 :=
  Nat.eq_zero_of_le_zero (level_le π (w:=[]) rfl)

lemma level_eq_zero {L : ℕ} {x y : S} : level π L x y = 0 ↔ x = y := by
  refine ⟨fun h => ?_,by rintro rfl; simp⟩
  obtain ⟨w,hw,he⟩ := level_witness π (by rw [h]; omega)
  rw [h,List.length_eq_zero_iff] at hw
  subst w
  exact he

lemma level_symm (L : ℕ) (x y : S) : level π L x y = level π L y x := by
  apply le_antisymm
  · rcases (Nat.find_spec (cap_ex π L y x)) with h|h
    · exact Nat.find_min' (cap_ex π L x y) (Or.inl (reaches_rev π h))
    · change level π L y x = _ at h
      rw [h]
      exact level_bound _ _ _ _
  · rcases (Nat.find_spec (cap_ex π L x y)) with h|h
    · exact Nat.find_min' (cap_ex π L y x) (Or.inl (reaches_rev π h))
    · change level π L x y = _ at h
      rw [h]
      exact level_bound _ _ _ _

lemma level_extend (L : ℕ) (x y : S) (a : Letter E) :
    level π L x (step π y a) ≤ level π L x y + 1 := by
  by_cases h : level π L x y ≤ L
  · obtain ⟨w,hw,he⟩ := level_witness π h
    have hb := level_le π (L:=L) (x:=x) (y:=step π y a) (w:=w++[a]) (by simp [he])
    simpa [hw] using hb
  · exact (level_bound _ _ _ _).trans (by omega)

lemma adjacent (L : ℕ) (x y : S) (e : E) :
    level π L x (π e y) ≤ level π L x y + 1 ∧
    level π L x y ≤ level π L x (π e y) + 1 := by
  exact ⟨level_extend π L x y (e,true),by simpa using level_extend π L x (π e y) (e,false)⟩

variable [DecidableEq E] [DecidableEq S]

lemma used_reach (L : ℕ) (x : S) (w : Word E) {p : E × S}
    (h : p ∈ used π x w) : level π L x p.2 ≤ w.length := by
  obtain ⟨v,a,u,rfl,he⟩ := used_decompose π x w p h
  subst p
  have hg := level_le π (L:=L) (x:=x) (w:=v) rfl
  have hh := level_extend π L x (walk π x v) a
  rcases a with ⟨e,b⟩
  cases b <;> simp only [port_f,port_t,List.length_append,List.length_cons,step_f] at * <;> omega

def GoodAt (L : ℕ) (x : S) :=
  ∀ p : E × S, level π L x p.2 ≤ L → ¬ Bad π L p

lemma agrees {L : ℕ} {x : S} (h : GoodAt π L x) (y : T) {v w : Word E}
    (hw : v.length + w.length ≤ L) (he : walk π x v = walk π x w) :
    walk σ y v = walk σ y w := by
  have hl : (v++rev w).length ≤ L := by simpa using hw
  have hp : walk π x (v++rev w) = x := by rw [walk_append,he,walk_rev]
  have hr := transport π σ x (v++rev w) hl le_rfl hp
    (fun p h' => h p ((used_reach π L x _ h').trans hl)) y
  rw [walk_append,walk_back] at hr
  exact hr

section Finite
variable [Fintype E]

def words : ℕ → Finset (Word E)
  | 0 => {[]}
  | d+1 => insert [] (univ.biUnion fun a : Letter E => (words d).image (List.cons a))

lemma mem_words (w : Word E) (L : ℕ) : w ∈ words L ↔ w.length ≤ L := by
  induction L generalizing w with
  | zero => simp [words]
  | succ d ih =>
    cases w with
    | nil => simp [words]
    | cons a w =>
      simp [words,ih]

def ball (L : ℕ) (x : S) := (words L).image (walk π x)

lemma mem_ball (x y : S) (L : ℕ) : y ∈ ball π L x ↔ level π L x y ≤ L := by
  rw [ball,mem_image]
  refine ⟨?_,?_⟩
  · rintro ⟨w,hw,he⟩
    exact (level_le π he).trans ((mem_words w L).mp hw)
  · intro h
    obtain ⟨w,hw,he⟩ := level_witness π h
    exact ⟨w,(mem_words w L).mpr (hw.trans_le h),he⟩

lemma ball_card (x : S) (L : ℕ) : (ball π L x).card ≤ (words (E:=E) L).card :=
  card_image_le

end Finite
end Path
end HKV
