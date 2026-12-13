import Schrijver.Separation

/-! # Reduction to preconnected graphs and the forward equality direction -/
noncomputable section
open Finset
open scoped Classical
namespace Schrijver
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s : V → Prop}

omit [Fintype V] in
theorem clique_iff_two_step : CliqueComponents G ↔
    ∀ i j k, G.Adj i j → G.Adj j k → i ≠ k → G.Adj i k := by
  constructor
  · exact fun h i j k e f => h _ _ (e.reachable.trans f.reachable)
  · intro h i k path
    rw [SimpleGraph.reachable_iff_reflTransGen] at path
    induction path with
    | refl => exact fun n => (n rfl).elim
    | @tail j k _ a ih =>
      intro hik
      by_cases he : i = j
      · exact he.symm ▸ a
      · exact h _ _ _ (ih he) a hik

omit [Fintype V] in
theorem clique_iff_top (hc : G.Preconnected) : CliqueComponents G ↔ G = ⊤ := by
  constructor
  · intro h
    ext i j
    rw [SimpleGraph.top_adj]
    exact ⟨fun e => e.ne, h _ _ (hc i j)⟩
  · rintro rfl i j _; exact (SimpleGraph.top_adj i j).mpr

namespace ClosedPart
omit [Fintype V] in
theorem cliques (_h : ClosedPart G s) (cg : CliqueComponents G) :
    CliqueComponents (part G s) := by
  rw [clique_iff_two_step] at cg ⊢
  intro i j k e f nk
  exact cg i.val j.val k.val e f (fun z => nk (Subtype.ext z))

omit [Fintype V] in
theorem cliques_split (h : ClosedPart G s) :
    CliqueComponents G ↔ CliqueComponents (part G s) ∧ CliqueComponents (part G fun i => ¬s i) := by
  refine ⟨fun c => ⟨h.cliques c,h.comp.cliques c⟩,?_⟩
  rintro ⟨a,b⟩
  rw [clique_iff_two_step] at a b ⊢
  intro i j k e f ne
  by_cases hj : s j
  · exact a ⟨i,h e.symm hj⟩ ⟨j,hj⟩ ⟨k,h f hj⟩ e f (fun z => ne (congrArg Subtype.val z))
  · exact b ⟨i,h.comp e.symm hj⟩ ⟨j,hj⟩ ⟨k,h.comp f hj⟩ e f (fun z => ne (congrArg Subtype.val z))

theorem sharp [DecidablePred s] (h : ClosedPart G s) (ev : EvenDegrees G)
    (x : Sharp (part G s)) (y : Sharp (part G fun i => ¬ s i)) : Sharp G := by
  have tx := target_pos (h.even ev)
  have ty := target_pos (h.comp.even ev)
  rw [Sharp, h.epsilon_split, Nat.cast_mul, h.target_split, h.cliques_split, ← x.2, ← y.2]
  refine ⟨mul_le_mul x.1 y.1 (by positivity) tx.le, ?_⟩
  constructor
  · intro he
    constructor
    · exact x.1.eq_or_lt.resolve_right (fun lt => (ne_of_lt
        ((mul_le_mul_of_nonneg_left y.1 (by positivity)).trans_lt
          (mul_lt_mul_of_pos_right lt ty))) he)
    · exact y.1.eq_or_lt.resolve_right (fun lt => (ne_of_lt
        ((mul_le_mul_of_nonneg_right x.1 (by positivity)).trans_lt
          (mul_lt_mul_of_pos_left lt tx))) he)
  · exact fun e => congrArg₂ (· * ·) e.1 e.2

end ClosedPart

/-- Any hereditary family can be dealt with one connected component at a time. -/
theorem by_components (P : ∀ (W : Type) [Fintype W], SimpleGraph W → Prop)
    (hered : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (p : W → Prop)
      [DecidablePred p], ClosedPart H p → P W H → P _ (part H p))
    (main : ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
      H.Preconnected → EvenDegrees H → P W H → Sharp H)
    (ev : EvenDegrees G) (hp : P V G) : Sharp G := by
  suffices hx : ∀ n : ℕ, ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
      Fintype.card W = n → EvenDegrees H → P W H → Sharp H from hx _ _ G rfl ev hp
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W inst H he heven hin
    by_cases hc : H.Preconnected
    · exact main W H hc heven hin
    unfold SimpleGraph.Preconnected at hc
    push Not at hc
    obtain ⟨i,j,hij⟩ := hc
    let p := H.Reachable i
    have hpart : ClosedPart H p := fun _ _ e hx => SimpleGraph.Reachable.trans hx e.reachable
    have hi : p i := .rfl
    have h₁ : Fintype.card {x // p x} < n := he ▸ Fintype.card_subtype_lt (p:=p) (x:=j) hij
    have h₂ : Fintype.card {x // ¬p x} < n := he ▸
      Fintype.card_subtype_lt (p:=fun x => ¬p x) (x:=i) (not_not.mpr hi)
    exact hpart.sharp heven
      (ih _ h₁ _ _ rfl (hpart.even heven) (hered W H p hpart hin))
      (ih _ h₂ _ _ rfl (hpart.comp.even heven) (hered W H _ hpart.comp hin))

theorem sharp_of_cliques (ev : EvenDegrees G) (c : CliqueComponents G) : Sharp G := by
  refine by_components (fun _ _ H => CliqueComponents H)
    (fun _ _ _ _ _ h hx => h.cliques hx) ?_ ev c
  intro W inst H hc _ hh
  rw [(clique_iff_top hc).mp hh]
  exact sharp_complete W

theorem equality_of_cliques (ev : EvenDegrees G) (c : CliqueComponents G) :
    (epsilon G : ℝ) = target G :=
  (sharp_of_cliques ev c).2.mpr c

end Schrijver
