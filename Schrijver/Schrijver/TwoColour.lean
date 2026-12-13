import Schrijver.Port

/-! # Two pairings admit a common alternating colouring -/
noncomputable section
namespace Schrijver.Port
open Real Finset
open scoped Classical

variable {V : Type} {p q : V → V} {S : Finset V}

def orbit (f : V → V) (x : V) : Set V :=
  {y | ∃ i : ℕ, (f^[i]) x = y ∨ (f^[i]) y = x}

theorem orbit_refl (f : V → V) (x : V) : x ∈ orbit f x := ⟨0,Or.inl rfl⟩

theorem orbit_step {f : V → V} (hf : Function.Injective f) (x : V) :
    orbit f (f x) = orbit f x := by
  ext y
  constructor
  · rintro ⟨n,h|h⟩
    · exact ⟨n+1,Or.inl (by rw [Function.iterate_succ_apply,h])⟩
    · cases n with
      | zero =>
        have hh : y = f x := h
        exact ⟨1,Or.inl hh.symm⟩
      | succ n =>
        rw [Function.iterate_succ_apply'] at h
        exact ⟨n,Or.inr (hf h)⟩
  · rintro ⟨n,h|h⟩
    · cases n with
      | zero =>
        have hh : x = y := h
        exact ⟨1,Or.inr (congrArg f hh.symm)⟩
      | succ n =>
        rw [Function.iterate_succ_apply] at h
        exact ⟨n,Or.inl h⟩
    · exact ⟨n+1,Or.inr (by rw [Function.iterate_succ_apply',h])⟩

theorem no_return (hp : Pairs S p) (hq : Pairs S q) (n : ℕ) {x : V} (hx : x ∈ S) :
    ((p ∘ q)^[n]) x ≠ q x := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    rcases n with _|(_|m)
    · exact ((hq.move x).mpr hx).symm
    · exact (hp.move _).mpr (hq.member hx)
    · intro h
      rw [Function.iterate_succ_apply',Function.comp_apply,
        Function.iterate_succ_apply] at h
      have h1 := congrArg p h
      rw [hp.inv] at h1
      have h2 := congrArg q h1
      rw [hq.inv] at h2
      exact ih m (by omega) (hp.member (hq.member hx)) h2

theorem orbit_ne (hp : Pairs S p) (hq : Pairs S q) {x : V} (hx : x ∈ S) :
    orbit (p ∘ q) x ≠ orbit (p ∘ q) (q x) := by
  intro he
  have hu := orbit_refl (p ∘ q) (q x)
  rw [← he] at hu
  obtain ⟨n,h|h⟩ := hu
  · exact no_return hp hq n hx h
  · exact no_return hp hq n (hq.member hx) (h.trans (hq.inv x).symm)

def select (s : Set (Set V)) : Set V :=
  if h : ∃ c, c ∈ s then Classical.choose h else ∅

def chooseSide (a b : Set V) : Prop := select {a,b} = a

theorem chooseSide_rev {a b : Set V} (h : a ≠ b) : chooseSide b a ↔ ¬chooseSide a b := by
  unfold chooseSide
  have hm : select {a,b} ∈ ({a,b} : Set (Set V)) := by
    have hh : ∃ c : Set V, c ∈ ({a,b} : Set (Set V)) := ⟨a,by simp⟩
    rw [select,dif_pos hh]
    exact Classical.choose_spec hh
  rw [Set.pair_comm b a]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm
  rcases hm with he|he
  · simp [he,h]
  · simp [he,h.symm]

theorem two_colour (hp : Pairs S p) (hq : Pairs S q) :
    ∃ c : V → Prop, ∀ x ∈ S, (c (p x) ↔ ¬c x) ∧ (c (q x) ↔ ¬c x) := by
  let f := p ∘ q
  have hi : Function.Injective f := hp.inv.injective.comp hq.inv.injective
  refine ⟨fun x => chooseSide (orbit f x) (orbit f (q x)),?_⟩
  intro x hx
  have hh := chooseSide_rev (orbit_ne hp hq hx)
  have he (y : V) : orbit f (p y) = orbit f (q y) := by
    have h := orbit_step hi (q y)
    rwa [show f (q y) = p y by simp only [f,Function.comp_apply,hq.inv y]] at h
  dsimp only
  rw [← he (p x),hp.inv,hq.inv,he x]
  exact ⟨hh,hh⟩

end Schrijver.Port
