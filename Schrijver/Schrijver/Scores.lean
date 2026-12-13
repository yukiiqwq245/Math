import Schrijver.Transport

/-! # A score recurrence for labelled tournaments

A row assigns an outdegree to every labelled vertex. Removing a vertex
records its outgoing neighbours as a Boolean vector. This is a bijection
even when the requested scores are infeasible.
-/
noncomputable section
namespace Schrijver.Score
open Finset
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]

abbrev Realization (t : V → ℕ) :=
  {p : V → Finset V // Directs ⊤ p ∧ ∀ i, (p i).card = t i}

def count (t : V → ℕ) : ℕ := Nat.card (Realization t)

omit [Fintype V] in
theorem count_card (t : V → ℕ) [Fintype (Realization t)] :
    count t = Fintype.card (Realization t) := Nat.card_eq_fintype_card

theorem regular (k : ℕ) (h : Fintype.card V = k+k+1) :
    count (fun _ : V => k) = tournament (k+k+1) := by
  rw [← h, ← complete_eq V]
  have hp : (fun p : V → Finset V => Directs ⊤ p ∧ ∀ i, (p i).card = k) =
      (fun p => Directs ⊤ p ∧ Balanced ⊤ p) := by
    funext p
    apply propext
    simp only [Balanced,deg_complete,h,Nat.add_sub_cancel,← two_mul]
    simp
  unfold count Realization epsilon EO
  rw [hp]

def pull (e : W ≃ V) (t : W → ℕ) (s : V → ℕ) (hs : ∀ i, t i = s (e i))
    (u : Realization s) : Realization t := by
  let f : Inclusion (⊤ : SimpleGraph W) (⊤ : SimpleGraph V) := ofEquiv e (by simp [SimpleGraph.top_adj])
  refine ⟨fun i => f.pre (u.val (f.f i)),⟨?_,?_⟩,?_⟩
  · intro i j
    rw [f.adj, Inclusion.mem_pre, Inclusion.mem_pre, u.property.1.cover]
  · intro i j
    rw [Inclusion.mem_pre, Inclusion.mem_pre]
    exact u.property.1.disjoint _ _
  · intro i
    rw [f.card_pre i _ (u.property.1.sub _),u.property.2,hs]
    rfl

theorem count_le (e : W ≃ V) (t : W → ℕ) (s : V → ℕ) (hs : ∀ i, t i = s (e i)) :
    count s ≤ count t := by
  rw [count_card,count_card]
  apply Fintype.card_le_of_injective (pull e t s hs)
  intro u v huv
  apply Subtype.ext
  funext i
  ext j
  obtain ⟨a,rfl⟩ := e.surjective i
  obtain ⟨b,rfl⟩ := e.surjective j
  let f : Inclusion (⊤ : SimpleGraph W) (⊤ : SimpleGraph V) := ofEquiv e (by simp [SimpleGraph.top_adj])
  change f.f b ∈ u.val (f.f a) ↔ f.f b ∈ v.val (f.f a)
  rw [← f.mem_pre,← f.mem_pre]
  change b ∈ (pull e t s hs u).val a ↔ b ∈ (pull e t s hs v).val a
  rw [huv]

theorem count_congr (e : W ≃ V) {t : W → ℕ} {s : V → ℕ} (hs : ∀ i, t i = s (e i)) :
    count t = count s := by
  exact le_antisymm (count_le e.symm s t (fun i => by rw [hs, Equiv.apply_symm_apply]))
    (count_le e t s hs)

def mark (b : V → Bool) := univ.filter fun i => b i = true
def wins (b : V → Bool) := (mark b).card
def front (k : ℕ) (s : V → ℕ) : Option V → ℕ
  | none => k
  | some i => s i
def liftRow (a : Finset V) (b : Bool) : Finset (Option V) :=
  if b then a.image some else insert none (a.image some)

@[simp] theorem mem_mark {b : V → Bool} {i : V} : i ∈ mark b ↔ b i = true := by
  simp [mark]

omit [Fintype V] in
@[simp] theorem some_lift (a : Finset V) (b : Bool) (i : V) :
    some i ∈ liftRow a b ↔ i ∈ a := by
  cases b <;> simp [liftRow]

omit [Fintype V] in
@[simp] theorem none_lift (a : Finset V) (b : Bool) :
    none ∈ liftRow a b ↔ b = false := by
  cases b <;> simp [liftRow]

omit [Fintype V] in
theorem card_lift (a : Finset V) (b : Bool) :
    (liftRow a b).card = a.card + (if b then 0 else 1) := by
  cases b <;> simp [liftRow,card_image_of_injective _ (Option.some_injective V)]

def extend (b : V → Bool) (p : V → Finset V) : Option V → Finset (Option V)
  | none => (mark b).image some
  | some i => liftRow (p i) (b i)

@[simp] theorem from_none (b : V → Bool) (p : V → Finset V) (i : V) :
    some i ∈ extend b p none ↔ b i = true := by simp [extend]

theorem extend_directs (b : V → Bool) {p : V → Finset V} (hp : Directs ⊤ p) :
    Directs ⊤ (extend b p) := by
  constructor
  · rintro (_|i) (_|j)
    · simp [extend]
    · simp [extend,SimpleGraph.top_adj]
    · simp [extend,SimpleGraph.top_adj]
    · simpa [extend,SimpleGraph.top_adj] using hp.cover i j
  · rintro (_|i) (_|j)
    · simp [extend]
    · simp [extend]
    · simp [extend]
    · simpa [extend] using hp.disjoint i j

def tail (p : Option V → Finset (Option V)) (i : V) : Finset V :=
  univ.filter fun j => some j ∈ p (some i)
def bits (p : Option V → Finset (Option V)) (i : V) : Bool :=
  decide (some i ∈ p none)

@[simp] theorem mem_tail (p : Option V → Finset (Option V)) (i j : V) :
    j ∈ tail p i ↔ some j ∈ p (some i) := by simp [tail]

theorem tail_directs {p : Option V → Finset (Option V)} (hp : Directs ⊤ p) :
    Directs ⊤ (tail p) := by
  constructor
  · intro i j
    simpa [SimpleGraph.top_adj] using hp.cover (some i) (some j)
  · intro i j
    simpa using hp.disjoint (some i) (some j)

@[simp] theorem bits_extend (b : V → Bool) (p : V → Finset V) :
    bits (extend b p) = b := by ext; simp [bits]
@[simp] theorem tail_extend (b : V → Bool) (p : V → Finset V) :
    tail (extend b p) = p := by ext; simp [extend]

theorem extend_tail {p : Option V → Finset (Option V)} (hp : Directs ⊤ p) :
    extend (bits p) (tail p) = p := by
  funext i
  ext j
  cases i <;> cases j
  · have hn : none ∉ p none := fun h => hp.disjoint _ _ h h
    simp [extend,hn]
  · simp [bits]
  · simp [extend,bits, hp.reverse (show (⊤ : SimpleGraph (Option V)).Adj (some _) none
      by simp [SimpleGraph.top_adj])]
  · simp [extend]


def dropBit (b : Bool) : ℕ := if b then 0 else 1
def allowed (s : V → ℕ) (b : V → Bool) := ∀ i, dropBit (b i) ≤ s i
def lower (s : V → ℕ) (b : V → Bool) (i : V) := s i - dropBit (b i)

abbrev Slice (k : ℕ) (s : V → ℕ) (b : V → Bool) :=
  {p : V → Finset V // Directs ⊤ p ∧ wins b = k ∧
    ∀ i, (p i).card + dropBit (b i) = s i}

theorem extend_iff (k : ℕ) (s : V → ℕ) (b : V → Bool) (p : V → Finset V) :
    (∀ i, (extend b p i).card = front k s i) ↔
    wins b = k ∧ ∀ i, (p i).card + dropBit (b i) = s i := by
  have hc : (extend b p none).card = wins b :=
    card_image_of_injective _ (Option.some_injective V)
  constructor
  · intro h
    refine ⟨hc ▸ h none, fun i => ?_⟩
    simpa only [extend,card_lift,front,dropBit] using h (some i)
  · rintro ⟨h,g⟩ (_|i)
    · exact hc.trans h
    · exact (card_lift _ _).trans (g i)

def cut (k : ℕ) (s : V → ℕ) (u : Realization (front k s)) :
    Σ b : V → Bool, Slice k s b :=
  ⟨bits u.val, tail u.val, tail_directs u.property.1, (extend_iff _ _ _ _).mp (by
    rw [extend_tail u.property.1]
    exact u.property.2)⟩

def put (k : ℕ) (s : V → ℕ) (u : Σ b : V → Bool, Slice k s b) :
    Realization (front k s) :=
  ⟨extend u.1 u.2.val, extend_directs _ u.2.property.1,
    (extend_iff _ _ _ _).mpr u.2.property.2⟩

theorem sameSlice {k : ℕ} {s : V → ℕ} {a b : V → Bool} {u : Slice k s a} {v : Slice k s b}
    (h : a = b) (he : u.val = v.val) : HEq u v := by
  subst b
  exact heq_of_eq (Subtype.ext he)

def cutEquiv (k : ℕ) (s : V → ℕ) :
    Realization (front k s) ≃ Σ b : V → Bool, Slice k s b where
  toFun := cut k s
  invFun := put k s
  left_inv u := Subtype.ext (extend_tail u.property.1)
  right_inv u := by
    rcases u with ⟨b,p,h⟩
    exact Sigma.ext (bits_extend b p) (sameSlice (bits_extend b p) (tail_extend b p))

theorem slice_size (k : ℕ) (s : V → ℕ) (b : V → Bool) :
    Nat.card (Slice k s b) =
      if wins b = k ∧ allowed s b then count (lower s b) else 0 := by
  split
  next h =>
    have hp : (fun p : V → Finset V => Directs ⊤ p ∧ wins b = k ∧
                     ∀ i, (p i).card + dropBit (b i) = s i) =
              (fun p => Directs ⊤ p ∧ ∀ i, (p i).card = lower s b i) := by
      funext p
      apply propext
      rw [and_iff_right h.1]
      apply and_congr_right
      intro _
      apply forall_congr'
      intro i
      unfold lower
      have := h.2 i
      omega
    unfold Slice count Realization
    rw [hp]
  next h =>
    have _: IsEmpty (Slice k s b) := ⟨fun p => h ⟨p.property.2.1, fun i => by
      have := p.property.2.2 i
      omega⟩⟩
    rw [Nat.card_eq_fintype_card,Fintype.card_eq_zero]

theorem recurrence (k : ℕ) (s : V → ℕ) :
    count (front k s) = ∑ b : V → Bool,
      if wins b = k ∧ allowed s b then count (lower s b) else 0 := by
  rw [count, Nat.card_congr (cutEquiv k s),Nat.card_eq_fintype_card,Fintype.card_sigma]
  apply sum_congr rfl
  intro b _
  rw [← Nat.card_eq_fintype_card]
  apply slice_size

end Schrijver.Score
