import Schrijver.DummyCode

/-! # Suppressing the vertices of degree two -/
noncomputable section
namespace Schrijver.Subdivision
open Real Finset Port Loop Network Sum
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
  {X Y : Row V} {i j v : V} {d l z : ℕ} {J R : Finset (V × V)} {b : V × V}
  {p : V × V → V × V}


variable {Y' : Row (Node V)}

variable {hp : Pairs J p}

/-- Every inserted vertex has monochromatic incident edges. -/
def Good (H : SimpleGraph (Node V)) (Y : Row (Node V)) :=
  ∀ b : V × V, Y (inr b) = ∅ ∨ Y (inr b) = nbr H (inr b)

theorem insert_good (G : SimpleGraph V) (U : Finset V) (hp : Pairs J p)
    (X : Row V) (hr : R ∈ classes J p) :
    Good (graph G U hp) (insertPairs p X R) := by
  intro b
  by_cases hb : b ∈ R
  · exact Or.inr (by rw [insertPairs,if_pos hb,nbr_r hp G U ((mem_classes.mp hr).1 hb)])
  · exact Or.inl (if_neg hb)

theorem bad_zero (hy : Allowed (graph G U hp) (extSet S J) Y')
    (hn : ¬ Good (graph G U hp) Y') : weight (graph G U hp) Y' = 0 := by
  unfold Good at hn
  push Not at hn
  obtain ⟨b,h1,h2⟩ := hn
  have hs := hy.sub_nbr (inr b)
  have hc : (Y' (inr b)).card < deg (graph G U hp) (inr b) :=
    card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,h2⟩)
  have hb : b ∈ J := by
    by_contra hh
    rw [deg_zero hp G U hh] at hc
    omega
  rw [deg_r hp G U hb] at hc
  have ho := card_pos.mpr h1
  apply prod_eq_zero (mem_univ (inr b))
  rw [deg_r hp G U hb,show (Y' (inr b)).card = 1 by omega]
  simp [mu]

theorem allowed_project (hy : Allowed (graph G U hp) (extSet S J) Y') :
    Allowed G S (project Y') := by
  constructor
  · intro i j hx
    obtain ⟨h1,h2,h3⟩ := mem_near.mp (hy.sub _ (mem_project.mp hx))
    exact mem_near.mpr ⟨ext_l.mp h1,ext_l.mp h2,((ll hp).mp h3).2.2⟩
  · intro i j
    exact mem_project.trans ((hy.sym _ _).trans mem_project.symm)

theorem read_extra (_hy : Allowed (graph G U hp) (extSet S J) Y')
    (hg : Good (graph G U hp) Y') {a b : V × V} :
    inr b ∈ Y' (inr a) ↔ a ∈ extra Y' ∧ p a = b := by
  rcases hg a with ha|ha
  · simp [ha]
  · rw [mem_extra,ha,mem_nbr,mem_nbr,rl,rr]
    simp

theorem extra_closed (hy : Allowed (graph G U hp) (extSet S J) Y')
    (hg : Good (graph G U hp) Y') : extra Y' ∈ classes J p := by
  rw [mem_classes]
  constructor
  · intro b hb
    have he := mem_near.mp (hy.sub _ (mem_extra.mp hb))
    exact ext_r.mp he.1
  intro b
  have hh := hy.sym (inr b) (inr (p b))
  rw [read_extra hy hg,read_extra hy hg,hp.inv] at hh
  simpa using hh.symm

theorem insert_project (hy : Allowed (graph G U hp) (extSet S J) Y')
    (hg : Good (graph G U hp) Y') :
    insertPairs p (project Y') (extra Y') = Y' := by
  have ha (i : V) (b : V × V) : inl i ∈ Y' (inr b) ↔ b ∈ extra Y' ∧ b.1 = i := by
    have hh : inl i ∈ Y' (inr b) → b.1 = i :=
      fun he => ((rl hp).mp (mem_near.mp (hy.sub _ he)).2.2).2
    by_cases h : b.1 = i
    · subst i
      simp
    · exact iff_of_false (mt hh h) (fun e => h e.2)
  funext x
  ext y
  cases x <;> cases y
  · rw [pair_ll,mem_project]
  · rw [pair_lr,hy.sym,ha]
  · rw [pair_rl,ha]
  · rw [pair_rr,read_extra hy hg]

end Schrijver.Subdivision
