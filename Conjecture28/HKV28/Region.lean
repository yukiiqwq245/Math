import HKV28.Scores

open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

open Polynomial Filter Topology
open scoped ComplexConjugate

/-! Exchanging configurations in two regions with the same internal weights. -/

variable {S T I A E : Type}

def graft (u : I → S) (v : I → T) (a : S → A) (b : T → A) (s : S) :=
    if h : s ∈ Set.range u then b (v h.choose) else a s

lemma graft_in {u : I → S} (hu : Function.Injective u) (v : I → T)
    (a : S → A) (b : T → A) (i : I) : graft u v a b (u i) = b (v i) := by
  have h : u i ∈ Set.range u := ⟨i,rfl⟩
  rw [graft,dif_pos h,hu h.choose_spec]

lemma graft_out (u : I → S) (v : I → T) (a : S → A) (b : T → A) (s : S)
    (h : s ∉ Set.range u) : graft u v a b s = a s := dif_neg h

lemma graft_twice {u : I → S} (hu : Function.Injective u)
    {v : I → T} (hv : Function.Injective v) (a : S → A) (b : T → A) :
    graft u v (graft u v a b) (graft v u b a) = a := by
  funext s
  by_cases hs : s ∈ Set.range u
  · obtain ⟨i,rfl⟩ := hs
    rw [graft_in hu,graft_in hv]
  · rw [graft_out _ _ _ _ _ hs,graft_out _ _ _ _ _ hs]

def exchange {u : I → S} (hu : Function.Injective u) {v : I → T} (hv : Function.Injective v)
    (A : Type) : Equiv.Perm ((S → A) × (T → A)) where
  toFun a := (graft u v a.1 a.2,graft v u a.2 a.1)
  invFun a := (graft u v a.1 a.2,graft v u a.2 a.1)
  left_inv a := Prod.ext (graft_twice hu hv a.1 a.2) (graft_twice hv hu a.2 a.1)
  right_inv a := Prod.ext (graft_twice hu hv a.1 a.2) (graft_twice hv hu a.2 a.1)

variable [Fintype S] [Fintype T] [Fintype I]

lemma split_prod_range {u : I → S} (hu : Function.Injective u) (f : S → ℂ) :
    (∏ s, f s) = (∏ i, f (u i)) * ∏ s : {s // s ∉ Set.range u}, f s.val := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun s => s ∈ Set.range u) f]
  congr 1
  symm
  let e : I ≃ {s : S // s ∈ Set.range u} := Equiv.ofInjective u hu
  refine (Fintype.prod_equiv e (fun i => f (u i)) (fun i => f i.val) (fun _ => rfl)).trans ?_
  refine prod_congr ?_ (fun _ _ => rfl)
  ext s
  simp

lemma swap_prod {u : I → S} (hu : Function.Injective u)
    {v : I → T} (hv : Function.Injective v) (f f' : S → ℂ) (g g' : T → ℂ)
    (hi : ∀ i, f (u i) = g' (v i)) (hj : ∀ i, g (v i) = f' (u i))
    (ho : ∀ s, s ∉ Set.range u → f s = f' s)
    (ho' : ∀ t, t ∉ Set.range v → g t = g' t) :
    (∏ s, f s) * (∏ t, g t) = (∏ s, f' s) * (∏ t, g' t) := by
  rw [split_prod_range hu f,split_prod_range hv g,split_prod_range hu f',split_prod_range hv g']
  simp_rw [hi,hj,show ∀ s : {s // s ∉ Set.range u}, f s.val = f' s.val from fun s => ho _ s.property,
    show ∀ t : {t // t ∉ Set.range v}, g t.val = g' t.val from fun t => ho' _ t.property]
  ring

def boundary (π : Wiring E S) (u : I → S) (z : Port E S → ℂ) :=
  ∀ e s, s ∉ Set.range u → π e s ∈ Set.range u → z (e,s) = 0

structure Region (π : Wiring E S) (σ : Wiring E T) (u : I → S) (v : I → T)
    (z : Port E S → ℂ) (w : Port E T → ℂ) : Prop where
  l_inj : Function.Injective u
  r_inj : Function.Injective v
  same : ∀ e i, z (e,u i) = w (e,v i)
  image : ∀ e i, z (e,u i) ≠ 0 → ∃ j, π e (u i) = u j ∧ σ e (v i) = v j
  left : boundary π u z
  right : boundary σ v w

variable {π : Wiring E S} {σ : Wiring E T} {u : I → S} {v : I → T}
    {z : Port E S → ℂ} {w : Port E T → ℂ}

omit [Fintype S] [Fintype T] [Fintype I] in
lemma Region.flip (hr : Region π σ u v z w) : Region σ π v u w z where
  l_inj := hr.r_inj
  r_inj := hr.l_inj
  same e i := (hr.same e i).symm
  image e i h := by
    obtain ⟨j,a,b⟩ := hr.image e i ((hr.same e i).trans_ne h)
    exact ⟨j,b,a⟩
  left := hr.right
  right := hr.left

namespace Net
variable [Fintype E] (G : Net E A)

def site (π : Wiring E S) (z : Port E S → ℂ) (a : S → A) (s : S) :=
    (G.w (a s):ℂ) * ∏ e, G.portW π (z (e,s)) (e,s) a

omit [Fintype S] [Fintype E] in
lemma port_zero (π : Wiring E S) (p : Port E S) (a : S → A) :
    G.portW π (0:ℂ) p a = (1/2:ℂ)^(G.width p) := by
  have hh := congrArg (fun x : ℝ => (x:ℂ)) (kernel_zero (G.out_le p a) (G.inc_le π p a))
  simpa only [ofReal_ker,Complex.ofReal_zero,Complex.ofReal_pow,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_ofNat,portW] using hh

omit [Fintype S] [Fintype T] [Fintype I] in
lemma site_in (hr : Region π σ u v z w) (a : S → A) (b : T → A) (i : I) :
    G.site π z a (u i) = G.site σ w (graft v u b a) (v i) := by
  rw [site,site,graft_in hr.r_inj]
  congr 1
  apply prod_congr rfl
  intro e _
  rw [← hr.same]
  by_cases he : z (e,u i) = 0
  · rw [he,port_zero,port_zero]; rfl
  obtain ⟨j,hj,hj'⟩ := hr.image e i he
  simp only [portW,inc,out,width,hj,hj',graft_in hr.r_inj]

omit [Fintype S] [Fintype T] [Fintype I] in
lemma site_out (h : boundary π u z) (v : I → T) (a : S → A) (b : T → A)
    (s : S) (hs : s ∉ Set.range u) :
    G.site π z a s = G.site π z (graft u v a b) s := by
  rw [site,site,graft_out _ _ _ _ _ hs]
  congr 1
  apply prod_congr rfl
  intro e _
  by_cases he : π e s ∈ Set.range u
  · rw [h e s hs he,port_zero,port_zero]
  · simp only [portW,out,inc,graft_out _ _ _ _ _ hs,graft_out _ _ _ _ _ he]

variable [DecidableEq E] [DecidableEq S] [DecidableEq T] [Fintype A]

omit [DecidableEq E] in
lemma Z_sites (π : Wiring E S) (z : Port E S → ℂ) :
    G.Z π z = ∑ a, ∏ s, G.site π z a s := by
  rw [Z_C]
  apply sum_congr rfl
  intro a _
  simp only [site,base,Complex.ofReal_prod,prod_mul_distrib,Fintype.prod_prod_type]
  rw [prod_comm (f:=fun s e => G.portW π (z (e,s)) (e,s) a)]

end Net

omit [Fintype S] [Fintype T] [Fintype I] in
lemma Region.update [DecidableEq E] [DecidableEq S] [DecidableEq T]
    (hr : Region π σ u v z w) (e : E) (i j : I)
    (h1 : π e (u i) = u j) (h2 : σ e (v i) = v j) (x : ℂ) :
    Region π σ u v (Function.update z (e,u i) x) (Function.update w (e,v i) x) := by
  refine ⟨hr.l_inj,hr.r_inj,?_,?_,?_,?_⟩
  · intro f k
    by_cases he : f = e ∧ k = i
    · obtain ⟨rfl,rfl⟩ := he; simp
    · rw [Function.update_of_ne,Function.update_of_ne,hr.same]
      · simpa only [ne_eq,Prod.mk.injEq,hr.r_inj.eq_iff] using he
      · simpa only [ne_eq,Prod.mk.injEq,hr.l_inj.eq_iff] using he
  · intro f k h
    by_cases he : (f,u k) = (e,u i)
    · obtain ⟨rfl,hk⟩ := Prod.mk.inj he
      obtain rfl := hr.l_inj hk
      exact ⟨j,h1,h2⟩
    · rw [Function.update_of_ne he] at h
      exact hr.image f k h
  · intro f s hs hh
    rw [Function.update_of_ne (by intro h; exact hs ⟨i,(Prod.mk.inj h).2.symm⟩)]
    exact hr.left f s hs hh
  · intro f s hs hh
    rw [Function.update_of_ne (by intro h; exact hs ⟨i,(Prod.mk.inj h).2.symm⟩)]
    exact hr.right f s hs hh

namespace Net
variable [DecidableEq E] [DecidableEq S] [DecidableEq T] [Fintype A] [Fintype E] (G : Net E A)

lemma Z_swap (hr : Region π σ u v z w) (e : E) (i j : I)
    (h1 : π e (u i) = u j) (h2 : σ e (v i) = v j) (x : ℂ) :
    G.Z π (Function.update z (e,u i) x) * G.Z σ w =
      G.Z σ (Function.update w (e,v i) x) * G.Z π z := by
  let z' := Function.update z (e,u i) x
  let w' := Function.update w (e,v i) x
  have hr' := hr.update e i j h1 h2 x
  rw [mul_comm (G.Z σ w')]
  simp only [Z_sites]
  let F := fun (a : (S → A) × (T → A)) => (∏ s, G.site π z' a.1 s) * (∏ t, G.site σ w a.2 t)
  let H := fun (a : (S → A) × (T → A)) => (∏ s, G.site π z a.1 s) * (∏ t, G.site σ w' a.2 t)
  have he : ∑ a, F a = ∑ a, H a := by
    apply Fintype.sum_equiv (exchange hr.l_inj hr.r_inj A)
    intro a
    apply swap_prod hr.l_inj hr.r_inj
    · exact G.site_in hr' a.1 a.2
    · exact G.site_in hr.flip a.2 a.1
    · intro s hs
      refine Eq.trans ?_ (G.site_out hr.left v a.1 a.2 s hs)
      simp only [site]
      congr 1
      apply prod_congr rfl
      intro k _
      rw [show z' (k,s) = z (k,s) from Function.update_of_ne
        (by intro h; exact hs ⟨i,(Prod.mk.inj h).2.symm⟩) _ _]
    · intro t ht
      refine Eq.trans ?_ (G.site_out hr'.right u a.2 a.1 t ht)
      simp only [site]
      congr 1
      apply prod_congr rfl
      intro k _
      rw [Function.update_of_ne (by intro h; exact ht ⟨i,(Prod.mk.inj h).2.symm⟩)]
  simpa only [F,H,Fintype.sum_prod_type,← mul_sum,← sum_mul] using he

theorem score_region (hr : Region π σ u v z w) (e : E) (i j : I)
    (h1 : π e (u i) = u j) (h2 : σ e (v i) = v j) (h : G.sound)
    (hz : ∀ p, ‖z p‖ < 1) (hw : ∀ p, ‖w p‖ < 1) :
    G.score π z (e,u i) = G.score σ w (e,v i) :=
  G.score_congr π σ z w _ _ h hz hw (hr.same e i) (G.Z_swap hr e i j h1 h2)

end Net
end HKV
