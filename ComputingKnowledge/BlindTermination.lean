import ComputingKnowledge.Theories
import ComputingKnowledge.MalTermination

/-!
# Section 5.2.4 — Termination for blind signatures (Lemma 13, Appendix B.4)

`R_blind`:
`unblind(blind(x, y), y) → x`, `unblind(sign(blind(x, y), z), y) → sign(x, z)`,
`checksign(sign(x, y), pk(y)) → x`.

The solved facts are of the paper's types 1–4: `[t | ∅]`, `[f(x₁, …, xₖ) | x₁, …, xₖ]`,
`[sign(t, x) | x]`, `[sign(t, t') | ∅]` with `t, t' ∈ st_{R_E}(ϕ)`, and also `[sign(x, t) | x]`
(which does not arise in the paper's case analysis but is harmless).  The invariant on
unsolved facts covers the paper's types 5–17: either the term is in a public context over
the side terms (which may also use `sign(t, ·)` and `sign(·, t)` once the corresponding solved
facts exist), or it is an extended subterm of `ϕ`, or it is `sign(A, B)` where `A` and `B` are
extended subterms of `ϕ` or variables of side terms.

As in the paper, the signature contains `sign` (with arity 2).
-/

namespace CK

variable {F : Type}

open Classical

/-! ### Generic lemmas -/

theorem vars_app2_comm {g : F} {a b : Term F} {x : Nat} :
    (Term.app g [a, b]).vars x ↔ (Term.app g [b, a]).vars x := by
  simp only [Term.vars, Term.occ_app, List.mem_cons, List.not_mem_nil, or_false]
  constructor <;> rintro ⟨t, rfl | rfl, h⟩ <;> exact ⟨_, by simp, h⟩

theorem subst_app2_comm {σ : Nat → Term F} {g : F} {a b c d : Term F} :
    (Term.app g [a, b]).subst σ = (Term.app g [c, d]).subst σ ↔
      (Term.app g [b, a]).subst σ = (Term.app g [d, c]).subst σ := by
  simp [and_comm]

theorem IsMGU.swap2 {σ : Nat → Term F} {g : F} {p₁ p₂ q₁ q₂ : Term F}
    (h : IsMGU σ (.app g [p₁, p₂]) (.app g [q₁, q₂])) :
    IsMGU σ (.app g [p₂, p₁]) (.app g [q₂, q₁]) :=
  ⟨subst_app2_comm.1 h.1, fun θ hθ => h.2.1 θ (subst_app2_comm.2 hθ),
    fun x h1 h2 => h.2.2.1 x (fun h => h1 (vars_app2_comm.1 h)) (fun h => h2 (vars_app2_comm.1 h)),
    fun x hx y hy => (h.2.2.2.1 x (hx.imp vars_app2_comm.2 vars_app2_comm.2) y hy).imp
      vars_app2_comm.1 vars_app2_comm.1, h.2.2.2.2⟩

theorem app2_of_mgu {σ : Nat → Term F} {g : F} {p₁ p₂ t : Term F}
    (hσ : (Term.app g [p₁, p₂]).subst σ = t.subst σ) (ht : ∀ x, t ≠ .var x) :
    ∃ a b, t = .app g [a, b] := by
  cases t with
  | atom q => cases q with
    | var x => exact absurd rfl (ht x)
    | name n => simp at hσ
    | param w => simp at hσ
  | app h ts =>
    simp only [Term.subst_app, Term.app.injEq] at hσ
    obtain ⟨rfl, h2⟩ := hσ
    rcases ts with _ | ⟨a, _ | ⟨b, _ | ⟨c, ts⟩⟩⟩
    · simp at h2
    · simp at h2
    · exact ⟨a, b, rfl⟩
    · simp at h2

/-- Solving `X ▷ g(b, a)` with a fact `[g(u, x') | x']` (`u` ground) decreases the measure. -/
theorem measure_type3' {pre post : Side F} {X : Nat} {t₁ : Term F} {σ : Nat → Term F} {g : F}
    {x' : Nat} {u : Term F} (hu : u.Ground)
    (hdisj : ¬ listVars (t₁ :: (pre ++ post).map Prod.snd) x')
    (hσ : IsMGU σ (.app g [u, .var x']) t₁) (ht : ∀ x, t₁ ≠ .var x) {Δ₂ : Side F}
    (hΔ₂ : Δ₂.map Prod.snd = [.var x']) :
    LexLt (sideMeasure (Side.subst σ (pre ++ post) ++ Δ₂.subst σ))
      (sideMeasure (pre ++ (X, t₁) :: post)) := by
  obtain ⟨b, a, rfl⟩ := app2_of_mgu hσ.1 ht
  have h := measure_type3 (pre := pre) (post := post) (X := X) (t₁ := .app g [a, b]) hu
    (fun hl => hdisj (by rw [listVars_cons] at hl ⊢; exact hl.imp_left vars_app2_comm.1))
    hσ.swap2 (fun x => by simp) hΔ₂
  have e : sideMeasure (pre ++ (X, .app g [a, b]) :: post) =
      sideMeasure (pre ++ (X, .app g [b, a]) :: post) := by
    rw [sideMeasure_split, sideMeasure_split]
    congr 1
    · exact varCount_congr fun z => by rw [listVars_cons, listVars_cons, vars_app2_comm]
    · simp [Term.size]; omega
  rwa [e] at h

/-- A unifier fixing `y` forces a most general unifier to map `y` to a variable. -/
theorem mgu_var_of_unifier {σ θ : Nat → Term F} {s t : Term F} (hσ : IsMGU σ s t)
    (hθ : s.subst θ = t.subst θ) {y : Nat} (hy : θ y = .var y) : ∃ z, σ y = .var z := by
  obtain ⟨θ', h⟩ := hσ.2.1 θ hθ
  exact var_of_subst_var ((h y).symm.trans hy)

/-- Unifying `g(y₁, …, yₖ)` (fresh, distinct `yᵢ`) with `g(s₁, …, sₖ)` maps every other
variable to a variable. -/
theorem mgu_zip_var {σ : Nat → Term F} {g : F} {ys : List Nat} {ss : List (Term F)}
    (hnd : ys.Nodup) (hl : ys.length = ss.length) (hd : ∀ y ∈ ys, ∀ s ∈ ss, ¬ s.vars y)
    (hσ : IsMGU σ (.app g (ys.map Term.var)) (.app g ss)) {v : Nat} (hv : v ∉ ys) :
    ∃ z, σ v = .var z := by
  let θ := Side.toSubst (ys.zip ss)
  have fix0 : ∀ z, z ∉ ys → θ z = .var z := fun z hz =>
    toSubst_of_not_key fun p hp e => hz (e ▸ (List.of_mem_zip hp).1)
  refine mgu_var_of_unifier hσ (θ := θ) ?_ (fix0 v hv)
  rw [Term.subst_app, Term.subst_app, toSubst_zip ys ss hnd hl]
  congr 1
  conv => lhs; rw [← List.map_id ss]
  exact (List.map_congr_left fun s hs =>
    ((Term.subst_congr (τ := Term.idS) fun z hz => fix0 z fun h => hd z h s hs hz).trans
      (Term.subst_id s)).symm)

/-- A solved canonical fact whose term has exactly one variable `x`. -/
theorem canon_singleton {f : DFact F} (hcan : f.Canon) (hd : f.side.Distinct) (hv : f.VarsOK)
    {x : Nat} (htv : ∀ z, f.t.vars z ↔ z = x) : f.side.map Prod.snd = [.var x] := by
  obtain ⟨p, hp, hpx⟩ := hv x ((htv x).2 rfl)
  obtain ⟨y, hy, _⟩ := hcan.2.1 p hp
  rw [hy] at hpx
  have hyx : y = x := by simp [Term.vars] at hpx; omega
  rw [hyx] at hy
  have hall : ∀ q ∈ f.side, q = p := by
    intro q hq
    obtain ⟨z, hz, hzt⟩ := hcan.2.1 q hq
    rw [(htv z).1 hzt] at hz
    exact Prod.ext (hcan.2.2 q hq p hp (by rw [hz, hy])) (by rw [hz, hy])
  rw [list_eq_singleton hd hp hall, List.map_singleton, hy]

theorem size_fill_lt' (C : Ctx F) {u v : Term F} (h : v.size < u.size) :
    (C.fill v).size < (C.fill u).size := by
  induction C with
  | hole => exact h
  | app f pre C post ih =>
    simp only [Ctx.fill, Term.size, List.map_append, List.map_cons, List.sum_append,
      List.sum_cons]
    omega

/-- Unifying `g(t, x')` (`t` ground, `x'` fresh) with `g(u₁, u₂)`: the variables outside `u₁`
are mapped to variables. -/
theorem mgu_match_var {σ : Nat → Term F} {g : F} {t u₁ u₂ : Term F} (hg : t.Ground) {x' : Nat}
    (hx1 : ¬ u₁.vars x') (hx2 : ¬ u₂.vars x') (he : u₁.subst σ = t)
    (hσ : IsMGU σ (.app g [t, .var x']) (.app g [u₁, u₂])) {y : Nat} (hy1 : ¬ u₁.vars y)
    (hyx : y ≠ x') : ∃ z, σ y = .var z := by
  let τ : Nat → Term F := fun v => if u₁.vars v then σ v else .var v
  let θ : Nat → Term F := fun v => if v = x' then u₂.subst τ else τ v
  have hθ1 : u₁.subst θ = t := by
    rw [Term.subst_congr (τ := τ) fun v hv => by
      have : v ≠ x' := fun e => hx1 (e ▸ hv)
      simp [θ, this]]
    rw [Term.subst_congr (τ := σ) fun v hv => by simp [τ, hv]]
    exact he
  have hθ2 : u₂.subst θ = u₂.subst τ := Term.subst_congr fun v hv => by
    have : v ≠ x' := fun e => hx2 (e ▸ hv)
    simp [θ, this]
  refine mgu_var_of_unifier hσ (θ := θ) ?_ (by simp [θ, τ, hyx, hy1])
  simp [Term.subst_ground hg, hθ1, hθ2, θ]

end CK

namespace CK.BlindT

open CK

abbrev sgn (u v : Term Blind) : Term Blind := .app .sign [u, v]

/-! ### `R_blind` terminates -/

theorem step_size {u v : Term Blind} (h : Step Rblind u v) : v.size < u.size := by
  cases h with
  | mk C l r σ hlr =>
    apply size_fill_lt'
    simp only [Rblind, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlr
    rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Term.size] <;> omega

theorem Rblind_terminating : Terminating Rblind :=
  Subrelation.wf (fun h => step_size h) (InvImage.wf Term.size Nat.lt_wfRel.wf)

/-! ### The invariant -/

variable (sig : Signature Blind) (ϕ : Frame Blind)

/-- Extended subterms of the frame. -/
abbrev Gx (t : Term Blind) : Prop := ExtSubtermFrame Rblind ϕ t

/-- Type 3: `[sign(t, x) | x]`. -/
def T3 (f : DFact Blind) (t : Term Blind) : Prop :=
  ∃ x, f.t = sgn t (.var x) ∧ f.side.map Prod.snd = [.var x] ∧ Gx ϕ t

/-- `[sign(x, t) | x]`. -/
def T3' (f : DFact Blind) (t : Term Blind) : Prop :=
  ∃ x, f.t = sgn (.var x) t ∧ f.side.map Prod.snd = [.var x] ∧ Gx ϕ t

/-- Type 4: `[sign(t, t') | ∅]`. -/
def T4 (f : DFact Blind) : Prop :=
  f.side = [] ∧ ∃ t t', f.t = sgn t t' ∧ Gx ϕ t ∧ Gx ϕ t'

def S1 (Fs : List (DFact Blind)) (t : Term Blind) : Prop := ∃ f ∈ Fs, T3 ϕ f t
def S2 (Fs : List (DFact Blind)) (t : Term Blind) : Prop := ∃ f ∈ Fs, T3' ϕ f t

/-- Generated ground terms all of whose strict subterms are extended subterms of `ϕ`. -/
def GLeaf (Fs : List (DFact Blind)) (τ : Term Blind) : Prop :=
  τ.Ground ∧ Generated Fs τ ∧ ∀ v, Sub v τ → v = τ ∨ Gx ϕ v

def LeafB (Fs : List (DFact Blind)) (S : List (Term Blind)) (τ : Term Blind) : Prop :=
  τ ∈ S ∨ GLeaf ϕ Fs τ

/-- Public contexts, which may also use `sign(t, ·)` (`t ∈ E₁`) and `sign(·, t)` (`t ∈ E₂`). -/
inductive BuiltB (T E₁ E₂ : Term Blind → Prop) : Term Blind → Prop
  | base {t : Term Blind} : T t → BuiltB T E₁ E₂ t
  | app (g : Blind) (ts : List (Term Blind)) : g ∈ sig.syms → ts.length = sig.ar g →
      (∀ t ∈ ts, BuiltB T E₁ E₂ t) → BuiltB T E₁ E₂ (.app g ts)
  | s1 {t s : Term Blind} : E₁ t → BuiltB T E₁ E₂ s → BuiltB T E₁ E₂ (sgn t s)
  | s2 {s t : Term Blind} : E₂ t → BuiltB T E₁ E₂ s → BuiltB T E₁ E₂ (sgn s t)

/-- An argument of `sign(A, B)` in an unsolved fact. -/
def VArg (f : DFact Blind) (τ : Term Blind) : Prop :=
  Gx ϕ τ ∨ ∃ x, τ = .var x ∧ ∃ s ∈ f.side.map Prod.snd, s.vars x

def UInvB (Fs : List (DFact Blind)) (f : DFact Blind) : Prop :=
  (∃ w, BuiltB sig (LeafB ϕ Fs (f.side.map Prod.snd)) (S1 ϕ Fs) (S2 ϕ Fs) w ∧ Sub f.t w) ∨
  Gx ϕ f.t ∨ ∃ A B, f.t = sgn A B ∧ VArg ϕ f A ∧ VArg ϕ f B

def BInv (Fs : List (DFact Blind)) : Prop :=
  (∀ f ∈ Fs, f.Solved → (f.side = [] ∧ Gx ϕ f.t) ∨
      (∃ g ∈ sig.syms, Proj.Equiv (symProj g (sig.ar g)) f.proj) ∨
      (∃ t, T3 ϕ f t) ∨ (∃ t, T3' ϕ f t) ∨ T4 ϕ f) ∧
  (∀ f ∈ Fs, ¬ f.Solved → UInvB sig ϕ Fs f)

def SolvedSign (t : Term Blind) : Prop :=
  ∃ A B, t = sgn A B ∧ (Gx ϕ A ∨ ∃ x, A = .var x) ∧ (Gx ϕ B ∨ ∃ x, B = .var x) ∧
    (Gx ϕ A ∨ Gx ϕ B)

def GoodB (Fs : List (DFact Blind)) (f₀ : DFact Blind) : Prop :=
  (f₀.Solved → Generated Fs f₀.t ∨ Gx ϕ f₀.t ∨ SolvedSign ϕ f₀.t) ∧
  (¬ f₀.Solved → UInvB sig ϕ Fs f₀)

variable {sig ϕ}

theorem Gx.ground {t : Term Blind} (h : Gx ϕ t) : t.Ground := ExtSubtermFrame.ground h

theorem Gx.sgn1 {t t' : Term Blind} (h : Gx ϕ (sgn t t')) : Gx ϕ t :=
  ExtSubtermFrame.sub h (Sub.arg (f := Blind.sign) (ts := [t, t']) (by simp))

theorem Gx.sgn2 {t t' : Term Blind} (h : Gx ϕ (sgn t t')) : Gx ϕ t' :=
  ExtSubtermFrame.sub h (Sub.arg (f := Blind.sign) (ts := [t, t']) (by simp))

theorem BuiltB.mono {T T' E₁ E₁' E₂ E₂' : Term Blind → Prop} (hT : ∀ t, T t → T' t)
    (h1 : ∀ u, E₁ u → E₁' u) (h2 : ∀ u, E₂ u → E₂' u) {v : Term Blind}
    (hv : BuiltB sig T E₁ E₂ v) : BuiltB sig T' E₁' E₂' v := by
  induction hv with
  | base ht => exact .base (hT _ ht)
  | app g ts hg hl _ ih => exact .app g ts hg hl ih
  | s1 hu _ ih => exact .s1 (h1 _ hu) ih
  | s2 hu _ ih => exact .s2 (h2 _ hu) ih

theorem BuiltB.subst {T T' E₁ E₂ : Term Blind → Prop} {σ : Nat → Term Blind}
    (h : ∀ t, T t → BuiltB sig T' E₁ E₂ (t.subst σ)) (h1 : ∀ u, E₁ u → u.Ground)
    (h2 : ∀ u, E₂ u → u.Ground) {v : Term Blind}
    (hv : BuiltB sig T E₁ E₂ v) : BuiltB sig T' E₁ E₂ (v.subst σ) := by
  induction hv with
  | base ht => exact h _ ht
  | app g ts hg hl _ ih =>
    rw [Term.subst_app]
    exact .app g _ hg (by simpa using hl) fun t ht => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht; exact ih u hu
  | @s1 t s hu _ ih =>
    have : (sgn t s).subst σ = sgn t (s.subst σ) := by simp [Term.subst_ground (h1 t hu)]
    rw [this]; exact .s1 hu ih
  | @s2 s t hu _ ih =>
    have : (sgn s t).subst σ = sgn (s.subst σ) t := by simp [Term.subst_ground (h2 t hu)]
    rw [this]; exact .s2 hu ih

theorem BuiltB.sub {T E₁ E₂ : Term Blind → Prop} {v w : Term Blind}
    (hw : BuiltB sig T E₁ E₂ w) (h : Sub v w) :
    BuiltB sig T E₁ E₂ v ∨ ∃ τ, (T τ ∨ E₁ τ ∨ E₂ τ) ∧ Sub v τ := by
  induction hw with
  | base ht => exact Or.inr ⟨_, Or.inl ht, h⟩
  | app g ts hg hl hts ih =>
    rcases h.cases with rfl | ⟨t, ht, hs⟩
    · exact Or.inl (.app g ts hg hl hts)
    · exact ih t ht hs
  | @s1 t s hu hs ih =>
    rcases Sub.cases (f := Blind.sign) (ts := [t, s]) h with e | ⟨t', ht, hst⟩
    · exact Or.inl (e ▸ .s1 hu hs)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact Or.inr ⟨_, Or.inr (Or.inl hu), hst⟩
      · exact ih hst
  | @s2 s t hu hs ih =>
    rcases Sub.cases (f := Blind.sign) (ts := [s, t]) h with e | ⟨t', ht, hst⟩
    · exact Or.inl (e ▸ .s2 hu hs)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact ih hst
      · exact Or.inr ⟨_, Or.inr (Or.inr hu), hst⟩

theorem S1.gx {Fs : List (DFact Blind)} {t : Term Blind} (h : S1 ϕ Fs t) : Gx ϕ t :=
  let ⟨_, _, _, _, _, h⟩ := h; h

theorem S2.gx {Fs : List (DFact Blind)} {t : Term Blind} (h : S2 ϕ Fs t) : Gx ϕ t :=
  let ⟨_, _, _, _, _, h⟩ := h; h

/-- A fact with a single side condition `X ▷ x` generates its instances. -/
theorem gen_single {Fs : List (DFact Blind)} {f : DFact Blind} (hf : f ∈ Fs) {x : Nat}
    (hside : f.side.map Prod.snd = [.var x]) {s : Term Blind} (hs : Generated Fs s) :
    Generated Fs (f.t.subst fun v => if v = x then s else .var v) := by
  obtain ⟨X, hX⟩ := side_singleton hside
  obtain ⟨N, hN⟩ := hs
  have hsol : f.Solved := solved_of_snd hside
  have := Gen.fact f hf hsol (fun v => if v = x then s else .var v)
    (fun Y => if Y = X then N else .var Y) Term.idS (fun Y hY => by
      have : Y ≠ X := fun e => hY (X, .var x) (by rw [hX]; simp) e.symm
      simp only [this, ite_false]; exact Gen.var Y)
    (fun p hp => by
      rw [hX] at hp; simp only [List.mem_singleton] at hp; subst hp
      simpa using hN)
  exact ⟨_, this⟩

theorem gen_s1 {Fs : List (DFact Blind)} {t s : Term Blind} (h : S1 ϕ Fs t)
    (hs : Generated Fs s) : Generated Fs (sgn t s) := by
  obtain ⟨f, hf, x, ht, hside, hg⟩ := h
  have := gen_single hf hside hs
  rwa [ht, show (sgn t (.var x)).subst (fun v => if v = x then s else .var v) = sgn t s by
    simp [Term.subst_ground hg.ground]] at this

theorem gen_s2 {Fs : List (DFact Blind)} {t s : Term Blind} (h : S2 ϕ Fs t)
    (hs : Generated Fs s) : Generated Fs (sgn s t) := by
  obtain ⟨f, hf, x, ht, hside, hg⟩ := h
  have := gen_single hf hside hs
  rwa [ht, show (sgn (.var x) t).subst (fun v => if v = x then s else .var v) = sgn s t by
    simp [Term.subst_ground hg.ground]] at this

theorem gen_builtB {kb : KB Blind} (hcov : ∀ f ∈ initFacts sig ϕ, Covered kb f)
    {T : Term Blind → Prop} (hT : ∀ τ, T τ → Generated kb.facts τ) {v : Term Blind}
    (hv : BuiltB sig T (S1 ϕ kb.facts) (S2 ϕ kb.facts) v) : Generated kb.facts v := by
  induction hv with
  | base ht => exact hT _ ht
  | app f ts hf hl _ ih => exact gen_app hcov hf hl ih
  | s1 hu _ ih => exact gen_s1 hu ih
  | s2 hu _ ih => exact gen_s2 hu ih

theorem UInvB.mono {Fs Fs' : List (DFact Blind)} (hsub : ∀ f ∈ Fs, f ∈ Fs') {f : DFact Blind}
    (h : UInvB sig ϕ Fs f) : UInvB sig ϕ Fs' f := by
  rcases h with ⟨w, hw, hs⟩ | h | h
  · refine Or.inl ⟨w, hw.mono (fun τ hτ => ?_) (fun u ⟨g, hg, h⟩ => ⟨g, hsub g hg, h⟩)
      (fun u ⟨g, hg, h⟩ => ⟨g, hsub g hg, h⟩), hs⟩
    rcases hτ with hτ | ⟨a, b, c⟩
    · exact Or.inl hτ
    · exact Or.inr ⟨a, b.mono hsub, c⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem goodB_of_pre {kb : KB Blind} (hcov : ∀ f ∈ initFacts sig ϕ, Covered kb f)
    {f₀ : DFact Blind}
    (h : ∃ w, BuiltB sig (LeafB ϕ kb.facts (f₀.side.map Prod.snd)) (S1 ϕ kb.facts)
      (S2 ϕ kb.facts) w ∧ Sub f₀.t w) :
    GoodB sig ϕ kb.facts f₀ := by
  refine ⟨fun hs => ?_, fun _ => Or.inl h⟩
  obtain ⟨w, hw, hsub⟩ := h
  have hleaf : ∀ τ, LeafB ϕ kb.facts (f₀.side.map Prod.snd) τ →
      (∃ x, τ = .var x) ∨ GLeaf ϕ kb.facts τ := by
    rintro τ (hτ | hτ)
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hτ; exact Or.inl (hs p hp)
    · exact Or.inr hτ
  rcases hw.sub hsub with hb | ⟨τ, hτ | hτ | hτ, hs'⟩
  · left
    refine gen_builtB hcov (fun τ hτ => ?_) hb
    rcases hleaf τ hτ with ⟨x, rfl⟩ | ⟨_, hg, _⟩
    · exact ⟨_, .var x⟩
    · exact hg
  · rcases hleaf τ hτ with ⟨x, rfl⟩ | ⟨_, hg, hsubs⟩
    · left; rw [Sub.atom hs']; exact ⟨_, .var x⟩
    · rcases hsubs _ hs' with e | he
      · left; rw [e]; exact hg
      · right; left; exact he
  · right; left; exact ExtSubtermFrame.sub hτ.gx hs'
  · right; left; exact ExtSubtermFrame.sub hτ.gx hs'

theorem goodB_of_ext {Fs : List (DFact Blind)} {f₀ : DFact Blind} (h : Gx ϕ f₀.t) :
    GoodB sig ϕ Fs f₀ :=
  ⟨fun _ => Or.inr (Or.inl h), fun _ => Or.inr (Or.inl h)⟩

theorem goodB_of_sign (hsig : Blind.sign ∈ sig.syms ∧ sig.ar Blind.sign = 2) {kb : KB Blind}
    (hcov : ∀ f ∈ initFacts sig ϕ, Covered kb f) {f₀ : DFact Blind}
    (h : ∃ A B, f₀.t = sgn A B ∧ VArg ϕ f₀ A ∧ VArg ϕ f₀ B) : GoodB sig ϕ kb.facts f₀ := by
  refine ⟨fun hs => ?_, fun _ => Or.inr (Or.inr h)⟩
  obtain ⟨A, B, ht, hA, hB⟩ := h
  have hv : ∀ τ, VArg ϕ f₀ τ → Gx ϕ τ ∨ ∃ x, τ = .var x := by
    rintro τ (h | ⟨x, rfl, _⟩)
    · exact Or.inl h
    · exact Or.inr ⟨x, rfl⟩
  rcases hv A hA with hA' | ⟨x, rfl⟩ <;> rcases hv B hB with hB' | ⟨z, rfl⟩
  · exact Or.inr (Or.inr ⟨_, _, ht, Or.inl hA', Or.inl hB', Or.inl hA'⟩)
  · exact Or.inr (Or.inr ⟨_, _, ht, Or.inl hA', Or.inr ⟨z, rfl⟩, Or.inl hA'⟩)
  · exact Or.inr (Or.inr ⟨_, _, ht, Or.inr ⟨x, rfl⟩, Or.inl hB', Or.inr hB'⟩)
  · left; rw [ht]
    exact gen_app hcov hsig.1 (by simp [hsig.2]) fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> exact ⟨_, .var _⟩

theorem ground_side_nil {f : DFact Blind} (hcan : f.Canon) (hg : f.t.Ground) : f.side = [] := by
  cases hside : f.side with
  | nil => rfl
  | cons p rest =>
    obtain ⟨x, _, hxt⟩ := hcan.2.1 p (by rw [hside]; exact List.mem_cons_self ..)
    exact absurd hxt (Term.ground_noVars hg x)

theorem inv_updateB {ch : RecipeChoice Blind} {kb kb' : KB Blind} {f₀ : DFact Blind}
    (hinv : BInv sig ϕ kb.facts) (hu : Update ch kb f₀ kb') (hwf : kb'.WF)
    (hvk : kb'.VarsOK) (hg : GoodB sig ϕ kb.facts f₀) : BInv sig ϕ kb'.facts := by
  have hle := hu.le
  have mono : ∀ f ∈ kb.facts, ¬ f.Solved → UInvB sig ϕ kb'.facts f := fun f hf hs =>
    (hinv.2 f hf hs).mono hle.1
  cases hu with
  | useful hs hng f' hc =>
    refine ⟨fun f hf hfs => ?_, fun f hf hfs => ?_⟩
    · rcases List.mem_cons.1 hf with rfl | hf
      · have ht : f.t = f₀.t := Star.canon_t hc.1
        have hmem : f ∈ (⟨f :: kb.facts, kb.eqs⟩ : KB Blind).facts := List.mem_cons_self ..
        have hcan := hwf.canon f hmem hfs
        rcases (hg.1 hs).resolve_left hng with he | ⟨A, B, hAB, hA, hB, hAB'⟩
        · exact Or.inl ⟨ground_side_nil hcan (ht ▸ he.ground), ht ▸ he⟩
        · right; right
          rw [hAB] at ht
          rcases hA with hA | ⟨x, rfl⟩ <;> rcases hB with hB | ⟨z, rfl⟩
          · right; right
            refine ⟨ground_side_nil hcan ?_, A, B, ht, hA, hB⟩
            rw [ht]; intro q hq
            simp only [Term.occ_app, List.mem_cons, List.not_mem_nil, or_false] at hq
            obtain ⟨t, rfl | rfl, hq⟩ := hq
            · exact hA.ground q hq
            · exact hB.ground q hq
          · left
            refine ⟨A, z, ht, canon_singleton hcan (hwf.distinct f hmem) (hvk f hmem)
              fun v => ?_, hA⟩
            rw [ht]
            simp only [Term.vars, Term.occ_app, List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · rintro ⟨t, rfl | rfl, hv⟩
              · exact absurd hv (Term.ground_noVars hA.ground v)
              · simpa using hv
            · rintro rfl; exact ⟨_, Or.inr rfl, .here⟩
          · right; left
            refine ⟨B, x, ht, canon_singleton hcan (hwf.distinct f hmem) (hvk f hmem)
              fun v => ?_, hB⟩
            rw [ht]
            simp only [Term.vars, Term.occ_app, List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · rintro ⟨t, rfl | rfl, hv⟩
              · simpa using hv
              · exact absurd hv (Term.ground_noVars hB.ground v)
            · rintro rfl; exact ⟨_, Or.inl rfl, .here⟩
          · exfalso
            rcases hAB' with h | h <;> exact absurd (h.ground _ .here) (by simp)
      · exact hinv.1 f hf hfs
    · rcases List.mem_cons.1 hf with rfl | hf
      · exact absurd (Star.canon_solved hc.1 hs) hfs
      · exact mono f hf hfs
  | redundant => exact hinv
  | unsolved hs =>
    refine ⟨fun f hf hfs => ?_, fun f hf hfs => ?_⟩
    · rcases List.mem_cons.1 hf with rfl | hf
      · exact absurd hfs hs
      · exact hinv.1 f hf hfs
    · rcases List.mem_cons.1 hf with rfl | hf
      · exact (hg.2 hs).mono hle.1
      · exact mono f hf hfs

variable (sig ϕ) in
/-- The shape of a solved fact. -/
inductive Shape (Fs : List (DFact Blind)) (f : DFact Blind) : Prop
  | ground : f.side = [] → f.t.Ground → Generated Fs f.t →
      (Gx ϕ f.t ∨ ∃ t t', f.t = sgn t t' ∧ Gx ϕ t ∧ Gx ϕ t') →
      (∀ g ts, f.t = .app g ts → ∀ v ∈ ts, Gx ϕ v) →
      (∀ v, Sub v f.t → v = f.t ∨ Gx ϕ v) → Shape Fs f
  | sym (g : Blind) (ys : List Nat) : g ∈ sig.syms → ys.Nodup → ys.length = sig.ar g →
      f.t = .app g (ys.map Term.var) → f.side.map Prod.snd = ys.map Term.var → Shape Fs f
  | s1 (t : Term Blind) (x : Nat) : f.t = sgn t (.var x) → f.side.map Prod.snd = [.var x] →
      Gx ϕ t → S1 ϕ Fs t → Shape Fs f
  | s2 (t : Term Blind) (x : Nat) : f.t = sgn (.var x) t → f.side.map Prod.snd = [.var x] →
      Gx ϕ t → S2 ϕ Fs t → Shape Fs f

theorem solved_shapeB {Fs : List (DFact Blind)} (hinv : BInv sig ϕ Fs) {f : DFact Blind}
    (hf : MemRen f Fs) (hs : f.Solved) : Shape sig ϕ Fs f := by
  obtain ⟨x, hx, β, hβ, rfl⟩ := hf
  have hxs : x.Solved := Side.solved_rename hs
  have hgen : x.side = [] → Generated Fs x.t := fun h1 => ⟨x.R.subst Term.idS, by
    have := Gen.fact x hx hxs Term.idS Term.idS Term.idS (fun X _ => Gen.var X) (by simp [h1])
    simpa only [Term.subst_id] using this⟩
  have hsnd : (x.side.rename β).map Prod.snd =
      (x.side.map Prod.snd).map (Term.subst (Term.ren β)) := by simp [Side.rename]
  rcases hinv.1 x hx hxs with ⟨h1, h2⟩ | ⟨g, hg, hq⟩ | ⟨t, h3⟩ | ⟨t, h3⟩ | ⟨h1, t, t', ht, hg1, hg2⟩
  · have ht : (x.rename β).t = x.t := Term.subst_ground h2.ground _
    refine .ground (by simp [DFact.rename, Side.rename, h1]) (ht ▸ h2.ground)
      (ht ▸ hgen h1) (Or.inl (ht ▸ h2)) (fun g ts he v hv => ?_)
      (fun v hv => Or.inr (ExtSubtermFrame.sub (ht ▸ h2) hv))
    rw [ht] at he
    exact ExtSubtermFrame.sub h2 (he ▸ Sub.arg hv)
  · obtain ⟨ys, h1, h2, h3, h4⟩ := symProj_equiv (hq.trans (proj_rename hβ x))
    exact .sym g ys hg h1 h2 h3 h4
  · have h3' := h3
    obtain ⟨z, ht, hside, hg⟩ := h3
    refine .s1 t (β z) ?_ ?_ hg ⟨x, hx, h3'⟩
    · show x.t.subst (Term.ren β) = _
      rw [ht]; simp [Term.subst_ground hg.ground, Term.ren]
    · show (x.side.rename β).map Prod.snd = _
      rw [hsnd, hside]; simp [Term.ren]
  · have h3' := h3
    obtain ⟨z, ht, hside, hg⟩ := h3
    refine .s2 t (β z) ?_ ?_ hg ⟨x, hx, h3'⟩
    · show x.t.subst (Term.ren β) = _
      rw [ht]; simp [Term.subst_ground hg.ground, Term.ren]
    · show (x.side.rename β).map Prod.snd = _
      rw [hsnd, hside]; simp [Term.ren]
  · have hgr : x.t.Ground := by
      rw [ht]; intro q hq
      simp only [Term.occ_app, List.mem_cons, List.not_mem_nil, or_false] at hq
      obtain ⟨u, rfl | rfl, hq⟩ := hq
      · exact hg1.ground q hq
      · exact hg2.ground q hq
    have htr : (x.rename β).t = x.t := Term.subst_ground hgr _
    refine .ground (by simp [DFact.rename, Side.rename, h1]) (htr ▸ hgr) (htr ▸ hgen h1)
      (Or.inr ⟨t, t', htr ▸ ht, hg1, hg2⟩) (fun g ts he v hv => ?_) (fun v hv => ?_)
    · rw [htr, ht] at he
      simp only [Term.app.injEq] at he
      rw [← he.2] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact hg1
      · exact hg2
    · rw [htr, ht] at hv ⊢
      rcases Sub.cases (f := Blind.sign) (ts := [t, t']) hv with e | ⟨u, hu, hs⟩
      · exact Or.inl e
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact Or.inr (ExtSubtermFrame.sub hg1 hs)
        · exact Or.inr (ExtSubtermFrame.sub hg2 hs)

/-- Solving a side condition `u` with a solved fact `f₂`: each variable of `u` is mapped to
an extended subterm of `ϕ` or to a variable of the new side conditions. -/
theorem solve_var {Fs : List (DFact Blind)} {f₂ : DFact Blind} (hsh : Shape sig ϕ Fs f₂)
    {u : Term Blind} (huv : ∀ x, u ≠ .var x) {σ : Nat → Term Blind} (hσ : IsMGU σ f₂.t u)
    (hd : ∀ y, u.vars y → ¬ f₂.Vars y) {y : Nat} (hy : u.vars y) :
    Gx ϕ (σ y) ∨ ∃ z, σ y = .var z ∧ ∃ s ∈ f₂.side.map Prod.snd, (s.subst σ).vars z := by
  obtain ⟨h, us, rfl⟩ : ∃ h us, u = .app h us := by
    cases u with
    | atom q => cases q with
      | var x => exact absurd rfl (huv x)
      | name n => simp [Term.vars] at hy
      | param w => simp [Term.vars] at hy
    | app h us => exact ⟨h, us, rfl⟩
  obtain ⟨uj, huj, hyj⟩ := Term.occ_app.1 hy
  have hsub : ∀ w : Term Blind, w.vars y → Sub (σ y) (w.subst σ) := fun w hw => by
    have := (occ_sub hw).subst σ; simpa using this
  have hf₂ : ∀ v, f₂.t.vars v → f₂.Vars v := fun v hv => Or.inr (Or.inl hv)
  cases hsh with
  | ground _ hg _ _ hargs _ =>
    left
    have e := hσ.1
    rw [Term.subst_ground hg, Term.subst_app] at e
    exact ExtSubtermFrame.sub (hargs _ _ e _ (List.mem_map_of_mem huj)) (hsub uj hyj)
  | sym g ys _ hnd _ h3 h4 =>
    right
    have hyys : y ∉ ys := fun hm => hd y hy (hf₂ y (by
      rw [h3]; exact Term.occ_app.2 ⟨_, List.mem_map_of_mem hm, .here⟩))
    have e := hσ.1
    rw [h3, Term.subst_app, Term.subst_app] at e
    obtain ⟨rfl, e2⟩ := Term.app.inj e
    have hl : ys.length = us.length := by
      have := congrArg List.length e2; simpa using this
    have hdz : ∀ y' ∈ ys, ∀ s ∈ us, ¬ s.vars y' := fun y' hy' s hs hv =>
      hd y' (Term.occ_app.2 ⟨s, hs, hv⟩) (hf₂ y' (by
        rw [h3]; exact Term.occ_app.2 ⟨_, List.mem_map_of_mem hy', .here⟩))
    rw [h3] at hσ
    obtain ⟨z, hz⟩ := mgu_zip_var hnd hl hdz hσ hyys
    refine ⟨z, hz, ?_⟩
    have hmem : uj.subst σ ∈ (ys.map Term.var).map (Term.subst σ) := by
      rw [e2]; exact List.mem_map_of_mem huj
    obtain ⟨s, hs, hse⟩ := List.mem_map.1 hmem
    refine ⟨s, by rw [h4]; exact hs, ?_⟩
    rw [hse]; exact Term.vars_subst.2 ⟨y, hyj, by rw [hz]; exact .here⟩
  | s1 t x' h3 h4 hg _ =>
    rw [h3] at hσ
    obtain ⟨u₁, u₂, hu⟩ := app2_of_mgu hσ.1 (by simp)
    simp only [Term.app.injEq] at hu
    obtain ⟨rfl, rfl⟩ := hu
    have e := hσ.1
    simp only [Term.subst_app, List.map_cons, List.map_nil, Term.subst_var, Term.app.injEq,
      List.cons.injEq, true_and, and_true, Term.subst_ground hg.ground] at e
    have hx' : ¬ (Term.app Blind.sign [u₁, u₂]).vars x' := fun hv => hd x' hv (hf₂ x' (by
      rw [h3]; exact Term.occ_app.2 ⟨_, by simp, .here⟩))
    have hx1 : ¬ u₁.vars x' := fun h => hx' (Term.occ_app.2 ⟨u₁, by simp, h⟩)
    have hx2 : ¬ u₂.vars x' := fun h => hx' (Term.occ_app.2 ⟨u₂, by simp, h⟩)
    by_cases h1 : u₁.vars y
    · left; exact ExtSubtermFrame.sub (e.1 ▸ hg) (hsub u₁ h1)
    · right
      have hyx : y ≠ x' := fun e => hx' (e ▸ hy)
      obtain ⟨z, hz⟩ := mgu_match_var hg.ground hx1 hx2 e.1.symm hσ h1 hyx
      refine ⟨z, hz, .var x', by rw [h4]; simp, ?_⟩
      have hy2 : u₂.vars y := by
        simp only [Term.vars, Term.occ_app, List.mem_cons, List.not_mem_nil, or_false] at hy
        obtain ⟨w, rfl | rfl, hw⟩ := hy
        · exact absurd hw h1
        · exact hw
      rw [Term.subst_var, e.2]
      exact Term.vars_subst.2 ⟨y, hy2, by rw [hz]; exact .here⟩
  | s2 t x' h3 h4 hg _ =>
    rw [h3] at hσ
    obtain ⟨u₁, u₂, hu⟩ := app2_of_mgu hσ.1 (by simp)
    simp only [Term.app.injEq] at hu
    obtain ⟨rfl, rfl⟩ := hu
    have e := hσ.1
    simp only [Term.subst_app, List.map_cons, List.map_nil, Term.subst_var, Term.app.injEq,
      List.cons.injEq, true_and, and_true, Term.subst_ground hg.ground] at e
    have hx' : ¬ (Term.app Blind.sign [u₁, u₂]).vars x' := fun hv => hd x' hv (hf₂ x' (by
      rw [h3]; exact Term.occ_app.2 ⟨_, by simp, .here⟩))
    have hx1 : ¬ u₁.vars x' := fun h => hx' (Term.occ_app.2 ⟨u₁, by simp, h⟩)
    have hx2 : ¬ u₂.vars x' := fun h => hx' (Term.occ_app.2 ⟨u₂, by simp, h⟩)
    by_cases h2 : u₂.vars y
    · left; exact ExtSubtermFrame.sub (e.2 ▸ hg) (hsub u₂ h2)
    · right
      have hyx : y ≠ x' := fun e => hx' (e ▸ hy)
      obtain ⟨z, hz⟩ := mgu_match_var hg.ground hx2 hx1 e.2.symm hσ.swap2 h2 hyx
      refine ⟨z, hz, .var x', by rw [h4]; simp, ?_⟩
      have hy1 : u₁.vars y := by
        simp only [Term.vars, Term.occ_app, List.mem_cons, List.not_mem_nil, or_false] at hy
        obtain ⟨w, rfl | rfl, hw⟩ := hy
        · exact hw
        · exact absurd hw h2
      rw [Term.subst_var, e.1]
      exact Term.vars_subst.2 ⟨y, hy1, by rw [hz]; exact .here⟩

/-- Narrowing inside `sign(A, B)` (no rule has `sign` at the root): one argument, an
extended subterm of `ϕ`, is rewritten. -/
theorem narrow_sgn {A B t₀ : Term Blind} {C : Ctx Blind} (hft : sgn A B = C.fill t₀)
    (htv : ∀ x, t₀ ≠ .var x) {l r : Term Blind} (hlr : (l, r) ∈ Rblind.rules)
    {σ : Nat → Term Blind} (hσ : IsMGU σ l t₀)
    (hA : Gx ϕ A ∨ ∃ x, A = .var x) (hB : Gx ϕ B ∨ ∃ x, B = .var x) :
    t₀.Ground ∧ ∃ A' B', (C.fill r).subst σ = sgn A' B' ∧
      ((Gx ϕ A' ∧ B' = B.subst σ) ∨ (A' = A.subst σ ∧ Gx ϕ B')) := by
  have hhead : ∀ ts, l.subst σ ≠ .app Blind.sign ts := by
    simp only [Rblind, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlr
    rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> intro ts h <;> simp at h
  cases C with
  | hole =>
    exfalso
    simp only [Ctx.fill] at hft
    have := hσ.1
    rw [← hft] at this
    exact hhead _ (this.trans (Term.subst_app ..))
  | app g pre C' post =>
    simp only [Ctx.fill, Term.app.injEq] at hft
    obtain ⟨rfl, hl⟩ := hft
    rcases pre with _ | ⟨p0, _ | ⟨p1, pre⟩⟩
    · simp only [List.nil_append, List.cons.injEq] at hl
      obtain ⟨hA0, rfl⟩ := hl
      rcases hA with hA | ⟨x, rfl⟩
      · have hAg := hA.ground
        have htg : t₀.Ground := hAg.sub ⟨C', hA0⟩
        have e : l.subst σ = t₀ := hσ.1.trans (Term.subst_ground htg σ)
        have hC' : C'.subst σ = C' := Ctx.subst_ground (hA0 ▸ hAg) σ
        refine ⟨htg, C'.fill (r.subst σ), B.subst σ, ?_, Or.inl ⟨?_, rfl⟩⟩
        · simp [Ctx.fill, Ctx.subst_fill, hC']
        · obtain ⟨w, hw, he⟩ := hA
          have := Step.mk C' l r σ hlr
          rw [e, ← hA0] at this
          exact ⟨w, hw, .step he this⟩
      · exact absurd (Sub.atom (show Sub t₀ (Term.var x) from ⟨C', hA0⟩)) (htv x)
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hl
      obtain ⟨rfl, hB0, hpost⟩ := hl
      have hpost' : post = [] := by
        cases post with
        | nil => rfl
        | cons _ _ => simp at hpost
      subst hpost'
      rcases hB with hB | ⟨x, rfl⟩
      · have hBg := hB.ground
        have htg : t₀.Ground := hBg.sub ⟨C', hB0⟩
        have e : l.subst σ = t₀ := hσ.1.trans (Term.subst_ground htg σ)
        have hC' : C'.subst σ = C' := Ctx.subst_ground (hB0 ▸ hBg) σ
        refine ⟨htg, A.subst σ, C'.fill (r.subst σ), ?_, Or.inr ⟨rfl, ?_⟩⟩
        · simp [Ctx.fill, Ctx.subst_fill, hC']
        · obtain ⟨w, hw, he⟩ := hB
          have := Step.mk C' l r σ hlr
          rw [e, ← hB0] at this
          exact ⟨w, hw, .step he this⟩
      · exact absurd (Sub.atom (show Sub t₀ (Term.var x) from ⟨C', hB0⟩)) (htv x)
    · simp at hl

/-- A `sign` argument that is an extended subterm of `ϕ` or a variable not instantiated. -/
theorem arg_fixed {A : Term Blind} {σ : Nat → Term Blind} (hA : Gx ϕ A ∨ ∃ x, A = .var x ∧ σ x = .var x) :
    A.subst σ = A ∧ (Gx ϕ A ∨ ∃ x, A = .var x) := by
  rcases hA with hA | ⟨x, rfl, hx⟩
  · exact ⟨Term.subst_ground hA.ground σ, Or.inl hA⟩
  · exact ⟨by simp [hx], Or.inr ⟨x, rfl⟩⟩

theorem goodB_narrowing (hsig : Blind.sign ∈ sig.syms ∧ sig.ar Blind.sign = 2) {kb : KB Blind}
    (hinv : BInv sig ϕ kb.facts) (hcov : ∀ f ∈ initFacts sig ϕ, Covered kb f) {f : DFact Blind}
    (hf : MemRen f kb.facts) (hs : f.Solved) {C : Ctx Blind} {t : Term Blind}
    (hft : f.t = C.fill t) (htv : ∀ x, t ≠ .var x) {l r : Term Blind}
    (hlr : (l, r) ∈ Rblind.rules) {σ : Nat → Term Blind} (hσ : IsMGU σ l t)
    (hdisj : ∀ x, f.Vars x → ¬ l.vars x) :
    GoodB sig ϕ kb.facts ⟨f.R, (C.fill r).subst σ, f.side.subst σ⟩ := by
  -- the result of narrowing inside `sign(A, B)`
  have hsgn : ∀ A B, f.t = sgn A B → (Gx ϕ A ∨ ∃ x, A = .var x ∧ f.t.vars x) →
      (Gx ϕ B ∨ ∃ x, B = .var x ∧ f.t.vars x) →
      (∀ p ∈ f.side, ∃ x, p.2 = .var x ∧ f.t.vars x) →
      GoodB sig ϕ kb.facts ⟨f.R, (C.fill r).subst σ, f.side.subst σ⟩ := by
    intro A B hAB hA hB hside
    have hA' : Gx ϕ A ∨ ∃ x, A = .var x := hA.imp_right fun ⟨x, h, _⟩ => ⟨x, h⟩
    have hB' : Gx ϕ B ∨ ∃ x, B = .var x := hB.imp_right fun ⟨x, h, _⟩ => ⟨x, h⟩
    obtain ⟨htg, A', B', he, hcase⟩ := narrow_sgn (hAB ▸ hft) htv hlr hσ hA' hB'
    have hfix : ∀ x, f.t.vars x → σ x = .var x := fun x hx =>
      hσ.2.2.1 x (hdisj x (Or.inr (Or.inl hx))) (Term.ground_noVars htg x)
    have hfixA := arg_fixed (σ := σ) (hA.imp_right fun ⟨x, h, hx⟩ => ⟨x, h, hfix x hx⟩)
    have hfixB := arg_fixed (σ := σ) (hB.imp_right fun ⟨x, h, hx⟩ => ⟨x, h, hfix x hx⟩)
    refine ⟨fun _ => Or.inr (Or.inr ⟨A', B', he, ?_⟩), fun hns => absurd ?_ hns⟩
    · rcases hcase with ⟨h1, rfl⟩ | ⟨rfl, h2⟩
      · rw [hfixB.1]; exact ⟨Or.inl h1, hfixB.2, Or.inl h1⟩
      · rw [hfixA.1]; exact ⟨hfixA.2, Or.inl h2, Or.inr h2⟩
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      obtain ⟨x, hx, hxt⟩ := hside q hq
      exact ⟨x, by simp [hx, hfix x hxt]⟩
  have hvt : ∀ x, (sgn (Term.var x) (Term.var x)).vars x := fun x =>
    Term.occ_app.2 ⟨_, by simp, .here⟩
  rcases solved_shapeB hinv hf hs with ⟨h1, hg, _, hgx, _, _⟩ | ⟨g, ys, hg, hnd, _, h3, h4⟩ |
    ⟨t₁, x, h3, h4, hgt, _⟩ | ⟨t₁, x, h3, h4, hgt, _⟩
  · rcases hgx with h2 | ⟨A, B, hAB, hA, hB⟩
    · -- type 1: a rewriting step on an extended subterm
      have hgr : (C.fill t).Ground := hft ▸ h2.ground
      have htg : t.Ground := hgr.sub ⟨C, rfl⟩
      have e : l.subst σ = t := hσ.1.trans (Term.subst_ground htg σ)
      have hstep : Step Rblind f.t ((C.fill r).subst σ) := by
        rw [Ctx.subst_fill, Ctx.subst_ground hgr σ, hft]
        have := Step.mk C l r σ hlr
        rwa [e] at this
      apply goodB_of_ext
      obtain ⟨w, hw, he⟩ := h2; exact ⟨w, hw, .step he hstep⟩
    · exact hsgn A B hAB (Or.inl hA) (Or.inl hB) (by simp [h1])
  · -- type 2: narrowing at the head of `g(x₁, …, xₖ)`
    have hC : C = .hole := by
      cases C with
      | hole => rfl
      | app h pre C' post =>
        rw [h3] at hft
        simp only [Ctx.fill, Term.app.injEq] at hft
        have hm : C'.fill t ∈ ys.map Term.var := by rw [hft.2]; simp
        obtain ⟨y, _, hy⟩ := List.mem_map.1 hm
        exact absurd (Sub.atom (show Sub t (Term.var y) from ⟨C', hy⟩)) (htv y)
    subst hC
    simp only [Ctx.fill] at hft ⊢
    have e1 := hσ.1
    rw [← hft, h3] at e1
    have hS : (f.side.subst σ).map Prod.snd = (ys.map Term.var).map (Term.subst σ) := by
      rw [side_subst_snd, h4]
    have hyl : ∀ y ∈ ys, ¬ l.vars y := fun y hy => hdisj y (Or.inr (Or.inl (by
      rw [h3]; exact Term.occ_app.2 ⟨_, List.mem_map_of_mem hy, .here⟩)))
    have hσ' : IsMGU σ (.app g (ys.map Term.var)) l := by rw [← h3, hft]; exact hσ.symm
    simp only [Rblind, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlr
    rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- `unblind(blind(x, y), y) → x`
      apply goodB_of_pre hcov
      rw [Term.subst_app, Term.subst_app] at e1
      obtain ⟨-, e2⟩ := Term.app.inj e1
      refine ⟨(Term.app Blind.blind [.var 0, .var 1]).subst σ, .base (Or.inl ?_),
        (Sub.arg (f := Blind.blind) (ts := [.var 0, .var 1]) (by simp)).subst σ⟩
      show _ ∈ (f.side.subst σ).map Prod.snd
      rw [hS, ← e2]; simp
    · -- `unblind(sign(blind(x, y), z), y) → sign(x, z)`
      apply goodB_of_sign hsig hcov
      rw [Term.subst_app, Term.subst_app] at e1
      obtain ⟨hgu, e2⟩ := Term.app.inj e1
      subst hgu
      have hl : ys.length = 2 := by
        have := congrArg List.length e2; simp at this; omega
      have hd : ∀ y ∈ ys, ∀ s ∈ [Term.app Blind.sign [Term.app Blind.blind [.var 0, .var 1],
          .var 2], Term.var 1], ¬ s.vars y := fun y hy s hs hv =>
        hyl y hy (Term.occ_app.2 ⟨s, hs, hv⟩)
      have h0 : (0 : Nat) ∉ ys := fun h => hyl 0 h (by simp [Term.vars])
      have h2 : (2 : Nat) ∉ ys := fun h => hyl 2 h (by simp [Term.vars])
      obtain ⟨z0, hz0⟩ := mgu_zip_var hnd (by simp [hl]) hd hσ' h0
      obtain ⟨z2, hz2⟩ := mgu_zip_var hnd (by simp [hl]) hd hσ' h2
      have hmem : (Term.app Blind.sign [Term.app Blind.blind [.var 0, .var 1], .var 2]).subst σ ∈
          (f.side.subst σ).map Prod.snd := by
        rw [hS, ← e2]; simp
      refine ⟨.var z0, .var z2, by simp [hz0, hz2], Or.inr ⟨z0, rfl, _, hmem, ?_⟩,
        Or.inr ⟨z2, rfl, _, hmem, ?_⟩⟩
      · exact Term.vars_subst.2 ⟨0, by simp [Term.vars], by rw [hz0]; exact .here⟩
      · exact Term.vars_subst.2 ⟨2, by simp [Term.vars], by rw [hz2]; exact .here⟩
    · -- `checksign(sign(x, y), pk(y)) → x`
      apply goodB_of_pre hcov
      rw [Term.subst_app, Term.subst_app] at e1
      obtain ⟨-, e2⟩ := Term.app.inj e1
      refine ⟨(Term.app Blind.sign [.var 0, .var 1]).subst σ, .base (Or.inl ?_),
        (Sub.arg (f := Blind.sign) (ts := [.var 0, .var 1]) (by simp)).subst σ⟩
      show _ ∈ (f.side.subst σ).map Prod.snd
      rw [hS, ← e2]; simp
  · -- `[sign(t, x) | x]`
    refine hsgn t₁ (.var x) h3 (Or.inl hgt) (Or.inr ⟨x, rfl, h3 ▸ Term.occ_app.2 ⟨_, by simp, .here⟩⟩) ?_
    intro p hp
    obtain ⟨X, hX⟩ := side_singleton h4
    rw [hX] at hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨x, rfl, h3 ▸ Term.occ_app.2 ⟨_, by simp, .here⟩⟩
  · -- `[sign(x, t) | x]`
    refine hsgn (.var x) t₁ h3 (Or.inr ⟨x, rfl, h3 ▸ Term.occ_app.2 ⟨_, by simp, .here⟩⟩) (Or.inl hgt) ?_
    intro p hp
    obtain ⟨X, hX⟩ := side_singleton h4
    rw [hX] at hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨x, rfl, h3 ▸ Term.occ_app.2 ⟨_, by simp, .here⟩⟩

theorem uinv_c_rename {f : DFact Blind} {α : Nat → Nat}
    (h : ∃ A B, f.t = sgn A B ∧ VArg ϕ f A ∧ VArg ϕ f B) :
    ∃ A B, (f.rename α).t = sgn A B ∧ VArg ϕ (f.rename α) A ∧ VArg ϕ (f.rename α) B := by
  obtain ⟨A, B, ht, hA, hB⟩ := h
  have hv : ∀ τ, VArg ϕ f τ → VArg ϕ (f.rename α) (τ.subst (Term.ren α)) := by
    rintro τ (hτ | ⟨x, rfl, s, hs, hx⟩)
    · rw [Term.subst_ground hτ.ground]; exact Or.inl hτ
    · refine Or.inr ⟨α x, by simp [Term.ren], s.subst (Term.ren α), ?_, ?_⟩
      · show _ ∈ (f.side.rename α).map Prod.snd
        simp only [Side.rename, List.map_map]
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hs
        exact List.mem_map.2 ⟨p, hp, rfl⟩
      · exact Term.vars_subst.2 ⟨x, hx, by simp [Term.ren]; exact .here⟩
  refine ⟨A.subst (Term.ren α), B.subst (Term.ren α), ?_, hv A hA, hv B hB⟩
  show f.t.subst (Term.ren α) = _
  rw [ht]; simp

theorem goodB_fSolving (hsig : Blind.sign ∈ sig.syms ∧ sig.ar Blind.sign = 2) {kb : KB Blind}
    (hinv : BInv sig ϕ kb.facts) (hcov : ∀ f ∈ initFacts sig ϕ, Covered kb f)
    {f₁ f₂ : DFact Blind} (h₁ : MemRen f₁ kb.facts) (h₂ : MemRen f₂ kb.facts)
    (hs₂ : f₂.Solved) {pre post : Side Blind} {X : Nat} {u : Term Blind}
    (hside : f₁.side = pre ++ (X, u) :: post) (huv : ∀ x, u ≠ .var x)
    {σ : Nat → Term Blind} (hσ : IsMGU σ f₂.t u) (hdisj : ∀ x, f₁.Vars x → ¬ f₂.Vars x) :
    GoodB sig ϕ kb.facts ⟨f₁.R.subst (Term.upd Term.idS X f₂.R), f₁.t.subst σ,
      Side.subst σ (pre ++ post) ++ f₂.side.subst σ⟩ := by
  have hS₀ : ∀ τ, τ ∈ (pre ++ post).map Prod.snd → τ.subst σ ∈
      (Side.subst σ (pre ++ post) ++ f₂.side.subst σ).map Prod.snd := fun τ hτ => by
    rw [List.map_append, side_subst_snd]
    exact List.mem_append_left _ (List.mem_map_of_mem hτ)
  have hS₂ : ∀ τ, τ ∈ f₂.side.map Prod.snd → τ.subst σ ∈
      (Side.subst σ (pre ++ post) ++ f₂.side.subst σ).map Prod.snd := fun τ hτ => by
    rw [List.map_append, side_subst_snd, side_subst_snd]
    exact List.mem_append_right _ (List.mem_map_of_mem hτ)
  have hsh := solved_shapeB hinv h₂ hs₂
  have hc : ∀ (f : DFact Blind), f = f₁ →
      (∃ A B, f.t = sgn A B ∧ VArg ϕ f A ∧ VArg ϕ f B) →
      GoodB sig ϕ kb.facts ⟨f₁.R.subst (Term.upd Term.idS X f₂.R), f₁.t.subst σ,
        Side.subst σ (pre ++ post) ++ f₂.side.subst σ⟩ := by
    rintro f rfl ⟨A, B, ht, hA, hB⟩
    apply goodB_of_sign hsig hcov
    have hv : ∀ τ, VArg ϕ f τ → VArg ϕ ⟨f.R.subst (Term.upd Term.idS X f₂.R), f.t.subst σ,
        Side.subst σ (pre ++ post) ++ f₂.side.subst σ⟩ (τ.subst σ) := by
      rintro τ (hτ | ⟨y, rfl, s, hs, hy⟩)
      · rw [Term.subst_ground hτ.ground]; exact Or.inl hτ
      · have hyf : f.Vars y := by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hs
          exact Or.inr (Or.inr ⟨p, hp, Or.inr hy⟩)
        by_cases hu : u.vars y
        · have hd : ∀ y, u.vars y → ¬ f₂.Vars y := fun y hy => hdisj y
            (Or.inr (Or.inr ⟨(X, u), by rw [hside]; simp, Or.inr hy⟩))
          rcases solve_var hsh huv hσ hd hu with hg | ⟨z, hz, s', hs', hz'⟩
          · exact Or.inl (by simpa using hg)
          · exact Or.inr ⟨z, by simpa using hz, _, hS₂ s' hs', hz'⟩
        · have hσy : σ y = .var y := hσ.2.2.1 y (fun h => hdisj y hyf (Or.inr (Or.inl h))) hu
          refine Or.inr ⟨y, by simpa using hσy, s.subst σ, hS₀ s ?_, Term.vars_subst.2 ⟨y, hy, by
            rw [hσy]; exact .here⟩⟩
          rw [hside] at hs
          simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hs ⊢
          rcases hs with h | rfl | h
          · exact Or.inl h
          · exact absurd hy hu
          · exact Or.inr h
    exact ⟨A.subst σ, B.subst σ, by show f.t.subst σ = _; rw [ht]; simp, hv A hA, hv B hB⟩
  obtain ⟨x, hx, α, hα, rfl⟩ := h₁
  have hxs : ¬ x.Solved := fun h => by
    obtain ⟨y, hy⟩ := Side.solved_rename' h α (X, u) (by
      rw [show (x.rename α).side = x.side.rename α from rfl] at hside; rw [hside]; simp)
    exact huv y hy
  rcases hinv.2 x hx hxs with ⟨w, hw, hsub⟩ | he | h5
  · apply goodB_of_pre hcov
    let θ : Nat → Term Blind := Term.comp (Term.ren α) σ
    have key : ∀ v : Term Blind, (v.subst (Term.ren α)).subst σ = v.subst θ :=
      fun v => Term.subst_subst _ _ v
    refine ⟨w.subst θ, hw.subst (fun τ hτ => ?_) (fun u hu => hu.gx.ground)
      (fun u hu => hu.gx.ground), ?_⟩
    · rcases hτ with hτ | hgl
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hτ
        have hp' : (α p.1, p.2.subst (Term.ren α)) ∈ pre ++ (X, u) :: post := by
          rw [← hside]
          exact List.mem_map_of_mem (f := fun p => (α p.1, p.2.subst (Term.ren α))) hp
        rw [← key]
        have hcases : (α p.1, p.2.subst (Term.ren α)) = (X, u) ∨
            (α p.1, p.2.subst (Term.ren α)) ∈ pre ++ post := by
          simp only [List.mem_append, List.mem_cons] at hp' ⊢
          rcases hp' with h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        rcases hcases with hq | hq
        · simp only [Prod.mk.injEq] at hq
          rw [hq.2, ← hσ.1]
          rcases hsh with ⟨_, hg, hgen, _, _, hsubs⟩ | ⟨g, ys, hg, _, hl, h3, h4⟩ |
            ⟨t, x', h3, h4, _, hS1⟩ | ⟨t, x', h3, h4, _, hS2⟩
          · rw [Term.subst_ground hg]; exact .base (Or.inr ⟨hg, hgen, hsubs⟩)
          · rw [h3, Term.subst_app]
            refine .app g _ hg (by simp [hl]) fun t ht => .base (Or.inl ?_)
            obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ht
            exact hS₂ v (by rw [h4]; exact hv)
          · rw [h3]
            have : (sgn t (.var x')).subst σ = sgn t (σ x') := by
              simp [Term.subst_ground hS1.gx.ground]
            rw [this]
            exact .s1 hS1 (.base (Or.inl (by
              have := hS₂ (.var x') (by rw [h4]; simp); simpa using this)))
          · rw [h3]
            have : (sgn (.var x') t).subst σ = sgn (σ x') t := by
              simp [Term.subst_ground hS2.gx.ground]
            rw [this]
            exact .s2 hS2 (.base (Or.inl (by
              have := hS₂ (.var x') (by rw [h4]; simp); simpa using this)))
        · exact .base (Or.inl (hS₀ _ (List.mem_map_of_mem (f := Prod.snd) hq)))
      · rw [Term.subst_ground hgl.1]; exact .base (Or.inr hgl)
    · rw [show (x.rename α).t = x.t.subst (Term.ren α) from rfl, key]
      exact hsub.subst θ
  · apply goodB_of_ext
    show ExtSubtermFrame Rblind ϕ ((x.t.subst (Term.ren α)).subst σ)
    rw [Term.subst_ground he.ground, Term.subst_ground he.ground]; exact he
  · exact hc _ rfl (uinv_c_rename h5)

theorem BuiltB.of_built {T E₁ E₂ : Term Blind → Prop} {v : Term Blind} (h : Built sig T v) :
    BuiltB sig T E₁ E₂ v := by
  induction h with
  | base ht => exact .base ht
  | app g ts hg hl _ ih => exact .app g ts hg hl ih

theorem inv_initB {ch : RecipeChoice Blind} {kb₀ : KB Blind} (hinit : Init ch sig ϕ kb₀) :
    BInv sig ϕ kb₀.facts := by
  have h := inv_init (R := Rblind) hinit
  refine ⟨fun f hf hs => ?_, fun f hf hs => ?_⟩
  · rcases h.1 f hf hs with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · obtain ⟨w, hw, hsub⟩ := h.2 f hf hs
    refine Or.inl ⟨w, BuiltB.of_built (Built.mono (fun τ hτ => ?_) hw), hsub⟩
    rcases hτ with hτ | ⟨he, hg⟩
    · exact Or.inl hτ
    · exact Or.inr ⟨he.ground, hg, fun v hv => Or.inr (ExtSubtermFrame.sub he hv)⟩

theorem inv_reachB (hsig : Blind.sign ∈ sig.syms ∧ sig.ar Blind.sign = 2)
    {ch : RecipeChoice Blind} {kb₀ kb : KB Blind} (hinit : Init ch sig ϕ kb₀)
    (hsat : SatStar Rblind ch kb₀ kb) : BInv sig ϕ kb.facts := by
  induction hsat with
  | refl => exact inv_initB hinit
  | tail a hs ih =>
    have hwf := reachable_wf hinit (.tail a hs)
    have hvk := reachable_varsOK hinit (.tail a hs)
    have hcov := reachable_covered hinit a
    cases hs with
    | narrowing f hf hs C t hft htv l r hlr σ hσ hd hu =>
      exact inv_updateB ih hu hwf hvk (goodB_narrowing hsig ih hcov hf hs hft htv hlr hσ hd)
    | fSolving f₁ f₂ h₁ h₂ hs₂ pre post X u hside _ huv σ hσ hd hu =>
      exact inv_updateB ih hu hwf hvk (goodB_fSolving hsig ih hcov h₁ h₂ hs₂ hside huv hσ hd)
    | unifying => exact ih
    | eSolving => exact ih

/-- Solving a side condition with a solved fact decreases the measure. -/
theorem measure_solveB {Fs : List (DFact Blind)} (hinv : BInv sig ϕ Fs) {f : DFact Blind}
    (hf : MemRen f Fs) (hs : f.Solved) {pre post : Side Blind} {X : Nat} {u : Term Blind}
    {σ : Nat → Term Blind} (hσ : IsMGU σ f.t u) (hu : ∀ x, u ≠ .var x)
    (hdisj : ∀ y, f.Vars y → ¬ listVars (u :: (pre ++ post).map Prod.snd) y) :
    LexLt (sideMeasure (Side.subst σ (pre ++ post) ++ f.side.subst σ))
      (sideMeasure (pre ++ (X, u) :: post)) := by
  rcases solved_shapeB hinv hf hs with ⟨h1, h2, _⟩ | ⟨g, ys, _, hnd, _, h3, h4⟩ |
    ⟨t, x', h3, h4, hg, _⟩ | ⟨t, x', h3, h4, hg, _⟩
  · rw [h1]
    simpa [Side.subst] using measure_type1 (pre := pre) (post := post) (X := X) h2 hσ hu
  · rw [h3] at hσ
    refine measure_type2 hnd (fun y hy => hdisj y (Or.inr (Or.inl ?_))) hσ hu h4
    rw [h3]; exact Term.occ_app.2 ⟨_, List.mem_map_of_mem hy, .here⟩
  · rw [h3] at hσ
    refine measure_type3' hg.ground (hdisj x' (Or.inr (Or.inl ?_))) hσ hu h4
    rw [h3]; exact Term.occ_app.2 ⟨_, by simp, .here⟩
  · rw [h3] at hσ
    refine measure_type3 hg.ground (hdisj x' (Or.inr (Or.inl ?_))) hσ hu h4
    rw [h3]; exact Term.occ_app.2 ⟨_, by simp, .here⟩

/-- `Q(ϕ)` for `E_blind`: the projections of the solved facts. -/
noncomputable def QBlind (sig : Signature Blind) (ϕ : Frame Blind) : List (Proj Blind) :=
  let L := Classical.choose (extSubtermFrame_finite Rblind_terminating ϕ)
  L.map (fun t => ⟨t, []⟩) ++ sig.syms.map (fun g => symProj g (sig.ar g)) ++
    L.map (fun t => ⟨sgn t (.var 0), [.var 0]⟩) ++ L.map (fun t => ⟨sgn (.var 0) t, [.var 0]⟩) ++
    L.flatMap (fun t => L.map fun t' => ⟨sgn t t', []⟩)

end CK.BlindT

namespace CK.Examples

open CK.BlindT

/-- **Section 5.2.4** (Lemma 13 and Proposition 3): the saturation terminates for blind
signatures (assuming, as the paper does, that `sign` is in the signature). -/
theorem blind_terminates (sig : Signature Blind) (ch : RecipeChoice Blind) (huni : Uniform ch)
    (hsig : Blind.sign ∈ sig.syms ∧ sig.ar Blind.sign = 2) :
    SatTerminates Rblind ch sig := by
  have hL : ∀ ϕ : Frame Blind, ∀ v, ExtSubtermFrame Rblind ϕ v →
      v ∈ Classical.choose (extSubtermFrame_finite Rblind_terminating ϕ) := fun ϕ =>
    Classical.choose_spec (extSubtermFrame_finite Rblind_terminating ϕ)
  refine proposition3 Rblind ch sig huni (fun ϕ => QBlind sig ϕ) (fun f => sideMeasure f.side)
    (fun e => sideMeasure e.side) LexLt LexLt lexLt_wf lexLt_wf
    (fun f π hπ => sideMeasure_rename hπ f.side) (fun e π hπ => sideMeasure_rename hπ e.side)
    ?_ ?_ ?_
  · intro ϕ kb₀ kb hinit hsat f hf hs
    have hmem : ∀ q, q ∈ QBlind sig ϕ → ∃ q' ∈ QBlind sig ϕ, Proj.Equiv q' q :=
      fun q hq => ⟨q, hq, Proj.Equiv.refl _⟩
    rcases (inv_reachB hsig hinit hsat).1 f hf hs with ⟨h1, h2⟩ | ⟨g, hg, hq⟩ | ⟨t, h3⟩ |
      ⟨t, h3⟩ | ⟨h1, t, t', ht, hg1, hg2⟩
    · have : f.proj = ⟨f.t, []⟩ := by simp [DFact.proj, h1]
      rw [this]
      exact hmem _ (by simp only [QBlind, List.mem_append]; exact Or.inl (Or.inl (Or.inl
        (Or.inl (List.mem_map_of_mem (hL ϕ _ h2))))))
    · exact ⟨_, by simp only [QBlind, List.mem_append]; exact Or.inl (Or.inl (Or.inl
        (Or.inr (List.mem_map_of_mem hg)))), hq⟩
    · obtain ⟨x, ht, hside, hgx⟩ := h3
      refine ⟨⟨sgn t (.var 0), [.var 0]⟩, by
        simp only [QBlind, List.mem_append]
        exact Or.inl (Or.inl (Or.inr (List.mem_map_of_mem
          (f := fun t => (⟨sgn t (.var 0), [.var 0]⟩ : Proj Blind)) (hL ϕ _ hgx)))),
        swap 0 x, swap_bij 0 x, ?_⟩
      have : f.proj = ⟨sgn t (.var x), [.var x]⟩ := by simp [DFact.proj, ht, hside]
      rw [this]
      simp [Term.subst_ground hgx.ground, Term.ren, swap]
    · obtain ⟨x, ht, hside, hgx⟩ := h3
      refine ⟨⟨sgn (.var 0) t, [.var 0]⟩, by
        simp only [QBlind, List.mem_append]
        exact Or.inl (Or.inr (List.mem_map_of_mem
          (f := fun t => (⟨sgn (.var 0) t, [.var 0]⟩ : Proj Blind)) (hL ϕ _ hgx))),
        swap 0 x, swap_bij 0 x, ?_⟩
      have : f.proj = ⟨sgn (.var x) t, [.var x]⟩ := by simp [DFact.proj, ht, hside]
      rw [this]
      simp [Term.subst_ground hgx.ground, Term.ren, swap]
    · have : f.proj = ⟨sgn t t', []⟩ := by simp [DFact.proj, h1, ht]
      rw [this]
      exact hmem _ (by
        simp only [QBlind, List.mem_append]
        exact Or.inr (List.mem_flatMap.2 ⟨t, hL ϕ _ hg1, List.mem_map_of_mem
          (f := fun t' => (⟨sgn t t', []⟩ : Proj Blind)) (hL ϕ _ hg2)⟩))
  · intro ϕ kb₀ kb hinit hsat f₁ f₀ hi
    obtain ⟨f₂, pre, post, X, u, σ, _, h₂, hs₂, hside, _, hu, hσ, hd, rfl⟩ := hi
    show LexLt (sideMeasure _) (sideMeasure f₁.side)
    rw [hside]
    exact measure_solveB (inv_reachB hsig hinit hsat) h₂ hs₂ hσ hu fun y hy hl =>
      hd y (by
        obtain ⟨p, hp, h⟩ := side_vars_of_listVars hside hl
        exact Or.inr (Or.inr ⟨p, hp, Or.inr h⟩)) hy
  · intro ϕ kb₀ kb hinit hsat e₁ e₀ hi
    obtain ⟨f, pre, post, Y, s, σ, _, hf, hs, hside, _, hsv, hσ, hd, rfl⟩ := hi
    show LexLt (sideMeasure _) (sideMeasure e₁.side)
    rw [hside]
    exact measure_solveB (inv_reachB hsig hinit hsat) hf hs hσ.symm hsv fun y hy hl =>
      hd y (by
        obtain ⟨p, hp, h⟩ := side_vars_of_listVars hside hl
        exact Or.inr (Or.inr ⟨p, hp, Or.inr h⟩)) hy

end CK.Examples
