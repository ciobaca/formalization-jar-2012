import ComputingKnowledge.HomMeasures
import ComputingKnowledge.FairCompleteness

/-!
# Lemma 16 for `E_hom`: every fair run adds finitely many solved facts

For a frame in normal form, every context fact `[C | Δ]` of a reachable knowledge base has a
*decomposition* `CB P C`: `C` is built from *leaves* (ground terms in normal form, subterms of
the initial facts) by `enc(·, k)`, `dec(·, k)` (with `k` a variable or a ground decomposed
term) and `pair(·, ·)`. Along a fair run, the leaves of a fact are eventually generated as
soon as its side terms are (`Lf`). The leaves lie in a finite set, so after some step every
leaf of a solved context fact is generated, hence so is its term, and no further solved fact
is useful.
-/

namespace CK.HomT

/-! ### Normal forms -/

theorem nf_sub {u v : Tm} (hv : NormalForm Rhom v) (h : Sub u v) : NormalForm Rhom u := by
  intro w hw
  obtain ⟨C, rfl⟩ := h
  cases hw with
  | mk D l r σ hlr =>
    have := Step.mk (R := Rhom) (C.comp D) l r σ hlr
    rw [Ctx.comp_fill, Ctx.comp_fill] at this
    exact hv _ this

theorem lhs_not_var {l r : Tm} (hlr : (l, r) ∈ Rhom.rules) (σ : Nat → Tm) (x : Nat) :
    l.subst σ ≠ .var x := by
  intro e
  obtain ⟨z, hz⟩ := var_of_subst_var e
  simp only [Rhom, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlr
  rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hz

theorem nf_var (x : Nat) : NormalForm Rhom (.var x : Tm) := by
  intro w hw
  generalize hu : (Term.var x : Tm) = u at hw
  cases hw with
  | mk C l r σ hlr =>
    cases C with
    | hole => exact lhs_not_var hlr σ x hu.symm
    | app => simp [Ctx.fill] at hu

/-- A step from a term whose arguments are in normal form is at the root. -/
theorem step_root {g : Hom} {ts : List Tm} (hts : ∀ a ∈ ts, NormalForm Rhom a) {v : Tm}
    (h : Step Rhom (.app g ts) v) :
    ∃ l r σ, (l, r) ∈ Rhom.rules ∧ Term.app g ts = l.subst σ ∧ v = r.subst σ := by
  generalize hu : (Term.app g ts : Tm) = u at h
  cases h with
  | mk C l r σ hlr =>
    cases C with
    | hole => exact ⟨l, r, σ, hlr, by simpa [Ctx.fill] using hu, by simp [Ctx.fill]⟩
    | app g' pre C post =>
      simp only [Ctx.fill, Term.app.injEq] at hu
      obtain ⟨rfl, rfl⟩ := hu
      exact absurd (Step.mk C l r σ hlr) (hts _ (by simp) _)

theorem plus_det {t a t' : Tm} (h1 : ∀ v, Step Rhom t v → v = a) (ha : NormalForm Rhom a)
    (h : Plus (Step Rhom) t t') : t' = a := by
  induction h with
  | single h => exact h1 _ h
  | tail _ h ih => subst ih; exact absurd h (ha _)

theorem steps_fst {a b : Tm} (h : NormalForm Rhom (pairT a b)) :
    ∀ v, Step Rhom (.app .fst [pairT a b]) v → v = a := by
  intro v hv
  obtain ⟨l, r, σ, hlr, e, rfl⟩ := step_root (by simpa using h) hv
  simp only [Rhom, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlr
  rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at e
  simp [e.1]

theorem steps_snd {a b : Tm} (h : NormalForm Rhom (pairT a b)) :
    ∀ v, Step Rhom (.app .snd [pairT a b]) v → v = b := by
  intro v hv
  obtain ⟨l, r, σ, hlr, e, rfl⟩ := step_root (by simpa using h) hv
  simp only [Rhom, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlr
  rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at e
  simp [e.2]

theorem steps_dec {a b : Tm} (h : NormalForm Rhom (.app .enc [a, b])) :
    ∀ v, Step Rhom (.app .dec [.app .enc [a, b], b]) v → v = a := by
  have hb : NormalForm Rhom b := nf_sub h ⟨.app .enc [a] .hole [], rfl⟩
  intro v hv
  obtain ⟨l, r, σ, hlr, e, rfl⟩ := step_root (by simp; exact ⟨h, hb⟩) hv
  simp only [Rhom, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlr
  rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at e
  simp [e.1]

theorem step_fst (a b : Tm) : Step Rhom (.app .fst [pairT a b]) a := by
  have := Step.mk (R := Rhom) .hole (.app .fst [.app .pair [.var 0, .var 1]]) (.var 0)
    (fun z => if z = 0 then a else b) (by simp [Rhom])
  simpa [Ctx.fill] using this

theorem step_snd (a b : Tm) : Step Rhom (.app .snd [pairT a b]) b := by
  have := Step.mk (R := Rhom) .hole (.app .snd [.app .pair [.var 0, .var 1]]) (.var 1)
    (fun z => if z = 0 then a else b) (by simp [Rhom])
  simpa [Ctx.fill] using this

theorem step_dec (a b : Tm) : Step Rhom (.app .dec [.app .enc [a, b], b]) a := by
  have := Step.mk (R := Rhom) .hole (.app .dec [.app .enc [.var 0, .var 1], .var 1]) (.var 0)
    (fun z => if z = 0 then a else b) (by simp [Rhom])
  simpa [Ctx.fill] using this

/-! ### Decomposed context terms -/

/-- `CB P t`: `t` is built from leaves satisfying `P` (ground) by `pair(·, ·)`, and by
`enc(·, k)`, `dec(·, k)` with `k` a variable or a ground decomposed term. -/
inductive CB (P : Tm → Prop) : Tm → Prop
  | leaf {t : Tm} : t.Ground → P t → CB P t
  | kvar {g : Hom} {c : Tm} (x : Nat) : (g = .enc ∨ g = .dec) → CB P c →
      CB P (.app g [c, .var x])
  | kgr {g : Hom} {c k : Tm} : (g = .enc ∨ g = .dec) → CB P c → CB P k → k.Ground →
      CB P (.app g [c, k])
  | pair {a b : Tm} : CB P a → CB P b → CB P (pairT a b)

/-- A key: a variable, or a ground decomposed term. -/
def KeyQ (Q : Tm → Prop) (u : Tm) : Prop := (∃ y, u = .var y) ∨ (u.Ground ∧ CB Q u)

theorem CB.mono {P Q : Tm → Prop} (hPQ : ∀ u, P u → Q u) {t : Tm} (h : CB P t) : CB Q t := by
  induction h with
  | leaf hg hp => exact .leaf hg (hPQ _ hp)
  | kvar x hg _ ih => exact .kvar x hg ih
  | kgr hg _ _ hk ih1 ih2 => exact .kgr hg ih1 ih2 hk
  | pair _ _ ih1 ih2 => exact .pair ih1 ih2

theorem CB.ctxt {P : Tm → Prop} {t : Tm} (h : CB P t) : Ctxt t := by
  induction h with
  | leaf hg _ => exact .leaf hg
  | kvar x hg _ ih => rcases hg with rfl | rfl; exact .enc ih (Or.inl ⟨x, rfl⟩); exact .dec ih (Or.inl ⟨x, rfl⟩)
  | kgr hg _ _ hk ih _ => rcases hg with rfl | rfl; exact .enc ih (Or.inr hk); exact .dec ih (Or.inr hk)
  | pair _ _ ih1 ih2 => exact .pair ih1 ih2

theorem KeyQ.app2 {Q : Tm → Prop} {g : Hom} {c u : Tm} (hg : g = .enc ∨ g = .dec) (hc : CB Q c)
    (hu : KeyQ Q u) : CB Q (.app g [c, u]) := by
  rcases hu with ⟨y, rfl⟩ | ⟨hg', hq⟩
  · exact .kvar y hg hc
  · exact .kgr hg hc hq hg'

theorem occ2_1 {g : Hom} {a b : Tm} {x : Nat} (h : a.vars x) : (Term.app g [a, b]).vars x :=
  Term.occ_app.2 ⟨_, by simp, h⟩

theorem occ2_2 {g : Hom} {a b : Tm} {x : Nat} (h : b.vars x) : (Term.app g [a, b]).vars x :=
  Term.occ_app.2 ⟨_, by simp, h⟩

theorem CB.subst {P Q : Tm → Prop} (hPQ : ∀ u, P u → Q u) {t : Tm} (h : CB P t) {σ : Nat → Tm}
    (hσ : ∀ x, t.vars x → KeyQ Q (σ x)) : CB Q (t.subst σ) := by
  induction h with
  | leaf hg hp => rw [Term.subst_ground hg]; exact .leaf hg (hPQ _ hp)
  | kvar x hg _ ih =>
    simp only [Term.subst_app, List.map_cons, List.map_nil, Term.subst_var]
    exact KeyQ.app2 hg (ih fun z hz => hσ z (occ2_1 hz)) (hσ x (occ2_2 .here))
  | kgr hg _ hk hkg ih _ =>
    simp only [Term.subst_app, List.map_cons, List.map_nil, Term.subst_ground hkg]
    exact .kgr hg (ih fun z hz => hσ z (occ2_1 hz)) (hk.mono hPQ) hkg
  | pair _ _ ih1 ih2 =>
    simp only [pairT, Term.subst_app, List.map_cons, List.map_nil]
    exact .pair (ih1 fun z hz => hσ z (occ2_1 hz)) (ih2 fun z hz => hσ z (occ2_2 hz))

theorem CB.inv2 {P : Tm → Prop} {g : Hom} {a b : Tm} (h : CB P (.app g [a, b])) :
    ((Term.app g [a, b]).Ground ∧ P (.app g [a, b])) ∨ (g = .pair ∧ CB P a ∧ CB P b) ∨
    ((g = .enc ∨ g = .dec) ∧ CB P a ∧ ((∃ x, b = .var x) ∨ (b.Ground ∧ CB P b))) := by
  generalize hu : Term.app g [a, b] = u at h
  cases h with
  | leaf hg hp => subst hu; exact Or.inl ⟨hg, hp⟩
  | kvar x hg hc => simp at hu; obtain ⟨rfl, rfl, rfl⟩ := hu; exact Or.inr (Or.inr ⟨hg, hc, Or.inl ⟨x, rfl⟩⟩)
  | kgr hg hc hk hkg => simp at hu; obtain ⟨rfl, rfl, rfl⟩ := hu; exact Or.inr (Or.inr ⟨hg, hc, Or.inr ⟨hkg, hk⟩⟩)
  | pair ha hb => simp at hu; obtain ⟨rfl, rfl, rfl⟩ := hu; exact Or.inr (Or.inl ⟨rfl, ha, hb⟩)

/-- Narrowing below the root of a decomposed term, given the result at the redex. -/
theorem CB.fill_narrow {P Q : Tm → Prop} (hPQ : ∀ u, P u → Q u)
    (hnf : ∀ u, P u → NormalForm Rhom u) {l r : Tm} (hlr : (l, r) ∈ Rhom.rules) {σ : Nat → Tm}
    {t : Tm} (hσ : l.subst σ = t.subst σ) (htv : ∀ x, t ≠ .var x)
    (hroot : CB P t → CB Q (r.subst σ)) {T : Tm} (hT : CB P T) (C : Ctx Hom)
    (hft : T = C.fill t) (hkey : ∀ x, T.vars x → KeyQ Q (σ x)) :
    CB Q ((C.fill r).subst σ) := by
  have nored : ∀ D : Ctx Hom, (D.fill t).Ground → ¬ NormalForm Rhom (D.fill t) := by
    intro D hg hn
    have htg : t.Ground := hg.sub ⟨D, rfl⟩
    have := Step.mk (R := Rhom) D l r σ hlr
    rw [hσ, Term.subst_ground htg] at this
    exact hn _ this
  have gr : ∀ D : Ctx Hom, (D.fill t).Ground → ((D.fill r).subst σ).Ground := by
    intro D hg
    have htg : t.Ground := hg.sub ⟨D, rfl⟩
    rw [Ctx.subst_fill, Ctx.subst_ground hg σ]
    exact ground_fill hg (ground_rhs hlr (by rw [hσ, Term.subst_ground htg]; exact htg))
  induction hT generalizing C with
  | leaf hg hp => subst hft; exact absurd (hnf _ hp) (nored C hg)
  | @kvar g c x hg hc ih =>
    cases C with
    | hole => simp only [Ctx.fill] at hft ⊢; subst hft; exact hroot (.kvar x hg hc)
    | app g' pre C post =>
      simp only [Ctx.fill, Term.app.injEq] at hft
      obtain ⟨rfl, hft⟩ := hft
      rcases pre with _ | ⟨p, _ | ⟨q, pre⟩⟩ <;> simp at hft
      · obtain ⟨rfl, rfl⟩ := hft
        simp only [Ctx.fill, List.nil_append, Term.subst_app, List.map_cons, List.map_nil,
          Term.subst_var]
        exact KeyQ.app2 hg (ih C rfl fun z hz => hkey z (occ2_1 hz)) (hkey x (occ2_2 .here))
      · obtain ⟨rfl, hx, rfl⟩ := hft
        cases C with
        | hole => exact absurd hx.symm (htv x)
        | app => simp [Ctx.fill] at hx
  | @kgr g c k hg hc hk hkg ihc ihk =>
    cases C with
    | hole => simp only [Ctx.fill] at hft ⊢; subst hft; exact hroot (.kgr hg hc hk hkg)
    | app g' pre C post =>
      simp only [Ctx.fill, Term.app.injEq] at hft
      obtain ⟨rfl, hft⟩ := hft
      rcases pre with _ | ⟨p, _ | ⟨q, pre⟩⟩ <;> simp at hft
      · obtain ⟨rfl, rfl⟩ := hft
        simp only [Ctx.fill, List.nil_append, Term.subst_app, List.map_cons, List.map_nil,
          Term.subst_ground hkg]
        exact .kgr hg (ihc C rfl fun z hz => hkey z (occ2_1 hz)) (hk.mono hPQ) hkg
      · obtain ⟨rfl, rfl, rfl⟩ := hft
        simp only [Ctx.fill, List.cons_append, List.nil_append, Term.subst_app, List.map_cons,
          List.map_nil]
        exact .kgr hg (hc.subst hPQ fun z hz => hkey z (occ2_1 hz))
          (ihk C rfl fun z hz => hkey z (occ2_2 hz)) (gr C hkg)
  | @pair a b ha hb iha ihb =>
    cases C with
    | hole => simp only [Ctx.fill] at hft ⊢; subst hft; exact hroot (.pair ha hb)
    | app g' pre C post =>
      simp only [pairT, Ctx.fill, Term.app.injEq] at hft
      obtain ⟨rfl, hft⟩ := hft
      rcases pre with _ | ⟨p, _ | ⟨q, pre⟩⟩ <;> simp at hft
      · obtain ⟨rfl, rfl⟩ := hft
        simp only [Ctx.fill, List.nil_append, Term.subst_app, List.map_cons, List.map_nil]
        exact .pair (iha C rfl fun z hz => hkey z (occ2_1 hz))
          (hb.subst hPQ fun z hz => hkey z (occ2_2 hz))
      · obtain ⟨rfl, rfl, rfl⟩ := hft
        simp only [Ctx.fill, List.cons_append, List.nil_append, Term.subst_app, List.map_cons,
          List.map_nil]
        exact .pair (ha.subst hPQ fun z hz => hkey z (occ2_1 hz))
          (ihb C rfl fun z hz => hkey z (occ2_2 hz))

/-- R3 at `dec(enc(c₁, k'), k)`: a unifier `ρ` of `k` and `k'` keeping `x` a variable shows
that the most general unifier keeps `x` a variable. -/
theorem r3_var {σ : Nat → Tm} {c₁ k' k : Tm}
    (hσ : IsMGU σ (.app .dec [.app .enc [.var 0, .var 1], .var 1])
      (.app .dec [.app .enc [c₁, k'], k]))
    (hvt : ∀ x, (Term.app Hom.dec [Term.app Hom.enc [c₁, k'], k]).vars x → x ≠ 0 ∧ x ≠ 1)
    (ρ : Nat → Tm) (hρ : k.subst ρ = k'.subst ρ) {x y : Nat}
    (hx : (Term.app Hom.dec [Term.app Hom.enc [c₁, k'], k]).vars x) (hy : ρ x = .var y) :
    ∃ w, σ x = .var w := by
  let θ : Nat → Tm := fun z => if z = 0 then c₁.subst ρ else if z = 1 then k'.subst ρ else ρ z
  have hθt : ∀ z, (Term.app Hom.dec [Term.app Hom.enc [c₁, k'], k]).vars z → θ z = ρ z :=
    fun z hz => by obtain ⟨h0, h1⟩ := hvt z hz; simp [θ, h0, h1]
  exact mgu_var hσ (θ := θ) (by rw [Term.subst_congr hθt]; simp [θ, hρ])
    (by rw [hθt x hx]; exact hy)

theorem var_eq {x y : Nat} (h : (Term.var y : Tm).vars x) : x = y := by
  simpa [Term.vars] using h

/-- Narrowing at the root of a decomposed term `g(c, k)` with `g ∈ {enc, dec}`. -/
theorem root_key {P Q : Tm → Prop} (hPQ : ∀ u, P u → Q u)
    (hpair : ∀ a b, P (pairT a b) → Q a ∧ Q b)
    (henc : ∀ a b, P (.app .enc [a, b]) → (Q b ∨ CB P b) → Q a)
    {g : Hom} {c k : Tm} (hg : g = .enc ∨ g = .dec) (hc : CB P c)
    (hk : (∃ x, k = .var x) ∨ (k.Ground ∧ CB P k))
    {l r : Tm} (hlr : (l, r) ∈ Rhom.rules) {σ : Nat → Tm} (hσ : IsMGU σ l (.app g [c, k]))
    (hd : ∀ x, (Term.app g [c, k]).vars x → ¬ l.vars x)
    (hvar : ∀ x a, (Term.app g [c, k]).vars x → P (.app .enc [a, σ x]) → Q (σ x)) :
    CB Q (r.subst σ) ∧ ∀ x, (Term.app g [c, k]).vars x → KeyQ Q (σ x) := by
  have e := hσ.1
  have fix : ∀ θ : Nat → Tm, l.subst θ = Term.app g [c, k] →
      (∀ x, (Term.app g [c, k]).vars x → θ x = .var x) →
      ∀ x, (Term.app g [c, k]).vars x → KeyQ Q (σ x) := by
    intro θ eθ hfix x hx
    exact Or.inl (mgu_var hσ (by rw [eθ, subst_fix hfix]) (hfix x hx))
  have hkσ : (∀ x, (Term.app g [c, k]).vars x → KeyQ Q (σ x)) → KeyQ Q (k.subst σ) := by
    intro h
    rcases hk with ⟨x, rfl⟩ | ⟨hkg, hk⟩
    · rw [Term.subst_var]; exact h x (occ2_2 .here)
    · rw [Term.subst_ground hkg]; exact Or.inr ⟨hkg, hk.mono hPQ⟩
  have hargs : ∀ c₁ c₂, CB P (pairT c₁ c₂) → (∀ x, (pairT c₁ c₂).vars x → KeyQ Q (σ x)) →
      CB Q (c₁.subst σ) ∧ CB Q (c₂.subst σ) := by
    intro c₁ c₂ h hK
    rcases h.inv2 with ⟨hgr, hp⟩ | ⟨_, h1, h2⟩ | ⟨hg', _⟩
    · have := ground_app.1 hgr
      rw [Term.subst_ground (this c₁ (by simp)), Term.subst_ground (this c₂ (by simp))]
      exact ⟨.leaf (this c₁ (by simp)) (hpair _ _ hp).1, .leaf (this c₂ (by simp)) (hpair _ _ hp).2⟩
    · exact ⟨h1.subst hPQ fun x hx => hK x (occ2_1 hx), h2.subst hPQ fun x hx => hK x (occ2_2 hx)⟩
    · rcases hg' with h | h <;> cases h
  simp only [Rhom, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlr
  rcases hg with rfl | rfl <;>
    rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at e
  · -- R4 at `enc(pair(c₁, c₂), k)`
    obtain ⟨e1, e2⟩ := e
    obtain ⟨c₁, c₂, rfl⟩ := app2_of_subst hc.ctxt.not_var e1.symm
    have hK := fix (fun z => if z = 0 then c₁ else if z = 1 then c₂ else if z = 2 then k
      else .var z) (by simp) fun x hx => by
        have h := hd x hx
        simp [Term.vars, Term.occ_app] at h
        obtain ⟨⟨h0, h1⟩, h2⟩ := h
        simp [h0, h1, h2]
    simp at e1
    obtain ⟨h1, h2⟩ := hargs c₁ c₂ hc fun x hx => hK x (occ2_1 hx)
    refine ⟨?_, hK⟩
    simp only [Term.subst_app, List.map_cons, List.map_nil, Term.subst_var]
    rw [e1.1, e1.2, e2]
    exact .pair (KeyQ.app2 (Or.inl rfl) h1 (hkσ hK)) (KeyQ.app2 (Or.inl rfl) h2 (hkσ hK))
  · -- R3 at `dec(enc(c₁, k'), k)`
    obtain ⟨e1, e2⟩ := e
    obtain ⟨c₁, k', rfl⟩ := app2_of_subst hc.ctxt.not_var e1.symm
    simp at e1
    have ekk : k.subst σ = k'.subst σ := e2.symm.trans e1.2
    have hvt : ∀ x, (Term.app Hom.dec [Term.app Hom.enc [c₁, k'], k]).vars x →
        x ≠ 0 ∧ x ≠ 1 := by
      intro x hx; have h := hd x hx; simp [Term.vars, Term.occ_app] at h; exact h
    rw [Term.subst_var, e1.1]
    rcases hc.inv2 with ⟨hgr, hp⟩ | ⟨hpe, _⟩ | ⟨_, hc₁, hk'⟩
    · have g1 := (ground_app.1 hgr) c₁ (by simp)
      have g2 := (ground_app.1 hgr) k' (by simp)
      rw [Term.subst_ground g1]
      rcases hk with ⟨x, rfl⟩ | ⟨hkg, hkP⟩
      · have hσx : σ x = k' := by
          rw [Term.subst_var] at ekk; rw [ekk, Term.subst_ground g2]
        have hQk' : Q k' := by
          have := hvar x c₁ (occ2_2 .here) (by rw [hσx]; exact hp); rwa [hσx] at this
        refine ⟨.leaf g1 (henc _ _ hp (Or.inl hQk')), fun y hy => ?_⟩
        have : y = x := by
          rcases Term.occ_app.1 hy with ⟨u, hu, hyu⟩
          simp at hu
          rcases hu with rfl | rfl
          · exact absurd hyu (Term.ground_noVars hgr y)
          · exact var_eq hyu
        subst this; rw [hσx]; exact Or.inr ⟨g2, .leaf g2 hQk'⟩
      · have hkk : k = k' := by
          rw [Term.subst_ground hkg, Term.subst_ground g2] at ekk; exact ekk
        subst hkk
        refine ⟨.leaf g1 (henc _ _ hp (Or.inr hkP)), fun y hy => absurd hy
          (Term.ground_noVars (ground_app.2 fun u hu => ?_) y)⟩
        simp at hu; rcases hu with rfl | rfl
        · exact hgr
        · exact hkg
    · cases hpe
    · have hkeys : ∀ x, (Term.app Hom.dec [Term.app Hom.enc [c₁, k'], k]).vars x →
          KeyQ Q (σ x) := by
        intro x hx
        rcases hk with ⟨a, rfl⟩ | ⟨hkg, hkP⟩ <;> rcases hk' with ⟨b, rfl⟩ | ⟨hk'g, hk'P⟩
        · have : ∃ y, Term.upd (Term.idS : Nat → Tm) a (.var b) x = .var y := by
            by_cases hxa : x = a <;> simp [Term.upd, hxa, Term.idS]
          obtain ⟨y, hy⟩ := this
          exact Or.inl (r3_var hσ hvt _ (by by_cases hb : b = a <;> simp [Term.upd, hb, Term.idS])
            hx hy)
        · by_cases hxa : x = a
          · subst hxa
            have : σ x = k' := by
              rw [Term.subst_var] at ekk; rw [ekk, Term.subst_ground hk'g]
            rw [this]; exact Or.inr ⟨hk'g, hk'P.mono hPQ⟩
          · exact Or.inl (r3_var hσ hvt (Term.upd Term.idS a k')
              (by simp [Term.upd, Term.subst_ground hk'g]) hx
              (show Term.upd Term.idS a k' x = .var x by simp [Term.upd, hxa, Term.idS]))
        · by_cases hxb : x = b
          · subst hxb
            have : σ x = k := by
              rw [Term.subst_var] at ekk; rw [← ekk, Term.subst_ground hkg]
            rw [this]; exact Or.inr ⟨hkg, hkP.mono hPQ⟩
          · exact Or.inl (r3_var hσ hvt (Term.upd Term.idS b k)
              (by simp [Term.upd, Term.subst_ground hkg]) hx
              (show Term.upd Term.idS b k x = .var x by simp [Term.upd, hxb, Term.idS]))
        · refine Or.inl (r3_var hσ hvt Term.idS ?_ hx (show Term.idS x = .var x from rfl))
          rw [Term.subst_ground hkg, Term.subst_ground hk'g]
          rw [Term.subst_ground hkg, Term.subst_ground hk'g] at ekk
          exact ekk
      exact ⟨hc₁.subst hPQ fun y hy => hkeys y (occ2_1 (occ2_1 hy)), hkeys⟩
  · -- R5 at `dec(pair(c₁, c₂), k)`
    obtain ⟨e1, e2⟩ := e
    obtain ⟨c₁, c₂, rfl⟩ := app2_of_subst hc.ctxt.not_var e1.symm
    have hK := fix (fun z => if z = 0 then c₁ else if z = 1 then c₂ else if z = 2 then k
      else .var z) (by simp) fun x hx => by
        have h := hd x hx
        simp [Term.vars, Term.occ_app] at h
        obtain ⟨⟨h0, h1⟩, h2⟩ := h
        simp [h0, h1, h2]
    simp at e1
    obtain ⟨h1, h2⟩ := hargs c₁ c₂ hc fun x hx => hK x (occ2_1 hx)
    refine ⟨?_, hK⟩
    simp only [Term.subst_app, List.map_cons, List.map_nil, Term.subst_var]
    rw [e1.1, e1.2, e2]
    exact .pair (KeyQ.app2 (Or.inr rfl) h1 (hkσ hK)) (KeyQ.app2 (Or.inr rfl) h2 (hkσ hK))

/-- Narrowing at the root of a decomposed term. -/
theorem CB.root {P Q : Tm → Prop} (hPQ : ∀ u, P u → Q u)
    (hnf : ∀ u, P u → NormalForm Rhom u)
    (hpair : ∀ a b, P (pairT a b) → Q a ∧ Q b)
    (henc : ∀ a b, P (.app .enc [a, b]) → (Q b ∨ CB P b) → Q a)
    {t : Tm} (ht : CB P t) {l r : Tm} (hlr : (l, r) ∈ Rhom.rules) {σ : Nat → Tm}
    (hσ : IsMGU σ l t) (hd : ∀ x, t.vars x → ¬ l.vars x)
    (hvar : ∀ x a, t.vars x → P (.app .enc [a, σ x]) → Q (σ x)) :
    CB Q (r.subst σ) ∧ ∀ x, t.vars x → KeyQ Q (σ x) := by
  cases ht with
  | leaf hg hp =>
    exfalso
    have := Step.mk (R := Rhom) .hole l r σ hlr
    simp only [Ctx.fill] at this
    rw [hσ.1, Term.subst_ground hg] at this
    exact hnf _ hp _ this
  | pair =>
    have e := hσ.1
    simp only [Rhom, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlr
    rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at e
  | kvar x hg hc => exact root_key hPQ hpair henc hg hc (Or.inl ⟨x, rfl⟩) hlr hσ hd hvar
  | kgr hg hc hk hkg => exact root_key hPQ hpair henc hg hc (Or.inr ⟨hkg, hk⟩) hlr hσ hd hvar

/-- A redex in a decomposed term is a decomposed subterm, or lies in a leaf. -/
theorem CB.sub_redex {P : Tm → Prop} {C : Ctx Hom} {t : Tm} (h : CB P (C.fill t))
    (htv : ∀ x, t ≠ .var x) : CB P t ∨ ∃ D : Ctx Hom, (D.fill t).Ground ∧ P (D.fill t) := by
  induction C with
  | hole => exact Or.inl h
  | app g pre C post ih =>
    generalize hu : (Ctx.app g pre C post).fill t = u at h
    cases h with
    | leaf hg hp => subst hu; exact Or.inr ⟨_, hg, hp⟩
    | kvar x hg hc =>
      simp only [Ctx.fill, Term.app.injEq] at hu
      obtain ⟨rfl, hu⟩ := hu
      rcases pre with _ | ⟨p, _ | ⟨q, pre⟩⟩ <;> simp at hu
      · obtain ⟨rfl, rfl⟩ := hu; exact ih hc
      · obtain ⟨rfl, hx, rfl⟩ := hu
        cases C with
        | hole => exact absurd hx (htv x)
        | app => simp [Ctx.fill] at hx
    | kgr hg hc hk hkg =>
      simp only [Ctx.fill, Term.app.injEq] at hu
      obtain ⟨rfl, hu⟩ := hu
      rcases pre with _ | ⟨p, _ | ⟨q, pre⟩⟩ <;> simp at hu
      · obtain ⟨rfl, rfl⟩ := hu; exact ih hc
      · obtain ⟨rfl, rfl, rfl⟩ := hu; exact ih hk
    | pair ha hb =>
      simp only [pairT, Ctx.fill, Term.app.injEq] at hu
      obtain ⟨rfl, hu⟩ := hu
      rcases pre with _ | ⟨p, _ | ⟨q, pre⟩⟩ <;> simp at hu
      · obtain ⟨rfl, rfl⟩ := hu; exact ih ha
      · obtain ⟨rfl, rfl, rfl⟩ := hu; exact ih hb

/-- **Narrowing a decomposed term** (leaves in normal form): the result is decomposed over the
leaves `Q`, provided `Q` contains the leaves, the arguments of pair leaves, the plaintexts of
encryption leaves whose key is in `Q` or decomposed, and the keys that variables are bound to. -/
theorem CB.narrow {P Q : Tm → Prop} (hPQ : ∀ u, P u → Q u)
    (hnf : ∀ u, P u → NormalForm Rhom u)
    (hpair : ∀ a b, P (pairT a b) → Q a ∧ Q b)
    (henc : ∀ a b, P (.app .enc [a, b]) → (Q b ∨ CB P b) → Q a)
    {T : Tm} (hT : CB P T) {C : Ctx Hom} {t : Tm} (hft : T = C.fill t) (htv : ∀ x, t ≠ .var x)
    {l r : Tm} (hlr : (l, r) ∈ Rhom.rules) {σ : Nat → Tm} (hσ : IsMGU σ l t)
    (hd : ∀ x, T.vars x → ¬ l.vars x)
    (hvar : ∀ x a, T.vars x → P (.app .enc [a, σ x]) → Q (σ x)) :
    CB Q ((C.fill r).subst σ) ∧ ∀ x, T.vars x → KeyQ Q (σ x) := by
  have htT : ∀ x, t.vars x → T.vars x := fun x hx => by rw [hft]; exact Ctx.fill_occ hx
  rcases CB.sub_redex (hft ▸ hT) htv with ht | ⟨D, hg, hp⟩
  · obtain ⟨hr, hk⟩ := CB.root hPQ hnf hpair henc ht hlr hσ (fun x hx => hd x (htT x hx))
      (fun x a hx => hvar x a (htT x hx))
    have hkey : ∀ x, T.vars x → KeyQ Q (σ x) := fun x hx => by
      by_cases h : t.vars x
      · exact hk x h
      · exact Or.inl ⟨x, hσ.2.2.1 x (hd x hx) h⟩
    exact ⟨CB.fill_narrow hPQ hnf hlr hσ.1 htv (fun _ => hr) hT C hft hkey, hkey⟩
  · exfalso
    have htg : t.Ground := hg.sub ⟨D, rfl⟩
    have := Step.mk (R := Rhom) D l r σ hlr
    rw [hσ.1, Term.subst_ground htg] at this
    exact hnf _ hp _ this

theorem lhs_app {l r : Tm} (hlr : (l, r) ∈ Rhom.rules) : ∃ g ts, l = .app g ts := by
  simp only [Rhom, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlr
  rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨_, _, rfl⟩

theorem nf_atom (a : Atom) : NormalForm Rhom (.atom a : Tm) := by
  intro w hw
  generalize hu : (Term.atom a : Tm) = u at hw
  cases hw with
  | mk C l r σ hlr =>
    cases C with
    | hole =>
      obtain ⟨g, ts, rfl⟩ := lhs_app hlr
      simp [Ctx.fill] at hu
    | app => simp [Ctx.fill] at hu

theorem Ctxt.not_varhead {g : Hom} {y : Nat} {ts : List Tm} (h : Ctxt (.app g (.var y :: ts))) :
    False := by
  generalize hu : Term.app g (.var y :: ts) = u at h
  cases h with
  | leaf hg => subst hu; exact ground_var ((ground_app.1 hg) (.var y) (by simp))
  | enc hc _ | dec hc _ => simp at hu; obtain ⟨-, rfl, -⟩ := hu; exact hc.not_var y rfl
  | pair ha _ => simp at hu; obtain ⟨-, rfl, -⟩ := hu; exact ha.not_var y rfl

theorem CtxF.rename {f : DFact Hom} (h : CtxF f) (π : Nat → Nat) : CtxF (f.rename π) := by
  obtain ⟨hc, hk⟩ := h
  refine .ctx (hc.rename π) fun p hp => ?_
  simp only [DFact.rename, Side.rename, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact (hk q hq).rename π

theorem CB.gen {ϕ : Frame Hom} {kb : KB Hom} (hcov : ∀ f ∈ initFacts sigHom ϕ, Covered kb f)
    {P : Tm → Prop} {t : Tm} (h : CB P t) (hP : ∀ u, P u → Generated kb.facts u) :
    Generated kb.facts t := by
  induction h with
  | leaf _ hp => exact hP _ hp
  | kvar x hg _ ih => exact gen_app2 hcov (by rcases hg with h | h <;> simp [h]) ih ⟨_, .var x⟩
  | kgr hg _ _ _ ih1 ih2 => exact gen_app2 hcov (by rcases hg with h | h <;> simp [h]) ih1 ih2
  | pair _ _ ih1 ih2 => exact gen_app2 hcov (by simp) ih1 ih2

theorem le_sum_map {L : List Tm} {f : Tm → Nat} {u : Tm} (h : u ∈ L) : f u ≤ (L.map f).sum := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

/-! ### Leaves along a fair run -/

section Run

variable {ch : RecipeChoice Hom} (ρ : Run Rhom ch sigHom)

/-- `u` is generated at some step of the run. -/
def EG (u : Tm) : Prop := ∃ n, Generated (ρ.s n).facts u

/-- The candidate leaves: ground subterms in normal form of the terms of the initial facts. -/
def Base (u : Tm) : Prop :=
  (∃ f ∈ initFacts sigHom ρ.ϕ, Sub u f.t) ∧ NormalForm Rhom u ∧ u.Ground

/-- The side terms of `f` are eventually generated. -/
def SideEG (f : DFact Hom) : Prop := ∀ p ∈ f.side, EG ρ p.2

/-- The leaves allowed in the decomposition of the term of `f`: candidate leaves that are
eventually generated if the side terms of `f` are. -/
def Lf (f : DFact Hom) (u : Tm) : Prop := Base ρ u ∧ (SideEG ρ f → EG ρ u)

/-- The invariant of Lemma 16 for one fact: a context fact has a decomposition. -/
def JF (f : DFact Hom) : Prop := CtxF f → CB (Lf ρ f) f.t

def JInv (Fs : List (DFact Hom)) : Prop := ∀ f ∈ Fs, JF ρ f

/-- A fact that may be added: it satisfies the invariant, or is solved and generated. -/
def GoodJ (Fs : List (DFact Hom)) (f₀ : DFact Hom) : Prop :=
  JF ρ f₀ ∨ (f₀.Solved ∧ Generated Fs f₀.t)

theorem eg_var (x : Nat) : EG ρ (.var x) := ⟨0, _, .var x⟩

theorem eg_two {a b : Tm} (ha : EG ρ a) (hb : EG ρ b) :
    ∃ n, Generated (ρ.s n).facts a ∧ Generated (ρ.s n).facts b := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  exact ⟨max i j, ρ.gen_later (Nat.le_max_left _ _) hi, ρ.gen_later (Nat.le_max_right _ _) hj⟩

theorem eg_list (L : List Tm) (h : ∀ u ∈ L, EG ρ u) (i : Nat) :
    ∃ N, i ≤ N ∧ ∀ u ∈ L, Generated (ρ.s N).facts u := by
  induction L with
  | nil => exact ⟨i, Nat.le_refl _, by simp⟩
  | cons a L ih =>
    obtain ⟨n, hn⟩ := h a (by simp)
    obtain ⟨N, hiN, hN⟩ := ih fun u hu => h u (by simp [hu])
    refine ⟨max n N, Nat.le_trans hiN (Nat.le_max_right _ _), fun u hu => ?_⟩
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ρ.gen_later (Nat.le_max_left _ _) hn
    · exact ρ.gen_later (Nat.le_max_right _ _) (hN u hu)

theorem eg_app2 {g : Hom} (hg : g = .enc ∨ g = .dec ∨ g = .pair) {a b : Tm} (ha : EG ρ a)
    (hb : EG ρ b) : EG ρ (.app g [a, b]) := by
  obtain ⟨n, h1, h2⟩ := eg_two ρ ha hb
  exact ⟨n, gen_app2 (reachable_covered ρ.init (ρ.reach n)) hg h1 h2⟩

theorem CB.eg {P : Tm → Prop} {t : Tm} (h : CB P t) (hP : ∀ u, P u → EG ρ u) : EG ρ t := by
  induction h with
  | leaf _ hp => exact hP _ hp
  | kvar x hg _ ih => exact eg_app2 ρ (by rcases hg with h | h <;> simp [h]) ih (eg_var ρ x)
  | kgr hg _ _ _ ih1 ih2 => exact eg_app2 ρ (by rcases hg with h | h <;> simp [h]) ih1 ih2
  | pair _ _ ih1 ih2 => exact eg_app2 ρ (by simp) ih1 ih2

/-- The arguments of a generated pair in normal form are eventually generated (fairness of
Narrowing with R1 and R2, via `fair_prop2`). -/
theorem eg_pair (hfair : ρ.Fair) {a b : Tm} (hn : NormalForm Rhom (pairT a b))
    (h : EG ρ (pairT a b)) : EG ρ a ∧ EG ρ b := by
  obtain ⟨n, hgen⟩ := h
  have hcov := reachable_covered ρ.init (ρ.reach n)
  have one : ∀ g, g = Hom.fst ∨ g = Hom.snd → Generated (ρ.s n).facts (.app g [pairT a b]) :=
    fun g hg => gen_app hcov (by rcases hg with rfl | rfl <;> simp [sigHom])
      (by rcases hg with rfl | rfl <;> simp [sigHom]) (by simpa using hgen)
  obtain ⟨M1, h1⟩ := one .fst (Or.inl rfl)
  obtain ⟨M2, h2⟩ := one .snd (Or.inr rfl)
  obtain ⟨j1, -, t1, hp1, hg1⟩ := Run.fair_prop2 hfair nf_var (tsz (.app .fst [pairT a b])) n M1
    _ (Nat.le_refl _) h1 (fun h => h _ (step_fst a b))
  obtain ⟨j2, -, t2, hp2, hg2⟩ := Run.fair_prop2 hfair nf_var (tsz (.app .snd [pairT a b])) n M2
    _ (Nat.le_refl _) h2 (fun h => h _ (step_snd a b))
  rw [plus_det (steps_fst hn) (nf_sub hn ⟨.app .pair [] .hole [b], rfl⟩) hp1] at hg1
  rw [plus_det (steps_snd hn) (nf_sub hn ⟨.app .pair [a] .hole [], rfl⟩) hp2] at hg2
  exact ⟨⟨j1, hg1⟩, ⟨j2, hg2⟩⟩

/-- The plaintext of a generated encryption in normal form is eventually generated once its
key is (fairness of Narrowing with R3). -/
theorem eg_enc (hfair : ρ.Fair) {a b : Tm} (hn : NormalForm Rhom (.app .enc [a, b]))
    (h : EG ρ (.app .enc [a, b])) (hb : EG ρ b) : EG ρ a := by
  obtain ⟨n, h1, h2⟩ := eg_two ρ h hb
  have hcov := reachable_covered ρ.init (ρ.reach n)
  obtain ⟨M, hM⟩ := gen_app2 hcov (Or.inr (Or.inl rfl)) h1 h2
  obtain ⟨j, -, t', hp, hg⟩ := Run.fair_prop2 hfair nf_var
    (tsz (.app .dec [.app .enc [a, b], b])) n M _ (Nat.le_refl _) hM (fun h => h _ (step_dec a b))
  rw [plus_det (steps_dec hn) (nf_sub hn ⟨.app .enc [] .hole [b], rfl⟩) hp] at hg
  exact ⟨j, hg⟩

theorem Base.sub {u v : Tm} (h : Base ρ u) (hs : Sub v u) : Base ρ v :=
  ⟨let ⟨f, hf, h'⟩ := h.1; ⟨f, hf, hs.trans h'⟩, nf_sub h.2.1 hs, h.2.2.sub hs⟩

theorem solved_sideEG {f : DFact Hom} (hs : f.Solved) : SideEG ρ f := fun p hp => by
  obtain ⟨x, hx⟩ := hs p hp; rw [hx]; exact eg_var ρ x

theorem lf_mono {f f₀ : DFact Hom} (hs : f.Solved) {u : Tm} (h : Lf ρ f u) : Lf ρ f₀ u :=
  ⟨h.1, fun _ => h.2 (solved_sideEG ρ hs)⟩

theorem lf_pair (hfair : ρ.Fair) {f f₀ : DFact Hom} (hs : f.Solved) {a b : Tm}
    (h : Lf ρ f (pairT a b)) : Lf ρ f₀ a ∧ Lf ρ f₀ b := by
  obtain ⟨ha, hb⟩ := eg_pair ρ hfair h.1.2.1 (h.2 (solved_sideEG ρ hs))
  exact ⟨⟨h.1.sub ρ ⟨.app .pair [] .hole [b], rfl⟩, fun _ => ha⟩,
    ⟨h.1.sub ρ ⟨.app .pair [a] .hole [], rfl⟩, fun _ => hb⟩⟩

theorem lf_enc (hfair : ρ.Fair) {f f₀ : DFact Hom} (hs : f.Solved) {a b : Tm}
    (h : Lf ρ f (.app .enc [a, b])) (hb : SideEG ρ f₀ → EG ρ b) : Lf ρ f₀ a :=
  ⟨h.1.sub ρ ⟨.app .enc [] .hole [b], rfl⟩,
    fun hc => eg_enc ρ hfair h.1.2.1 (h.2 (solved_sideEG ρ hs)) (hb hc)⟩

theorem JF.rename {f : DFact Hom} (h : JF ρ f) {π : Nat → Nat} (hπ : Bijective π) :
    JF ρ (f.rename π) := by
  intro hc
  have hc' : CtxF f := by
    have := hc.rename hπ.inv
    rwa [DFact.rename_inv hπ f] at this
  have hk := hc'.2
  refine (h hc').subst (fun u hu => ⟨hu.1, fun hs => hu.2 fun p hp => ?_⟩)
    (fun x _ => Or.inl ⟨π x, rfl⟩)
  have : (π p.1, p.2.subst (Term.ren π)) ∈ (f.rename π).side := by
    simp only [DFact.rename, Side.rename, List.mem_map]; exact ⟨p, hp, rfl⟩
  have he := hs _ this
  rcases hk p hp with ⟨y, hy⟩ | hg
  · rw [hy]; exact eg_var ρ y
  · rwa [Term.subst_ground hg] at he

theorem JInv.memRen {Fs : List (DFact Hom)} (h : JInv ρ Fs) {f : DFact Hom} (hf : MemRen f Fs) :
    JF ρ f := by
  obtain ⟨g, hg, π, hπ, rfl⟩ := hf
  exact (h g hg).rename ρ hπ

theorem jinv_update {kb kb' : KB Hom} {f₀ : DFact Hom} (hJ : JInv ρ kb.facts)
    (hu : Update ch kb f₀ kb') (hg : GoodJ ρ kb.facts f₀) : JInv ρ kb'.facts := by
  cases hu with
  | useful hs hng f' hc =>
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · rcases hg with hg | ⟨_, hgen⟩
      · intro hctx
        have e := Star.canon_t hc.1
        have hctx0 : CtxF f₀ := .ctx (e ▸ hctx.1) fun p hp => by
          obtain ⟨x, hx⟩ := hs p hp; exact Or.inl ⟨x, hx⟩
        rw [e]
        exact (hg hctx0).mono fun u hu => lf_mono ρ hs hu
      · exact absurd hgen hng
    · exact hJ f hf
  | redundant => exact hJ
  | unsolved hs =>
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · rcases hg with hg | ⟨hs', _⟩
      · exact hg
      · exact absurd hs' hs
    · exact hJ f hf

/-- The invariant holds on `Init(ϕ)` for a frame in normal form. -/
theorem jinv_init (hnorm : ∀ w ∈ ρ.ϕ.dom, NormalForm Rhom (ρ.ϕ.sub w)) :
    JInv ρ (ρ.s 0).facts := by
  have hinit := ρ.init
  have hc : ∀ f ∈ initFacts sigHom ρ.ϕ, ∀ g, ¬ CanonStep f g := by
    intro f hf
    simp only [initFacts, List.mem_append, List.mem_map] at hf
    rcases hf with (⟨w, _, rfl⟩ | ⟨n, _, rfl⟩) | ⟨g, _, rfl⟩
    · exact no_canon_nil
    · exact no_canon_nil
    · exact symFact_canon g _
  have hcov := reachable_covered (R := Rhom) hinit (.refl _)
  intro f hf hctx
  have hfi := (updateAll_facts hinit hc f hf).resolve_left (by simp)
  have heg : EG ρ f.t := by obtain ⟨W, hW, _⟩ := hcov f hfi; exact ⟨0, W, hW⟩
  have hsub : ∃ g ∈ initFacts sigHom ρ.ϕ, Sub f.t g.t := ⟨f, hfi, Sub.refl _⟩
  simp only [initFacts, List.mem_append, List.mem_map] at hfi
  rcases hfi with (⟨w, hw, rfl⟩ | ⟨n, _, rfl⟩) | ⟨g, _, rfl⟩
  · exact .leaf (ρ.ϕ.ground w) ⟨⟨hsub, hnorm w hw, ρ.ϕ.ground w⟩, fun _ => heg⟩
  · have hg : (Term.name n : Tm).Ground := fun a ha => ⟨n, Term.occ_atom.1 ha⟩
    exact .leaf hg ⟨⟨hsub, nf_atom _, hg⟩, fun _ => heg⟩
  · exfalso
    have : ∃ y ts, (symFact g (sigHom.ar g)).t = .app g (.var y :: ts) := by
      cases g <;> exact ⟨_, _, rfl⟩
    obtain ⟨y, ts, e⟩ := this
    have := hctx.1
    rw [e] at this
    exact this.not_varhead

/-- An instance of the term of a solved fact is eventually generated once the instances of its
side terms are. -/
theorem eg_inst {i : Nat} {f : DFact Hom} (hf : MemRen f (ρ.s i).facts) (hs : f.Solved)
    {σ : Nat → Tm} (h : ∀ p ∈ f.side, EG ρ (p.2.subst σ)) : EG ρ (f.t.subst σ) := by
  obtain ⟨g, hg, π, hπ, rfl⟩ := hf
  obtain ⟨N, hiN, hN⟩ := eg_list ρ ((g.rename π).side.map fun p => p.2.subst σ) (fun u hu => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hu; exact h p hp) i
  have hgN : g ∈ (ρ.s N).facts := ρ.facts_mono hiN hg
  have hgs : g.Solved := fun p hp => by
    have : (π p.1, p.2.subst (Term.ren π)) ∈ (g.rename π).side := List.mem_map.2 ⟨p, hp, rfl⟩
    obtain ⟨x, hx⟩ := hs _ this
    exact var_of_subst_var hx
  have hgt : Generated (ρ.s N).facts g.t :=
    gen_of_proj hgN hgs ((ρ.wf N).distinct g hgN) (Proj.Equiv.refl _)
  refine ⟨N, ?_⟩
  show Generated _ ((g.t.subst (Term.ren π)).subst σ)
  rw [Term.subst_subst]
  refine gen_solved_inst hgs (ρ.varsOK N g hgN) hgt fun p hp => ?_
  rw [← Term.subst_subst]
  exact hN _ (List.mem_map.2 ⟨(π p.1, p.2.subst (Term.ren π)), List.mem_map.2 ⟨p, hp, rfl⟩, rfl⟩)

theorem fs_pair_args (hfair : ρ.Fair) {f₂ f₀ : DFact Hom} (hs₂ : f₂.Solved) {c₁ c₂ : Tm}
    (hcb : CB (Lf ρ f₂) (pairT c₁ c₂)) {σ : Nat → Tm}
    (hkey : ∀ x, (pairT c₁ c₂).vars x → ∃ z, σ x = .var z) :
    CB (Lf ρ f₀) (c₁.subst σ) ∧ CB (Lf ρ f₀) (c₂.subst σ) := by
  rcases hcb.inv2 with ⟨hgr, hp⟩ | ⟨_, h1, h2⟩ | ⟨hg', _⟩
  · have := ground_app.1 hgr
    rw [Term.subst_ground (this c₁ (by simp)), Term.subst_ground (this c₂ (by simp))]
    obtain ⟨l1, l2⟩ := lf_pair ρ hfair (f₀ := f₀) hs₂ hp
    exact ⟨.leaf (this c₁ (by simp)) l1, .leaf (this c₂ (by simp)) l2⟩
  · exact ⟨h1.subst (fun v hv => lf_mono ρ hs₂ hv) fun x hx => Or.inl (hkey x (occ2_1 hx)),
      h2.subst (fun v hv => lf_mono ρ hs₂ hv) fun x hx => Or.inl (hkey x (occ2_2 hx))⟩
  · rcases hg' with h | h <;> cases h

/-- Narrowing a symbol fact makes its first side term a non-variable term with a variable. -/
theorem sym2_nkey {σ : Nat → Tm} {g h : Hom} {l₂ : Tm} {y₁ y₂ : Nat} (h12 : y₁ ≠ y₂)
    (hσ : IsMGU σ (.app g [.app h [.var 0, .var 1], l₂]) (.app g [.var y₁, .var y₂]))
    (hy : ∀ y, y = y₁ ∨ y = y₂ → ¬ (Term.app g [.app h [.var 0, .var 1], l₂] : Tm).vars y) :
    ¬ Key (σ y₁) := by
  let θ : Nat → Tm := fun z => if z = y₁ then .app h [.var 0, .var 1]
    else if z = y₂ then l₂ else .var z
  have hfix : ∀ z, (Term.app g [.app h [.var 0, .var 1], l₂] : Tm).vars z → θ z = .var z :=
    fun z hz => by
      have h1 : z ≠ y₁ := fun e => hy y₁ (Or.inl rfl) (e ▸ hz)
      have h2 : z ≠ y₂ := fun e => hy y₂ (Or.inr rfl) (e ▸ hz)
      simp [θ, h1, h2]
  have hθ : (Term.app g [.app h [.var 0, .var 1], l₂] : Tm).subst θ =
      (Term.app g [.var y₁, .var y₂] : Tm).subst θ := by
    rw [subst_fix hfix]; simp [θ, Ne.symm h12]
  obtain ⟨z, hz⟩ := mgu_var hσ hθ (hfix 0 (occ2_1 (occ2_1 .here)))
  have e := hσ.1
  simp at e
  intro hk
  rw [← e.1, hz] at hk
  rcases hk with ⟨w, hw⟩ | hg
  · simp at hw
  · exact ground_var ((ground_app.1 hg) (.var z) (by simp))

theorem sym1_nkey {σ : Nat → Tm} {g h : Hom} {y₁ : Nat}
    (hσ : IsMGU σ (.app g [.app h [.var 0, .var 1]]) (.app g [.var y₁]))
    (hy : ¬ (Term.app g [.app h [.var 0, .var 1]] : Tm).vars y₁) : ¬ Key (σ y₁) := by
  let θ : Nat → Tm := fun z => if z = y₁ then .app h [.var 0, .var 1] else .var z
  have hfix : ∀ z, (Term.app g [.app h [.var 0, .var 1]] : Tm).vars z → θ z = .var z :=
    fun z hz => by
      have h1 : z ≠ y₁ := fun e => hy (e ▸ hz)
      simp [θ, h1]
  have hθ : (Term.app g [.app h [.var 0, .var 1]] : Tm).subst θ =
      (Term.app g [.var y₁] : Tm).subst θ := by
    rw [subst_fix hfix]; simp [θ]
  obtain ⟨z, hz⟩ := mgu_var hσ hθ (hfix 0 (Term.occ_app.2 ⟨.app h [.var 0, .var 1], by simp, occ2_1 .here⟩))
  have e := hσ.1
  simp at e
  intro hk
  rw [← e, hz] at hk
  rcases hk with ⟨w, hw⟩ | hg
  · simp at hw
  · exact ground_var ((ground_app.1 hg) (.var z) (by simp))

theorem goodJ_narrowing (hfair : ρ.Fair) {i : Nat} (hJ : JInv ρ (ρ.s i).facts) {f : DFact Hom}
    (hf : MemRen f (ρ.s i).facts) (hs : f.Solved) {C : Ctx Hom} {t : Tm}
    (hft : f.t = C.fill t) (htv : ∀ x, t ≠ .var x) {l r : Tm}
    (hlr : (l, r) ∈ Rhom.rules) {σ : Nat → Tm} (hσ : IsMGU σ l t)
    (hdisj : ∀ x, f.Vars x → ¬ l.vars x)
    (f₀ : DFact Hom) (hf₀ : f₀ = ⟨f.R, (C.fill r).subst σ, f.side.subst σ⟩) :
    GoodJ ρ (ρ.s i).facts f₀ := by
  left
  intro hctx
  have ht0 : f₀.t = (C.fill r).subst σ := by rw [hf₀]
  have hside0 : f₀.side = f.side.subst σ := by rw [hf₀]
  have hfv : ∀ x, f.t.vars x → f.Vars x := fun x h => Or.inr (Or.inl h)
  rcases ((Run.hinv ρ i).memRen hf).solved hs with ⟨hct, hk⟩ | ⟨g, ys, hnd, hl, h3, h4⟩
  · have hcb := hJ.memRen ρ hf (.ctx hct hk)
    have hvok := MemRen.varsOK (ρ.varsOK i) hf
    rw [ht0]
    refine (CB.narrow (Q := Lf ρ f₀) (fun u hu => lf_mono ρ hs hu) (fun u hu => hu.1.2.1)
      (fun a b h => lf_pair ρ hfair hs h)
      (fun a b h hb => lf_enc ρ hfair hs h (by
        rcases hb with hb | hb
        · exact hb.2
        · exact fun _ => hb.eg ρ fun u hu => hu.2 (solved_sideEG ρ hs)))
      hcb hft htv hlr hσ (fun x hx => hdisj x (hfv x hx)) fun x a hx h => ?_).1
    refine ⟨h.1.sub ρ ⟨.app .enc [a] .hole [], rfl⟩, fun hc => ?_⟩
    obtain ⟨p, hp, hpx⟩ := hvok x hx
    obtain ⟨y, hy⟩ := hs p hp
    rw [hy] at hpx
    have e := var_eq hpx
    subst e
    have := hc (p.1, p.2.subst σ) (by rw [hside0]; exact List.mem_map.2 ⟨p, hp, rfl⟩)
    simpa [hy] using this
  · exfalso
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
    simp only [Ctx.fill] at hft
    have hσ' : IsMGU σ l (.app g (ys.map Term.var)) := by rw [← h3, hft]; exact hσ
    have hyl : ∀ y ∈ ys, ¬ l.vars y := fun y hy hl' => hdisj y
      (Or.inr (Or.inl (by rw [h3]; exact Term.occ_app.2 ⟨_, List.mem_map_of_mem hy, .here⟩))) hl'
    suffices hex : ∃ y ∈ ys, ¬ Key (σ y) by
      obtain ⟨y, hy, hnk⟩ := hex
      have : (Term.var y : Tm) ∈ f.side.map Prod.snd := by rw [h4]; exact List.mem_map_of_mem hy
      obtain ⟨p, hp, hpy⟩ := List.mem_map.1 this
      have := hctx.2 (p.1, p.2.subst σ) (by rw [hside0]; exact List.mem_map.2 ⟨p, hp, rfl⟩)
      simp only [hpy, Term.subst_var] at this
      exact hnk this
    have e := hσ'.1
    simp only [Rhom, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlr
    rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rw [Term.subst_app, Term.subst_app] at e <;> obtain ⟨rfl, -⟩ := Term.app.inj e
    · obtain ⟨y₁, rfl⟩ : ∃ y₁, ys = [y₁] := by
        rcases ys with _ | ⟨y₁, _ | _⟩ <;> simp [sigHom] at hl ⊢
      exact ⟨y₁, by simp, sym1_nkey hσ' (hyl y₁ (by simp))⟩
    · obtain ⟨y₁, rfl⟩ : ∃ y₁, ys = [y₁] := by
        rcases ys with _ | ⟨y₁, _ | _⟩ <;> simp [sigHom] at hl ⊢
      exact ⟨y₁, by simp, sym1_nkey hσ' (hyl y₁ (by simp))⟩
    all_goals
      obtain ⟨y₁, y₂, rfl⟩ : ∃ y₁ y₂, ys = [y₁, y₂] := by
        rcases ys with _ | ⟨y₁, _ | ⟨y₂, _ | _⟩⟩ <;> simp [sigHom] at hl ⊢
      have h12 : y₁ ≠ y₂ := by simpa using hnd
      exact ⟨y₁, by simp, sym2_nkey h12 hσ' fun y hy => by
        rcases hy with rfl | rfl
        · exact hyl _ (by simp)
        · exact hyl _ (by simp)⟩


theorem goodJ_fSolving (hfair : ρ.Fair) {i : Nat} (hJ : JInv ρ (ρ.s i).facts)
    {f₁ f₂ : DFact Hom} (h₁ : MemRen f₁ (ρ.s i).facts) (h₂ : MemRen f₂ (ρ.s i).facts)
    (hs₂ : f₂.Solved) {pre post : Side Hom} {X : Nat} {u : Tm}
    (hside : f₁.side = pre ++ (X, u) :: post) (huv : ∀ x, u ≠ .var x)
    {σ : Nat → Tm} (hσ : IsMGU σ f₂.t u) (hdisj : ∀ x, f₁.Vars x → ¬ f₂.Vars x)
    (f₀ : DFact Hom) (hf₀ : f₀ = ⟨f₁.R.subst (Term.upd Term.idS X f₂.R), f₁.t.subst σ,
      Side.subst σ (pre ++ post) ++ f₂.side.subst σ⟩) :
    GoodJ ρ (ρ.s i).facts f₀ := by
  have hinv := Run.hinv ρ i
  have hcov := reachable_covered ρ.init (ρ.reach i)
  have ht0 : f₀.t = f₁.t.subst σ := by rw [hf₀]
  have hside0 : f₀.side = Side.subst σ (pre ++ post) ++ f₂.side.subst σ := by rw [hf₀]
  have hu1 : ∀ x, u.vars x → f₁.Vars x := fun x hx =>
    Or.inr (Or.inr ⟨(X, u), by rw [hside]; simp, Or.inr hx⟩)
  have hside1 : ∀ x, ∀ q ∈ f₁.side, q.2.vars x → f₁.Vars x := fun x q hq hx =>
    Or.inr (Or.inr ⟨q, hq, Or.inr hx⟩)
  have h2t : ∀ x, f₂.t.vars x → f₂.Vars x := fun x hx => Or.inr (Or.inl hx)
  -- the side conditions of `f₂` are variables of `f₂`
  have hs2v : ∀ q ∈ f₂.side, ∃ y, q.2 = .var y ∧ f₂.Vars y := fun q hq => by
    obtain ⟨y, hy⟩ := hs₂ q hq
    exact ⟨y, hy, Or.inr (Or.inr ⟨q, hq, Or.inr (by rw [hy]; exact .here)⟩)⟩
  have hsh2 := (hinv.memRen h₂).solved hs₂
  cases hinv.memRen h₁ with
  | ctx hct hk =>
    left
    intro _
    have hcb := hJ.memRen ρ h₁ (.ctx hct hk)
    have hug : u.Ground := by
      rcases hk (X, u) (by rw [hside]; simp) with ⟨x, hx⟩ | hg
      · exact absurd hx (huv x)
      · exact hg
    have hfix : ∀ x, f₁.Vars x → σ x = .var x := fun x hx =>
      hσ.2.2.1 x (fun h => hdisj x hx (h2t x h)) (Term.ground_noVars hug x)
    have hEu : SideEG ρ f₀ → EG ρ u := by
      intro hc
      have := eg_inst ρ h₂ hs₂ (σ := σ) fun p hp => hc _ (by
        rw [hside0]; exact List.mem_append.2 (Or.inr (List.mem_map.2 ⟨p, hp, rfl⟩)))
      rwa [hσ.1, Term.subst_ground hug] at this
    have hside₁ : SideEG ρ f₀ → SideEG ρ f₁ := by
      intro hc p hp
      have hp' := hp
      rw [hside] at hp'
      simp only [List.mem_append, List.mem_cons] at hp'
      have other : p ∈ pre ++ post → EG ρ p.2 := fun hpp => by
        have := hc (p.1, p.2.subst σ) (by
          rw [hside0]; exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨p, hpp, rfl⟩)))
        rwa [subst_fix fun x hx => hfix x (hside1 x p hp hx)] at this
      rcases hp' with hp' | rfl | hp'
      · exact other (List.mem_append.2 (Or.inl hp'))
      · exact hEu hc
      · exact other (List.mem_append.2 (Or.inr hp'))
    rw [ht0]
    exact hcb.subst (fun v hv => ⟨hv.1, fun hc => hv.2 (hside₁ hc)⟩)
      fun x hx => Or.inl ⟨x, hfix x (Or.inr (Or.inl hx))⟩
  | sym g ys _ _ _ hsd =>
    exact absurd (by rw [← hsd]; exact List.mem_map.2 ⟨(X, u), by rw [hside]; simp, rfl⟩ :
      u ∈ ys.map Term.var) (fun h => by obtain ⟨y, _, hy⟩ := List.mem_map.1 h; exact huv y hy.symm)
  | tpair a b hab ht hsd =>
    obtain ⟨rfl, rfl, rfl⟩ := side_one hsd hside
    have ha2 : ¬ f₂.Vars a := hdisj a (hu1 a (Term.occ_app.2 ⟨_, by simp, .here⟩))
    have hb2 : ¬ f₂.Vars b := hdisj b (hu1 b (Term.occ_app.2 ⟨_, by simp, .here⟩))
    have hres : f₁.t.subst σ = σ a ∨ f₁.t.subst σ = σ b := by
      rcases ht with h | h <;> rw [h, Term.subst_var] <;> simp
    rcases hsh2 with ⟨hc2, hk2⟩ | ⟨g, ys, hnd, hl, h3, h4⟩
    · have hcb2 := hJ.memRen ρ h₂ (.ctx hc2 hk2)
      have e := hσ.1
      simp only [pairT, Term.subst_app, List.map_cons, List.map_nil, Term.subst_var] at e
      obtain ⟨c₁, c₂, hc⟩ := app2_of_subst hc2.not_var e
      obtain ⟨hv, hσa, hσb⟩ := solve2 hab hσ hc (fun h => ha2 (h2t a h)) (fun h => hb2 (h2t b h))
      have hK : ∀ x, f₂.Vars x → Key (σ x) := fun x hx => by
        obtain ⟨z, hz⟩ := hv x (fun e => ha2 (e ▸ hx)) (fun e => hb2 (e ▸ hx))
        exact Or.inl ⟨z, hz⟩
      have hcb : CB (Lf ρ f₂) (pairT c₁ c₂) := by unfold pairT; rw [← hc]; exact hcb2
      obtain ⟨l1, l2⟩ := fs_pair_args ρ hfair (f₀ := f₀) hs₂ hcb (σ := σ) fun x hx =>
        hv x (fun e => ha2 (e ▸ h2t x (by rw [hc]; exact hx)))
          (fun e => hb2 (e ▸ h2t x (by rw [hc]; exact hx)))
      left
      intro _
      rw [ht0]
      rcases hres with h | h <;> rw [h]
      · rw [hσa]; exact l1
      · rw [hσb]; exact l2
    · -- a symbol fact `pair(y₁, y₂)`: the result is solved and its term is a variable
      have e := hσ.1
      rw [h3] at e
      simp only [pairT, Term.subst_app, Term.app.injEq] at e
      obtain ⟨rfl, -⟩ := e
      obtain ⟨y₁, y₂, rfl⟩ : ∃ y₁ y₂, ys = [y₁, y₂] := by
        rcases ys with _ | ⟨y₁, _ | ⟨y₂, _ | _⟩⟩ <;> simp [sigHom] at hl ⊢
      have hy : ∀ y ∈ [y₁, y₂], f₂.Vars y := fun y hy => h2t y (by
        rw [h3]; exact Term.occ_app.2 ⟨_, List.mem_map_of_mem hy, .here⟩)
      obtain ⟨hv, hσa, hσb⟩ := solve2 (s₁ := .var y₁) (s₂ := .var y₂) hab hσ (by rw [h3]; rfl)
        (fun h => ha2 (h2t a h)) (fun h => hb2 (h2t b h))
      have hz : ∀ y ∈ [y₁, y₂], ∃ z, σ y = .var z := fun y h =>
        hv y (fun e => ha2 (e ▸ hy y h)) (fun e => hb2 (e ▸ hy y h))
      subst hf₀
      right
      refine ⟨solved_res (by simp) fun q hq => ?_, ?_⟩
      · have : q.2 ∈ [y₁, y₂].map Term.var := by rw [← h4]; exact List.mem_map_of_mem hq
        obtain ⟨y, hy', e⟩ := List.mem_map.1 this
        rw [← e, Term.subst_var]; exact hz y hy'
      · show Generated (ρ.s i).facts (f₁.t.subst σ)
        rcases hres with h | h <;> rw [h]
        · rw [hσa, Term.subst_var]
          obtain ⟨z, hz⟩ := hz y₁ (by simp); rw [hz]; exact ⟨_, .var _⟩
        · rw [hσb, Term.subst_var]
          obtain ⟨z, hz⟩ := hz y₂ (by simp); rw [hz]; exact ⟨_, .var _⟩
  | tenc a b hab ht hsd =>
    obtain ⟨rfl, rfl, hpost⟩ := side_two hsd hside huv
    have ha2 : ¬ f₂.Vars a := hdisj a (hu1 a (Term.occ_app.2 ⟨_, by simp, .here⟩))
    have hb2 : ¬ f₂.Vars b := hdisj b (hu1 b (Term.occ_app.2 ⟨_, by simp, .here⟩))
    have hres : f₁.t.subst σ = σ a := by rw [ht, Term.subst_var]
    have hpq : ∀ q ∈ Side.subst σ ([] ++ post), q.2 = σ b := by
      intro q hq
      simp only [Side.subst, List.nil_append, List.mem_map] at hq
      obtain ⟨q', hq', rfl⟩ := hq
      simp [mem_post hpost hq']
    rcases hsh2 with ⟨hc2, hk2⟩ | ⟨g, ys, hnd, hl, h3, h4⟩
    · have hcb2 := hJ.memRen ρ h₂ (.ctx hc2 hk2)
      have e := hσ.1
      simp only [Term.subst_app, List.map_cons, List.map_nil, Term.subst_var] at e
      obtain ⟨c₁, k, hc⟩ := app2_of_subst hc2.not_var e
      obtain ⟨hv, hσa, hσb⟩ := solve2 hab hσ hc (fun h => ha2 (h2t a h)) (fun h => hb2 (h2t b h))
      have hK : ∀ x, f₂.Vars x → Key (σ x) := fun x hx => by
        obtain ⟨z, hz⟩ := hv x (fun e => ha2 (e ▸ hx)) (fun e => hb2 (e ▸ hx))
        exact Or.inl ⟨z, hz⟩
      have hcb : CB (Lf ρ f₂) (.app .enc [c₁, k]) := by rw [← hc]; exact hcb2
      left
      intro _
      rw [ht0, hres, hσa]
      rcases hcb.inv2 with ⟨hgr, hp⟩ | ⟨hpe, _⟩ | ⟨_, h1, _⟩
      · have g1 := (ground_app.1 hgr) c₁ (by simp)
        have g2 := (ground_app.1 hgr) k (by simp)
        rw [Term.subst_ground g1]
        refine .leaf g1 (lf_enc ρ hfair hs₂ hp fun hc' => ?_)
        obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil post (by intro h; simp [h] at hpost)
        have := hc' (q.1, q.2.subst σ) (by
          rw [hside0]; exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨q, by simpa using hq, rfl⟩)))
        simp only at this
        rwa [mem_post hpost hq, Term.subst_var, hσb, Term.subst_ground g2] at this
      · cases hpe
      · exact h1.subst (fun v hv => lf_mono ρ hs₂ hv) fun x hx => Or.inl
          (hv x (fun e => ha2 (e ▸ h2t x (by rw [hc]; exact occ2_1 hx)))
            (fun e => hb2 (e ▸ h2t x (by rw [hc]; exact occ2_1 hx))))
    · -- a symbol fact `enc(y₁, y₂)`
      have e := hσ.1
      rw [h3] at e
      simp only [Term.subst_app, Term.app.injEq] at e
      obtain ⟨rfl, -⟩ := e
      obtain ⟨y₁, y₂, rfl⟩ : ∃ y₁ y₂, ys = [y₁, y₂] := by
        rcases ys with _ | ⟨y₁, _ | ⟨y₂, _ | _⟩⟩ <;> simp [sigHom] at hl ⊢
      have hy : ∀ y ∈ [y₁, y₂], f₂.Vars y := fun y hy => h2t y (by
        rw [h3]; exact Term.occ_app.2 ⟨_, List.mem_map_of_mem hy, .here⟩)
      obtain ⟨hv, hσa, hσb⟩ := solve2 (s₁ := .var y₁) (s₂ := .var y₂) hab hσ (by rw [h3]; rfl)
        (fun h => ha2 (h2t a h)) (fun h => hb2 (h2t b h))
      have hz : ∀ y ∈ [y₁, y₂], ∃ z, σ y = .var z := fun y h =>
        hv y (fun e => ha2 (e ▸ hy y h)) (fun e => hb2 (e ▸ hy y h))
      subst hf₀
      right
      refine ⟨solved_res (fun q hq => ?_) fun q hq => ?_, ?_⟩
      · have hq' : q ∈ post := by simpa using hq
        rw [mem_post hpost hq', Term.subst_var, hσb, Term.subst_var]; exact hz y₂ (by simp)
      · have : q.2 ∈ [y₁, y₂].map Term.var := by rw [← h4]; exact List.mem_map_of_mem hq
        obtain ⟨y, hy', e⟩ := List.mem_map.1 this
        rw [← e, Term.subst_var]; exact hz y hy'
      · show Generated (ρ.s i).facts (f₁.t.subst σ)
        rw [hres, hσa, Term.subst_var]
        obtain ⟨z, hz⟩ := hz y₁ (by simp); rw [hz]; exact ⟨_, .var _⟩
  | tk g a b c hg hab hac hbc ht hsd =>
    obtain ⟨rfl, rfl, hpost⟩ := side_two hsd hside huv
    have ha2 : ¬ f₂.Vars a := hdisj a (hu1 a (Term.occ_app.2 ⟨_, by simp, .here⟩))
    have hb2 : ¬ f₂.Vars b := hdisj b (hu1 b (Term.occ_app.2 ⟨_, by simp, .here⟩))
    have hc2' : ¬ f₂.Vars c := hdisj c (Or.inr (Or.inl (by
      rw [ht]; simp [Term.vars, Term.occ_app])))
    have hσc : σ c = .var c := hσ.2.2.1 c (fun h => hc2' (h2t c h)) (by
      intro h; simp [Term.vars, Term.occ_app] at h; omega)
    have hres : f₁.t.subst σ =
        pairT (.app g [σ a, .var c]) (.app g [σ b, .var c]) := by rw [ht]; simp [hσc]
    rcases hsh2 with ⟨hc2, hk2⟩ | ⟨g', ys, hnd, hl, h3, h4⟩
    · have hcb2 := hJ.memRen ρ h₂ (.ctx hc2 hk2)
      have e := hσ.1
      simp only [pairT, Term.subst_app, List.map_cons, List.map_nil, Term.subst_var] at e
      obtain ⟨c₁, c₂, hc⟩ := app2_of_subst hc2.not_var e
      obtain ⟨hv, hσa, hσb⟩ := solve2 hab hσ hc (fun h => ha2 (h2t a h)) (fun h => hb2 (h2t b h))
      have hK : ∀ x, f₂.Vars x → Key (σ x) := fun x hx => by
        obtain ⟨z, hz⟩ := hv x (fun e => ha2 (e ▸ hx)) (fun e => hb2 (e ▸ hx))
        exact Or.inl ⟨z, hz⟩
      have hcb : CB (Lf ρ f₂) (pairT c₁ c₂) := by unfold pairT; rw [← hc]; exact hcb2
      obtain ⟨l1, l2⟩ := fs_pair_args ρ hfair (f₀ := f₀) hs₂ hcb (σ := σ) fun x hx =>
        hv x (fun e => ha2 (e ▸ h2t x (by rw [hc]; exact hx)))
          (fun e => hb2 (e ▸ h2t x (by rw [hc]; exact hx)))
      left
      intro _
      rw [ht0, hres, hσa, hσb]
      exact .pair (.kvar c hg l1) (.kvar c hg l2)
    · -- a symbol fact `pair(y₁, y₂)`: the result is solved and generated
      have e := hσ.1
      rw [h3] at e
      simp only [pairT, Term.subst_app, Term.app.injEq] at e
      obtain ⟨rfl, -⟩ := e
      obtain ⟨y₁, y₂, rfl⟩ : ∃ y₁ y₂, ys = [y₁, y₂] := by
        rcases ys with _ | ⟨y₁, _ | ⟨y₂, _ | _⟩⟩ <;> simp [sigHom] at hl ⊢
      have hy : ∀ y ∈ [y₁, y₂], f₂.Vars y := fun y hy => h2t y (by
        rw [h3]; exact Term.occ_app.2 ⟨_, List.mem_map_of_mem hy, .here⟩)
      obtain ⟨hv, hσa, hσb⟩ := solve2 (s₁ := .var y₁) (s₂ := .var y₂) hab hσ (by rw [h3]; rfl)
        (fun h => ha2 (h2t a h)) (fun h => hb2 (h2t b h))
      have hz : ∀ y ∈ [y₁, y₂], ∃ z, σ y = .var z := fun y h =>
        hv y (fun e => ha2 (e ▸ hy y h)) (fun e => hb2 (e ▸ hy y h))
      subst hf₀
      right
      refine ⟨solved_res (fun q hq => ?_) fun q hq => ?_, ?_⟩
      · have hq' : q ∈ post := by simpa using hq
        rw [mem_post hpost hq', Term.subst_var, hσc]; exact ⟨c, rfl⟩
      · have : q.2 ∈ [y₁, y₂].map Term.var := by rw [← h4]; exact List.mem_map_of_mem hq
        obtain ⟨y, hy', e⟩ := List.mem_map.1 this
        rw [← e, Term.subst_var]; exact hz y hy'
      · show Generated (ρ.s i).facts (f₁.t.subst σ)
        obtain ⟨z₁, hz₁⟩ := hz y₁ (by simp)
        obtain ⟨z₂, hz₂⟩ := hz y₂ (by simp)
        rw [hres, hσa, hσb, Term.subst_var, Term.subst_var, hz₁, hz₂]
        have hg' : g = .enc ∨ g = .dec ∨ g = .pair := by rcases hg with h | h <;> simp [h]
        exact gen_app2 hcov (Or.inr (Or.inr rfl))
          (gen_app2 hcov hg' ⟨_, .var _⟩ ⟨_, .var _⟩) (gen_app2 hcov hg' ⟨_, .var _⟩ ⟨_, .var _⟩)

theorem jinv_step (hfair : ρ.Fair) {i : Nat} (hJ : JInv ρ (ρ.s i).facts) {kb' : KB Hom}
    (h : SatStep Rhom ch (ρ.s i) kb') : JInv ρ kb'.facts := by
  cases h with
  | narrowing f hf hs C t hft htv l r hlr σ hσ hd hu =>
    exact jinv_update ρ hJ hu (goodJ_narrowing ρ hfair hJ hf hs hft htv hlr hσ hd _ rfl)
  | fSolving f₁ f₂ h₁ h₂ hs₂ pre post X u hside _ huv σ hσ hd hu =>
    exact jinv_update ρ hJ hu (goodJ_fSolving ρ hfair hJ h₁ h₂ hs₂ hside huv hσ hd _ rfl)
  | unifying => exact hJ
  | eSolving => exact hJ

/-- **The invariant of Lemma 16**: along a fair run from a frame in normal form, every context
fact `[C | Δ]` has a decomposition whose leaves are ground subterms in normal form of the
initial facts, eventually generated if the side terms of `Δ` are. -/
theorem jinv (hfair : ρ.Fair) (hnorm : ∀ w ∈ ρ.ϕ.dom, NormalForm Rhom (ρ.ϕ.sub w)) :
    ∀ i, JInv ρ (ρ.s i).facts
  | 0 => jinv_init ρ hnorm
  | i + 1 => jinv_step ρ hfair (jinv hfair hnorm i) (ρ.step i)

/-- **Lemma 16** (for a frame in normal form): every fair run adds finitely many solved
deduction facts. -/
theorem lemma16 (hfair : ρ.Fair) (hnorm : ∀ w ∈ ρ.ϕ.dom, NormalForm Rhom (ρ.ϕ.sub w)) :
    ∃ N, ∀ j d, ρ.AddD j d → d.Solved → j < N := by
  classical
  -- the candidate leaves form a finite list
  let G : Tm → List Tm := fun t => Classical.choose (subterms_finite t)
  let L : List Tm := (initFacts sigHom ρ.ϕ).flatMap fun f => G f.t
  have hL : ∀ u, Base ρ u → u ∈ L := fun u ⟨⟨f, hf, hs⟩, _⟩ =>
    List.mem_flatMap.2 ⟨f, hf, Classical.choose_spec (subterms_finite f.t) u hs⟩
  -- the step at which each of them is generated
  let tm : Tm → Nat := fun u => if h : EG ρ u then Classical.choose h else 0
  have htm : ∀ u, (h : EG ρ u) → Generated (ρ.s (tm u)).facts u := fun u h => by
    simp only [tm, h, dite_true]; exact Classical.choose_spec h
  refine ⟨(L.map tm).sum + 1, fun j d hd hs => ?_⟩
  by_cases hj : j < (L.map tm).sum + 1
  · exact hj
  exfalso
  have hng : ¬ Generated (ρ.s j).facts d.t := by
    rcases Run.step_upd (ρ.step j) with ⟨f, hu⟩ | ⟨e, he⟩
    · rcases Run.upd_D hu hd with ⟨_, h⟩ | ⟨hns, rfl⟩
      · exact h
      · exact absurd hs hns
    · exact (Run.not_AddD_AddE hd he).elim
  have hcov := reachable_covered ρ.init (ρ.reach j)
  apply hng
  have hmem := hd.mem
  rcases ((Run.hinv ρ (j + 1)) d hmem).solved hs with ⟨hct, hk⟩ | ⟨g, ys, _, hl, h3, _⟩
  · -- a context fact: its leaves are generated at step `j`, hence so is its term
    refine (jinv ρ hfair hnorm (j + 1) d hmem (.ctx hct hk)).gen hcov fun u hu => ?_
    have hle : tm u ≤ (L.map tm).sum := le_sum_map (hL u hu.1)
    exact ρ.gen_later (by omega) (htm u (hu.2 (solved_sideEG ρ hs)))
  · -- a symbol fact is generated by the symbol
    rw [h3]
    exact gen_app hcov (by cases g <;> simp [sigHom]) (by simp [hl]) fun t ht => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 ht; exact ⟨_, .var y⟩

end Run

/-- **Lemma 15 for fair strategies**: for a uniform `⊕`, there is no infinite fair run of the
saturation for `E_hom` from a frame in normal form. -/
theorem hom_fair_terminates {ch : RecipeChoice Hom} (huni : Uniform ch)
    (ρ : Run Rhom ch sigHom) (hnorm : ∀ w ∈ ρ.ϕ.dom, NormalForm Rhom (ρ.ϕ.sub w)) :
    ¬ ρ.Fair := by
  intro hfair
  obtain ⟨N, hN⟩ := lemma16 ρ hfair hnorm
  obtain ⟨N2, hN2⟩ := ρ.ded_bound mfH lexLt_wf mfH_rename measure_fH hN
  obtain ⟨N3, hN3⟩ := ρ.eq_bound huni meH lexLt_wf meH_rename measure_eH hN2
  rcases ρ.add (N2 + N3) with ⟨d, h⟩ | ⟨e, h⟩
  · have := hN2 _ _ h; omega
  · have := hN3 _ _ h; omega

end CK.HomT
