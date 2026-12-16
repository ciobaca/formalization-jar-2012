import ComputingKnowledge.TDTermination
import ComputingKnowledge.HomTheory

/-!
# Section 5.3 — the shape of the facts of `E_hom` (Lemma 15)

Every deduction fact of a knowledge base reachable from `Init(ϕ)` for `R_hom` and the signature
`sigHom` has one of the following shapes (`HShape`):

* **A** `[C | Δ]` where `C` is a *context term* (`Ctxt`): ground terms nested under
  `enc(_, k)`, `dec(_, k)` and `pair(_, _)`, every key `k` being a variable or a ground term,
  and every side term of `Δ` is a variable or a ground term (`Key`).  This covers the paper's
  types 1, 7, 13 and 14;
* **Sym** a symbol fact `[g(x₁, …, xₖ) | x₁, …, xₖ]` (types 2–6);
* **TPair** `[x | pair(x, y)]` or `[y | pair(x, y)]` (types 8, 9);
* **TEnc** `[x | enc(x, y), y]` (type 10);
* **TK** `[pair(g(x, z), g(y, z)) | pair(x, y), z]` for `g ∈ {enc, dec}` (types 11, 12).

The paper's type 7 has variable keys only; narrowing with `R3` may make a key ground (in
`dec(enc(t, x), k)` with `k` ground), which is why keys may also be ground here.
-/

namespace CK.HomT

open CK

/-! ### Context terms -/

/-- A key: a variable or a ground term. -/
def Key (k : Tm) : Prop := (∃ x, k = .var x) ∨ k.Ground

/-- Context terms: ground terms nested under `enc(_, k)`, `dec(_, k)`, `pair(_, _)`. -/
inductive Ctxt : Tm → Prop
  | leaf {t : Tm} : t.Ground → Ctxt t
  | enc {c k : Tm} : Ctxt c → Key k → Ctxt (.app .enc [c, k])
  | dec {c k : Tm} : Ctxt c → Key k → Ctxt (.app .dec [c, k])
  | pair {a b : Tm} : Ctxt a → Ctxt b → Ctxt (.app .pair [a, b])

theorem ground_app {g : Hom} {ts : List Tm} : (Term.app g ts).Ground ↔ ∀ t ∈ ts, t.Ground := by
  constructor
  · intro h t ht a ha; exact h a (Term.occ_app.2 ⟨t, ht, ha⟩)
  · intro h a ha
    obtain ⟨t, ht, ha⟩ := Term.occ_app.1 ha
    exact h t ht a ha

theorem ground_var {x : Nat} : ¬ (Term.var x : Tm).Ground := fun h => by
  obtain ⟨n, hn⟩ := h _ .here; cases hn

theorem Key.subst {k : Tm} (hk : Key k) {σ : Nat → Tm} (hσ : ∀ x, k.vars x → Key (σ x)) :
    Key (k.subst σ) := by
  rcases hk with ⟨x, rfl⟩ | hg
  · rw [Term.subst_var]; exact hσ x .here
  · rw [Term.subst_ground hg]; exact Or.inr hg

theorem Ctxt.not_var {t : Tm} (h : Ctxt t) (x : Nat) : t ≠ .var x := by
  rintro rfl
  cases h with
  | leaf hg => exact ground_var hg

theorem Ctxt.subst {t : Tm} (h : Ctxt t) {σ : Nat → Tm} (hσ : ∀ x, t.vars x → Key (σ x)) :
    Ctxt (t.subst σ) := by
  induction h with
  | leaf hg => rw [Term.subst_ground hg]; exact .leaf hg
  | enc _ hk ih =>
    rw [Term.subst_app]
    exact .enc (ih fun x hx => hσ x (Term.occ_app.2 ⟨_, by simp, hx⟩))
      (hk.subst fun x hx => hσ x (Term.occ_app.2 ⟨_, by simp, hx⟩))
  | dec _ hk ih =>
    rw [Term.subst_app]
    exact .dec (ih fun x hx => hσ x (Term.occ_app.2 ⟨_, by simp, hx⟩))
      (hk.subst fun x hx => hσ x (Term.occ_app.2 ⟨_, by simp, hx⟩))
  | pair _ _ iha ihb =>
    rw [Term.subst_app]
    exact .pair (iha fun x hx => hσ x (Term.occ_app.2 ⟨_, by simp, hx⟩))
      (ihb fun x hx => hσ x (Term.occ_app.2 ⟨_, by simp, hx⟩))

theorem key_ren (π : Nat → Nat) (x : Nat) : Key (Term.ren π x : Tm) := Or.inl ⟨π x, rfl⟩

theorem Key.rename {k : Tm} (hk : Key k) (π : Nat → Nat) : Key (k.subst (Term.ren π)) :=
  hk.subst fun x _ => key_ren π x

theorem Ctxt.rename {t : Tm} (h : Ctxt t) (π : Nat → Nat) : Ctxt (t.subst (Term.ren π)) :=
  h.subst fun x _ => key_ren π x

/-- A non-variable subterm of a context term is a context term. -/
theorem Ctxt.sub {C : Ctx Hom} {t : Tm} (h : Ctxt (C.fill t)) (ht : ∀ x, t ≠ .var x) :
    Ctxt t := by
  induction C with
  | hole => exact h
  | app g pre C post ih =>
    generalize hu : (Ctx.app g pre C post).fill t = u at h
    cases h with
    | leaf hg => exact .leaf (hg.sub ⟨.app g pre C post, hu.symm⟩)
    | enc hc hk | dec hc hk =>
      simp only [Ctx.fill, Term.app.injEq] at hu
      obtain ⟨rfl, hu⟩ := hu
      rcases pre with _ | ⟨p, _ | ⟨q, pre⟩⟩ <;> simp at hu
      · obtain ⟨rfl, rfl⟩ := hu; exact ih hc
      · obtain ⟨rfl, rfl, rfl⟩ := hu
        rcases hk with ⟨x, hx⟩ | hg
        · cases C with
          | hole => exact absurd hx (ht x)
          | app => simp [Ctx.fill] at hx
        · exact .leaf (hg.sub ⟨C, rfl⟩)
    | pair ha hb =>
      simp only [Ctx.fill, Term.app.injEq] at hu
      obtain ⟨rfl, hu⟩ := hu
      rcases pre with _ | ⟨p, _ | ⟨q, pre⟩⟩ <;> simp at hu
      · obtain ⟨rfl, rfl⟩ := hu; exact ih ha
      · obtain ⟨rfl, rfl, rfl⟩ := hu; exact ih hb

theorem ground_fill {C : Ctx Hom} {u u' : Tm} (h : (C.fill u).Ground) (hu' : u'.Ground) :
    (C.fill u').Ground := fun a ha => by
  rcases occ_fill (u' := u) ha with h1 | h1
  · exact h a h1
  · exact hu' a h1

theorem ground_rhs {l r : Tm} (hlr : (l, r) ∈ Rhom.rules) {σ : Nat → Tm}
    (h : (l.subst σ).Ground) : (r.subst σ).Ground := fun a ha => by
  obtain ⟨b, hb, ha⟩ := Term.occ_bind.1 ha
  cases b with
  | var x =>
    exact h a (Term.occ_bind.2 ⟨.var x, Rhom.varsRhs _ hlr x hb, ha⟩)
  | name n => simp at ha; exact ⟨n, ha⟩
  | param w => exact h a (Term.occ_bind.2 ⟨.param w, by
      have := Rhom.onlyVars _ hlr
      exact absurd hb (by simp [Rhom] at hlr; rcases hlr with h | h | h | h | h <;>
        obtain ⟨rfl, rfl⟩ := h <;> simp [Term.occ_app]), ha⟩)

/-- Rewriting at the root of a context term (which is not a variable) gives a context term. -/
theorem Ctxt.rule {l r : Tm} (hlr : (l, r) ∈ Rhom.rules) {σ : Nat → Tm}
    (h : Ctxt (l.subst σ)) : Ctxt (r.subst σ) := by
  have gr : (l.subst σ).Ground → Ctxt (r.subst σ) := fun hg => .leaf (ground_rhs hlr hg)
  have ctx2 : ∀ {g : Hom} {a b : Tm}, Ctxt (.app g [a, b]) → g = .pair → Ctxt a ∧ Ctxt b := by
    intro g a b h hg
    generalize hu : Term.app g [a, b] = u at h
    cases h with
    | leaf hg' =>
      rw [← hu, ground_app] at hg'
      exact ⟨.leaf (hg' a (by simp)), .leaf (hg' b (by simp))⟩
    | enc => simp at hu; exact absurd (hu.1.symm.trans hg) (by simp)
    | dec => simp at hu; exact absurd (hu.1.symm.trans hg) (by simp)
    | pair ha hb => simp at hu; obtain ⟨-, rfl, rfl⟩ := hu; exact ⟨ha, hb⟩
  have ctxk : ∀ {g g' : Hom} {a b : Tm}, Ctxt (.app g [a, b]) → g = g' → g' ≠ .pair →
      ((Term.app g [a, b]).Ground) ∨ (Ctxt a ∧ Key b) := by
    intro g g' a b h hg hne
    generalize hu : Term.app g [a, b] = u at h
    cases h with
    | leaf hg' => exact Or.inl (hu ▸ hg')
    | enc hc hk => simp at hu; obtain ⟨-, rfl, rfl⟩ := hu; exact Or.inr ⟨hc, hk⟩
    | dec hc hk => simp at hu; obtain ⟨-, rfl, rfl⟩ := hu; exact Or.inr ⟨hc, hk⟩
    | pair => simp at hu; exact absurd (hu.1 ▸ hg).symm hne
  simp only [Rhom, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlr
  rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- R1: `fst` only occurs in ground leaves
    apply gr
    generalize hu : Term.subst σ _ = u at h
    cases h with
    | leaf hg => exact hu ▸ hg
    | _ => simp at hu
  · apply gr
    generalize hu : Term.subst σ _ = u at h
    cases h with
    | leaf hg => exact hu ▸ hg
    | _ => simp at hu
  · -- R3
    have h' := h
    simp only [Term.subst_app, List.map_cons, List.map_nil] at h'
    rcases ctxk h' rfl (by simp) with hg | ⟨hc, _⟩
    · exact gr (by simpa using hg)
    · simp only [Term.subst_var]
      rcases ctxk hc rfl (by simp) with hg | ⟨hc', _⟩
      · exact .leaf ((ground_app.1 hg) _ (by simp))
      · simpa using hc'
  · -- R4
    have h' := h
    simp only [Term.subst_app, List.map_cons, List.map_nil] at h'
    rcases ctxk h' rfl (by simp) with hg | ⟨hc, hk⟩
    · exact gr (by simpa using hg)
    · obtain ⟨ha, hb⟩ := ctx2 hc rfl
      simp only [Term.subst_app, List.map_cons, List.map_nil]
      exact .pair (.enc ha hk) (.enc hb hk)
  · -- R5
    have h' := h
    simp only [Term.subst_app, List.map_cons, List.map_nil] at h'
    rcases ctxk h' rfl (by simp) with hg | ⟨hc, hk⟩
    · exact gr (by simpa using hg)
    · obtain ⟨ha, hb⟩ := ctx2 hc rfl
      simp only [Term.subst_app, List.map_cons, List.map_nil]
      exact .pair (.dec ha hk) (.dec hb hk)

/-- Rewriting a non-variable subterm of a context term gives a context term. -/
theorem Ctxt.fill_rule {l r : Tm} (hlr : (l, r) ∈ Rhom.rules) {σ : Nat → Tm} {D : Ctx Hom}
    (h : Ctxt (D.fill (l.subst σ))) : Ctxt (D.fill (r.subst σ)) := by
  have hlv : ∀ x, l.subst σ ≠ .var x := by
    intro x e
    obtain ⟨z, hz⟩ := var_of_subst_var e
    simp only [Rhom, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlr
    rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hz
  induction D with
  | hole => exact Ctxt.rule hlr h
  | app g pre D post ih =>
    have gr : ((Ctx.app g pre D post).fill (l.subst σ)).Ground →
        Ctxt ((Ctx.app g pre D post).fill (r.subst σ)) := fun hg =>
      .leaf (ground_fill hg (ground_rhs hlr (hg.sub ⟨_, rfl⟩)))
    show Ctxt (Term.app g (pre ++ D.fill (r.subst σ) :: post))
    have h' : Ctxt (Term.app g (pre ++ D.fill (l.subst σ) :: post)) := h
    generalize hu : Term.app g (pre ++ D.fill (l.subst σ) :: post) = u at h'
    cases h' with
    | leaf hg => subst hu; exact gr hg
    | enc hc hk | dec hc hk =>
      simp only [Term.app.injEq] at hu
      obtain ⟨rfl, hu⟩ := hu
      rcases pre with _ | ⟨p, _ | ⟨q, pre⟩⟩ <;> simp at hu
      · obtain ⟨rfl, rfl⟩ := hu; first | exact .enc (ih hc) hk | exact .dec (ih hc) hk
      · obtain ⟨rfl, rfl, rfl⟩ := hu
        rcases hk with ⟨x, hx⟩ | hg
        · cases D with
          | hole => exact absurd hx (hlv x)
          | app => simp [Ctx.fill] at hx
        · first
            | exact .enc hc (Or.inr (ground_fill hg (ground_rhs hlr (hg.sub ⟨D, rfl⟩))))
            | exact .dec hc (Or.inr (ground_fill hg (ground_rhs hlr (hg.sub ⟨D, rfl⟩))))
    | pair ha hb =>
      simp only [Term.app.injEq] at hu
      obtain ⟨rfl, hu⟩ := hu
      rcases pre with _ | ⟨p, _ | ⟨q, pre⟩⟩ <;> simp at hu
      · obtain ⟨rfl, rfl⟩ := hu; exact .pair (ih ha) hb
      · obtain ⟨rfl, rfl, rfl⟩ := hu; exact .pair ha (ih hb)


/-! ### Unifying a rule with a context term -/

/-- If some unifier keeps `x` a variable, so does a most general unifier. -/
theorem mgu_var {σ θ : Nat → Tm} {s t : Tm} (hσ : IsMGU σ s t) (hθ : s.subst θ = t.subst θ)
    {x y : Nat} (hx : θ x = .var y) : ∃ z, σ x = .var z := by
  obtain ⟨θ', h⟩ := hσ.2.1 θ hθ
  have := h x; rw [hx] at this
  exact var_of_subst_var this.symm

theorem subst_fix {t : Tm} {θ : Nat → Tm} (h : ∀ x, t.vars x → θ x = .var x) : t.subst θ = t :=
  (Term.subst_congr (τ := Term.idS) h).trans (Term.subst_id t)

theorem app2_of_subst {c a b : Tm} {g : Hom} {σ : Nat → Tm} (hc : ∀ x, c ≠ .var x)
    (h : c.subst σ = .app g [a, b]) : ∃ c₁ c₂, c = .app g [c₁, c₂] := by
  cases c with
  | atom q => cases q with
    | var x => exact absurd rfl (hc x)
    | name => simp at h
    | param => simp at h
  | app g' cs =>
    simp only [Term.subst_app, Term.app.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rcases cs with _ | ⟨c₁, _ | ⟨c₂, _ | _⟩⟩ <;> simp at h
    exact ⟨c₁, c₂, rfl⟩

theorem Ctxt.key_of_enc {c k : Tm} (h : Ctxt (.app .enc [c, k])) : Key k := by
  generalize hu : Term.app Hom.enc [c, k] = u at h
  cases h with
  | leaf hg => subst hu; exact Or.inr ((ground_app.1 hg) k (by simp))
  | enc _ hk => simp at hu; obtain ⟨rfl, rfl⟩ := hu; exact hk
  | dec => simp at hu
  | pair => simp at hu

/-- A most general unifier of a left-hand side of `R_hom` and a context term `t` (with
disjoint variables) maps the variables of `t` to variables or ground terms. -/
theorem key_mgu {l r t : Tm} (ht : Ctxt t) (hlr : (l, r) ∈ Rhom.rules) {σ : Nat → Tm}
    (hσ : IsMGU σ l t) (hd : ∀ x, t.vars x → ¬ l.vars x) : ∀ x, t.vars x → Key (σ x) := by
  -- a unifier fixing the variables of `t` keeps them variables
  have fixall : ∀ θ : Nat → Tm, l.subst θ = t → (∀ x, t.vars x → θ x = .var x) →
      ∀ x, t.vars x → Key (σ x) := by
    intro θ e hfix x hx
    obtain ⟨z, hz⟩ := mgu_var hσ (by rw [e, subst_fix hfix]) (hfix x hx)
    exact Or.inl ⟨z, hz⟩
  have e := hσ.1
  simp only [Rhom, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlr
  cases ht with
  | leaf hg => exact fun x hx => absurd hx (Term.ground_noVars hg x)
  | pair => rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at e
  | @enc c k hc hk =>
    rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at e
    -- R4
    obtain ⟨e1, e2⟩ := e
    obtain ⟨c₁, c₂, rfl⟩ := app2_of_subst hc.not_var e1.symm
    refine fixall (fun z => if z = 0 then c₁ else if z = 1 then c₂ else if z = 2 then k else .var z)
      (by simp) fun x hx => ?_
    have h := hd x hx
    simp [Term.vars, Term.occ_app] at h
    obtain ⟨⟨h0, h1⟩, h2⟩ := h
    simp [h0, h1, h2]
  | @dec c k hc hk =>
    rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at e
    · -- R3: `dec(enc(x, y), y)` against `dec(enc(c₁, k'), k)`
      obtain ⟨e1, e2⟩ := e
      obtain ⟨c₁, k', rfl⟩ := app2_of_subst hc.not_var e1.symm
      have hk' : Key k' := hc.key_of_enc
      simp only [Term.subst_app, List.map_cons, List.map_nil, Term.app.injEq, List.cons.injEq,
        and_true, true_and] at e1
      have ekk : k.subst σ = k'.subst σ := e2.symm.trans e1.2
      have hvt : ∀ x, (Term.app Hom.dec [Term.app Hom.enc [c₁, k'], k]).vars x →
          x ≠ 0 ∧ x ≠ 1 := by
        intro x hx; have h := hd x hx; simp [Term.vars, Term.occ_app] at h; exact h
      -- the unifier `{x ↦ c₁ρ, y ↦ k'ρ} ∪ ρ` for a unifier `ρ` of `k` and `k'`
      have gen : ∀ ρ : Nat → Tm, k.subst ρ = k'.subst ρ → ∀ x,
          (Term.app Hom.dec [Term.app Hom.enc [c₁, k'], k]).vars x →
          (∃ y, ρ x = .var y) → Key (σ x) := by
        intro ρ hρ x hx ⟨y, hy⟩
        let θ : Nat → Tm := fun z => if z = 0 then c₁.subst ρ else if z = 1 then k'.subst ρ
          else ρ z
        have hθt : ∀ z, (Term.app Hom.dec [Term.app Hom.enc [c₁, k'], k]).vars z →
            θ z = ρ z := fun z hz => by
          obtain ⟨h0, h1⟩ := hvt z hz; simp [θ, h0, h1]
        obtain ⟨w, hw⟩ := mgu_var hσ (θ := θ) (by
          rw [Term.subst_congr hθt]
          simp [θ, hρ]) (by rw [hθt x hx]; exact hy)
        exact Or.inl ⟨w, hw⟩
      intro x hx
      rcases hk with ⟨a, rfl⟩ | hkg <;> rcases hk' with ⟨b, rfl⟩ | hk'g
      · refine gen (Term.upd Term.idS a (.var b)) ?_ x hx ?_
        · by_cases hb : b = a <;> simp [Term.upd, hb, Term.idS]
        · by_cases hxa : x = a <;> simp [Term.upd, hxa, Term.idS]
      · by_cases hxa : x = a
        · subst hxa
          right
          have : σ x = k'.subst σ := by simpa using ekk
          rw [this, Term.subst_ground hk'g]; exact hk'g
        · refine gen (Term.upd Term.idS a k') ?_ x hx ?_
          · simp [Term.upd, Term.subst_ground hk'g]
          · simp [Term.upd, hxa, Term.idS]
      · by_cases hxb : x = b
        · subst hxb
          right
          have : σ x = k.subst σ := by simpa using ekk.symm
          rw [this, Term.subst_ground hkg]; exact hkg
        · refine gen (Term.upd Term.idS b k) ?_ x hx ?_
          · simp [Term.upd, Term.subst_ground hkg]
          · simp [Term.upd, hxb, Term.idS]
      · refine gen Term.idS ?_ x hx ⟨x, rfl⟩
        rw [Term.subst_ground hkg, Term.subst_ground hk'g]
        rw [Term.subst_ground hkg, Term.subst_ground hk'g] at ekk
        exact ekk
    · -- R5
      obtain ⟨e1, e2⟩ := e
      obtain ⟨c₁, c₂, rfl⟩ := app2_of_subst hc.not_var e1.symm
      refine fixall (fun z => if z = 0 then c₁ else if z = 1 then c₂ else if z = 2 then k else .var z)
        (by simp) fun x hx => ?_
      have h := hd x hx
      simp [Term.vars, Term.occ_app] at h
      obtain ⟨⟨h0, h1⟩, h2⟩ := h
      simp [h0, h1, h2]


/-! ### The shapes of the deduction facts -/

abbrev pairT (a b : Tm) : Tm := .app .pair [a, b]

/-- The shapes of the deduction facts of `E_hom` (see the module docstring). -/
inductive HShape (f : DFact Hom) : Prop
  | ctx : Ctxt f.t → (∀ p ∈ f.side, Key p.2) → HShape f
  | sym (g : Hom) (ys : List Nat) : ys.Nodup → ys.length = sigHom.ar g →
      f.t = .app g (ys.map Term.var) → f.side.map Prod.snd = ys.map Term.var → HShape f
  | tpair (a b : Nat) : a ≠ b → (f.t = .var a ∨ f.t = .var b) →
      f.side.map Prod.snd = [pairT (.var a) (.var b)] → HShape f
  | tenc (a b : Nat) : a ≠ b → f.t = .var a →
      f.side.map Prod.snd = [.app .enc [.var a, .var b], .var b] → HShape f
  | tk (g : Hom) (a b c : Nat) : (g = .enc ∨ g = .dec) → a ≠ b → a ≠ c → b ≠ c →
      f.t = pairT (.app g [.var a, .var c]) (.app g [.var b, .var c]) →
      f.side.map Prod.snd = [pairT (.var a) (.var b), .var c] → HShape f

/-- The invariant. -/
def HInv (Fs : List (DFact Hom)) : Prop := ∀ f ∈ Fs, HShape f

/-- A fact that may be added: of some shape, or solved and already generated. -/
def GoodH (Fs : List (DFact Hom)) (f₀ : DFact Hom) : Prop :=
  HShape f₀ ∨ (f₀.Solved ∧ Generated Fs f₀.t)

theorem rename_snd' (f : DFact Hom) (π : Nat → Nat) :
    (f.rename π).side.map Prod.snd = (f.side.map Prod.snd).map (Term.subst (Term.ren π)) := by
  simp [DFact.rename, Side.rename]

theorem HShape.rename {f : DFact Hom} (h : HShape f) {π : Nat → Nat} (hπ : Bijective π) :
    HShape (f.rename π) := by
  have inj : ∀ {a b : Nat}, a ≠ b → π a ≠ π b := fun h e => h (hπ.injective e)
  cases h with
  | ctx hc hk =>
    refine .ctx (hc.rename π) fun p hp => ?_
    simp only [DFact.rename, Side.rename, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact (hk q hq).rename π
  | sym g ys hnd hl ht hs =>
    refine .sym g (ys.map π) (nodup_map_of_inj (fun a b e => hπ.injective e) hnd) (by simp [hl])
      ?_ ?_
    · show f.t.subst (Term.ren π) = _
      rw [ht]; simp [Term.ren]
    · rw [rename_snd', hs]; simp [Term.ren]
  | tpair a b hab ht hs =>
    refine .tpair (π a) (π b) (inj hab) ?_ (by rw [rename_snd', hs]; simp [Term.ren])
    show f.t.subst (Term.ren π) = _ ∨ f.t.subst (Term.ren π) = _
    rcases ht with ht | ht <;> rw [ht] <;> simp [Term.ren]
  | tenc a b hab ht hs =>
    refine .tenc (π a) (π b) (inj hab) ?_ (by rw [rename_snd', hs]; simp [Term.ren])
    show f.t.subst (Term.ren π) = _
    rw [ht]; simp [Term.ren]
  | tk g a b c hg hab hac hbc ht hs =>
    refine .tk g (π a) (π b) (π c) hg (inj hab) (inj hac) (inj hbc) ?_
      (by rw [rename_snd', hs]; simp [Term.ren])
    show f.t.subst (Term.ren π) = _
    rw [ht]; simp [Term.ren]

theorem HInv.memRen {Fs : List (DFact Hom)} (h : HInv Fs) {f : DFact Hom} (hf : MemRen f Fs) :
    HShape f := by
  obtain ⟨g, hg, π, hπ, rfl⟩ := hf
  exact (h g hg).rename hπ

theorem not_solved_of_mem {f : DFact Hom} {u : Tm} (hu : ∀ x, u ≠ .var x)
    (h : u ∈ f.side.map Prod.snd) : ¬ f.Solved := fun hs => by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
  obtain ⟨x, hx⟩ := hs p hp
  exact hu x hx

/-- Solved facts are context facts or symbol facts. -/
theorem HShape.solved {f : DFact Hom} (h : HShape f) (hs : f.Solved) :
    (Ctxt f.t ∧ ∀ p ∈ f.side, Key p.2) ∨ ∃ (g : Hom) (ys : List Nat), ys.Nodup ∧ ys.length = sigHom.ar g ∧
      f.t = .app g (ys.map Term.var) ∧ f.side.map Prod.snd = ys.map Term.var := by
  cases h with
  | ctx hc hk => exact Or.inl ⟨hc, hk⟩
  | sym g ys hnd hl ht hsd => exact Or.inr ⟨g, ys, hnd, hl, ht, hsd⟩
  | tpair a b _ _ hsd => exact absurd hs (not_solved_of_mem (u := pairT (.var a) (.var b)) (by simp) (by rw [hsd]; simp))
  | tenc a b _ _ hsd =>
    exact absurd hs (not_solved_of_mem (u := .app .enc [.var a, .var b]) (by simp) (by rw [hsd]; simp))
  | tk g a b c _ _ _ _ _ hsd =>
    exact absurd hs (not_solved_of_mem (u := pairT (.var a) (.var b)) (by simp) (by rw [hsd]; simp))

/-- A symbol fact is in canonical form. -/
theorem sym_no_canon {f : DFact Hom} {g : Hom} {ys : List Nat} (hnd : ys.Nodup)
    (ht : f.t = .app g (ys.map Term.var)) (hs : f.side.map Prod.snd = ys.map Term.var) :
    ∀ f', ¬ CanonStep f f' := by
  intro f' h
  have hnd' : (f.side.map Prod.snd).Nodup := by
    rw [hs]; exact nodup_map_of_inj (fun a b e => by cases e; rfl) hnd
  cases h with
  | merge R t pre post Xi Xj x _ hj _ =>
    simp only [List.map_append, List.map_cons] at hnd'
    rw [List.nodup_append, List.nodup_cons] at hnd'
    simp only [List.mem_append] at hj
    rcases hj with hj | hj
    · exact hnd'.2.2 _ (List.mem_map.2 ⟨_, hj, rfl⟩) _ (List.mem_cons_self ..) rfl
    · exact hnd'.2.1.1 (List.mem_map.2 ⟨_, hj, rfl⟩)
  | drop R t pre post Xi x _ hx _ =>
    apply hx
    simp only at ht hs
    rw [ht]
    have : (Term.var x : Tm) ∈ ys.map Term.var := by rw [← hs]; simp
    exact Term.occ_app.2 ⟨_, this, .here⟩

theorem HShape.canon {f f' : DFact Hom} (h : HShape f) (hs : f.Solved)
    (hc : Star CanonStep f f') : HShape f' := by
  rcases h.solved hs with ⟨hct, hk⟩ | ⟨g, ys, hnd, _, ht, hsd⟩
  · refine .ctx (by rw [Star.canon_t hc]; exact hct) fun p hp => hk p (Star.canon_side hc p hp)
  · have nc := sym_no_canon hnd ht hsd
    have : f' = f := by
      clear h
      induction hc with
      | refl => rfl
      | tail _ hst ih => subst ih; exact absurd hst (nc _)
    rw [this]; exact h


theorem inv_updateH {ch : RecipeChoice Hom} {kb kb' : KB Hom} {f₀ : DFact Hom}
    (hinv : HInv kb.facts) (hu : Update ch kb f₀ kb') (hg : GoodH kb.facts f₀) :
    HInv kb'.facts := by
  cases hu with
  | useful hs hng f' hc =>
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · rcases hg with hg | ⟨_, hgen⟩
      · exact hg.canon hs hc.1
      · exact absurd hgen hng
    · exact hinv f hf
  | redundant => exact hinv
  | unsolved hs =>
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · rcases hg with hg | ⟨hs', _⟩
      · exact hg
      · exact absurd hs' hs
    · exact hinv f hf

theorem symFact_shape (g : Hom) : HShape (symFact g (sigHom.ar g)) := by
  refine .sym g ((List.range (sigHom.ar g)).map fun i => 2 * i + 1)
    (nodup_map_of_inj (fun a b e => by omega) List.nodup_range) (by simp) ?_ ?_
  · simp [symFact, List.map_map]
  · simp [symFact, List.map_map]

theorem inv_initH {ch : RecipeChoice Hom} {ϕ : Frame Hom} {kb₀ : KB Hom}
    (hinit : Init ch sigHom ϕ kb₀) : HInv kb₀.facts := by
  have hc : ∀ f ∈ initFacts sigHom ϕ, ∀ g, ¬ CanonStep f g := by
    intro f hf
    simp only [initFacts, List.mem_append, List.mem_map] at hf
    rcases hf with (⟨w, _, rfl⟩ | ⟨n, _, rfl⟩) | ⟨g, _, rfl⟩
    · exact no_canon_nil
    · exact no_canon_nil
    · exact symFact_canon g _
  intro f hf
  have hf := (updateAll_facts hinit hc f hf).resolve_left (by simp)
  simp only [initFacts, List.mem_append, List.mem_map] at hf
  rcases hf with (⟨w, _, rfl⟩ | ⟨n, _, rfl⟩) | ⟨g, _, rfl⟩
  · exact .ctx (.leaf (ϕ.ground w)) (by simp)
  · exact .ctx (.leaf fun a ha => ⟨n, Term.occ_atom.1 ha⟩) (by simp)
  · exact symFact_shape g


/-! ### Narrowing -/

theorem mgu_ne {σ θ : Nat → Tm} {s t : Tm} (hσ : IsMGU σ s t) (hθ : s.subst θ = t.subst θ)
    {x y x' y' a b : Nat} (hx : θ x = .var x') (hy : θ y = .var y') (hne : x' ≠ y')
    (ha : σ x = .var a) (hb : σ y = .var b) : a ≠ b := by
  obtain ⟨θ', h⟩ := hσ.2.1 θ hθ
  intro e; subst e
  have h1 := h x; have h2 := h y
  rw [hx, ha, Term.subst_var] at h1; rw [hy, hb, Term.subst_var] at h2
  have := h1.trans h2.symm
  simp at this; exact hne this

theorem goodH_narrowing {kb : KB Hom} (hinv : HInv kb.facts) {f : DFact Hom}
    (hf : MemRen f kb.facts) (hs : f.Solved) {C : Ctx Hom} {t : Tm}
    (hft : f.t = C.fill t) (htv : ∀ x, t ≠ .var x) {l r : Tm}
    (hlr : (l, r) ∈ Rhom.rules) {σ : Nat → Tm} (hσ : IsMGU σ l t)
    (hdisj : ∀ x, f.Vars x → ¬ l.vars x) :
    GoodH kb.facts ⟨f.R, (C.fill r).subst σ, f.side.subst σ⟩ := by
  left
  rcases (hinv.memRen hf).solved hs with ⟨hct, hk⟩ | ⟨g, ys, hnd, hl, h3, h4⟩
  · -- a context fact
    have hfv : ∀ x, f.t.vars x → f.Vars x := fun x h => Or.inr (Or.inl h)
    have hct' : Ctxt t := Ctxt.sub (hft ▸ hct) htv
    have hσK : ∀ x, f.Vars x → Key (σ x) := by
      intro x hx
      by_cases htx : t.vars x
      · exact key_mgu hct' hlr hσ (fun y hy => hdisj y (hfv y (by
          rw [hft]; exact Ctx.fill_occ hy))) x htx
      · exact Or.inl ⟨x, hσ.2.2.1 x (hdisj x hx) htx⟩
    refine .ctx ?_ ?_
    · show Ctxt ((C.fill r).subst σ)
      rw [Ctx.subst_fill]
      apply Ctxt.fill_rule hlr
      rw [hσ.1, ← Ctx.subst_fill, ← hft]
      exact hct.subst fun x hx => hσK x (hfv x hx)
    · intro p hp
      simp only [Side.subst, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact (hk q hq).subst fun x hx => hσK x (Or.inr (Or.inr ⟨q, hq, Or.inr hx⟩))
  · -- a symbol fact: narrowing at the root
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
    have hyl : ∀ y ∈ ys, ∀ i, l.vars i → y ≠ i := fun y hy i hi e => hdisj y
      (Or.inr (Or.inl (by rw [h3]; exact Term.occ_app.2 ⟨_, List.mem_map_of_mem hy, .here⟩)))
      (e ▸ hi)
    have hS : (f.side.subst σ).map Prod.snd = (ys.map Term.var).map (Term.subst σ) := by
      rw [side_subst_snd, h4]
    have e := hσ.1
    rw [← hft, h3] at e
    have hσ' : IsMGU σ l (.app g (ys.map Term.var)) := by rw [← h3, hft]; exact hσ
    clear hσ
    simp only [Rhom, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlr
    rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rw [Term.subst_app, Term.subst_app] at e <;> obtain ⟨rfl, e2⟩ := Term.app.inj e
    · -- R1
      obtain ⟨y₁, rfl⟩ : ∃ y₁, ys = [y₁] := by
        rcases ys with _ | ⟨y₁, _ | _⟩ <;> simp [sigHom] at hl ⊢
      have h0 := hyl y₁ (by simp) 0 (by simp [Term.vars, Term.occ_app])
      have h1 := hyl y₁ (by simp) 1 (by simp [Term.vars, Term.occ_app])
      simp at e2
      let θ : Nat → Tm := fun z => if z = y₁ then pairT (.var 0) (.var 1) else .var z
      have hθ : (Term.app Hom.fst [pairT (.var 0) (.var 1)]).subst θ =
          (Term.app Hom.fst ([y₁].map Term.var)).subst θ := by
        simp [θ, Ne.symm h0, Ne.symm h1]
      have hθ0 : θ 0 = .var 0 := by simp [θ, Ne.symm h0]
      have hθ1 : θ 1 = .var 1 := by simp [θ, Ne.symm h1]
      obtain ⟨a, ha⟩ := mgu_var hσ' hθ hθ0
      obtain ⟨b, hb⟩ := mgu_var hσ' hθ hθ1
      refine .tpair a b (mgu_ne hσ' hθ hθ0 hθ1 (by decide) ha hb) (Or.inl (by simp [ha])) ?_
      rw [hS]; simp [← e2, ha, hb]
    · -- R2
      obtain ⟨y₁, rfl⟩ : ∃ y₁, ys = [y₁] := by
        rcases ys with _ | ⟨y₁, _ | _⟩ <;> simp [sigHom] at hl ⊢
      have h0 := hyl y₁ (by simp) 0 (by simp [Term.vars, Term.occ_app])
      have h1 := hyl y₁ (by simp) 1 (by simp [Term.vars, Term.occ_app])
      simp at e2
      let θ : Nat → Tm := fun z => if z = y₁ then pairT (.var 0) (.var 1) else .var z
      have hθ : (Term.app Hom.snd [pairT (.var 0) (.var 1)]).subst θ =
          (Term.app Hom.snd ([y₁].map Term.var)).subst θ := by
        simp [θ, Ne.symm h0, Ne.symm h1]
      have hθ0 : θ 0 = .var 0 := by simp [θ, Ne.symm h0]
      have hθ1 : θ 1 = .var 1 := by simp [θ, Ne.symm h1]
      obtain ⟨a, ha⟩ := mgu_var hσ' hθ hθ0
      obtain ⟨b, hb⟩ := mgu_var hσ' hθ hθ1
      refine .tpair a b (mgu_ne hσ' hθ hθ0 hθ1 (by decide) ha hb) (Or.inr (by simp [hb])) ?_
      rw [hS]; simp [← e2, ha, hb]
    · -- R3
      obtain ⟨y₁, y₂, rfl⟩ : ∃ y₁ y₂, ys = [y₁, y₂] := by
        rcases ys with _ | ⟨y₁, _ | ⟨y₂, _ | _⟩⟩ <;> simp [sigHom] at hl ⊢
      have h10 := hyl y₁ (by simp) 0 (by simp [Term.vars, Term.occ_app])
      have h11 := hyl y₁ (by simp) 1 (by simp [Term.vars, Term.occ_app])
      have h20 := hyl y₂ (by simp) 0 (by simp [Term.vars, Term.occ_app])
      have h21 := hyl y₂ (by simp) 1 (by simp [Term.vars, Term.occ_app])
      have h12 : y₁ ≠ y₂ := by simpa using hnd
      simp at e2
      let θ : Nat → Tm := fun z => if z = y₁ then .app .enc [.var 0, .var 1]
        else if z = y₂ then .var 1 else .var z
      have hθ : (Term.app Hom.dec [.app .enc [.var 0, .var 1], .var 1]).subst θ =
          (Term.app Hom.dec ([y₁, y₂].map Term.var)).subst θ := by
        simp [θ, Ne.symm h10, Ne.symm h11, Ne.symm h20, Ne.symm h21, Ne.symm h12]
      have hθ0 : θ 0 = .var 0 := by simp [θ, Ne.symm h10, Ne.symm h20]
      have hθ1 : θ 1 = .var 1 := by simp [θ, Ne.symm h11, Ne.symm h21]
      obtain ⟨a, ha⟩ := mgu_var hσ' hθ hθ0
      obtain ⟨b, hb⟩ := mgu_var hσ' hθ hθ1
      refine .tenc a b (mgu_ne hσ' hθ hθ0 hθ1 (by decide) ha hb) (by simp [ha]) ?_
      rw [hS]; simp [← e2.1, ← e2.2, ha, hb]
    · -- R4
      obtain ⟨y₁, y₂, rfl⟩ : ∃ y₁ y₂, ys = [y₁, y₂] := by
        rcases ys with _ | ⟨y₁, _ | ⟨y₂, _ | _⟩⟩ <;> simp [sigHom] at hl ⊢
      have h10 := hyl y₁ (by simp) 0 (by simp [Term.vars, Term.occ_app])
      have h11 := hyl y₁ (by simp) 1 (by simp [Term.vars, Term.occ_app])
      have h12' := hyl y₁ (by simp) 2 (by simp [Term.vars, Term.occ_app])
      have h20 := hyl y₂ (by simp) 0 (by simp [Term.vars, Term.occ_app])
      have h21 := hyl y₂ (by simp) 1 (by simp [Term.vars, Term.occ_app])
      have h22 := hyl y₂ (by simp) 2 (by simp [Term.vars, Term.occ_app])
      have h12 : y₁ ≠ y₂ := by simpa using hnd
      simp at e2
      let θ : Nat → Tm := fun z => if z = y₁ then pairT (.var 0) (.var 1)
        else if z = y₂ then .var 2 else .var z
      have hθ : (Term.app Hom.enc [pairT (.var 0) (.var 1), .var 2]).subst θ =
          (Term.app Hom.enc ([y₁, y₂].map Term.var)).subst θ := by
        simp [θ, Ne.symm h10, Ne.symm h11, Ne.symm h12', Ne.symm h20, Ne.symm h21,
          Ne.symm h22, Ne.symm h12]
      have hθ0 : θ 0 = .var 0 := by simp [θ, Ne.symm h10, Ne.symm h20]
      have hθ1 : θ 1 = .var 1 := by simp [θ, Ne.symm h11, Ne.symm h21]
      have hθ2 : θ 2 = .var 2 := by simp [θ, Ne.symm h12', Ne.symm h22]
      obtain ⟨a, ha⟩ := mgu_var hσ' hθ hθ0
      obtain ⟨b, hb⟩ := mgu_var hσ' hθ hθ1
      obtain ⟨c, hc⟩ := mgu_var hσ' hθ hθ2
      refine .tk .enc a b c (Or.inl rfl) (mgu_ne hσ' hθ hθ0 hθ1 (by decide) ha hb)
        (mgu_ne hσ' hθ hθ0 hθ2 (by decide) ha hc) (mgu_ne hσ' hθ hθ1 hθ2 (by decide) hb hc)
        (by simp [ha, hb, hc]) ?_
      rw [hS]; simp [← e2.1, ← e2.2, ha, hb, hc]
    · -- R5
      obtain ⟨y₁, y₂, rfl⟩ : ∃ y₁ y₂, ys = [y₁, y₂] := by
        rcases ys with _ | ⟨y₁, _ | ⟨y₂, _ | _⟩⟩ <;> simp [sigHom] at hl ⊢
      have h10 := hyl y₁ (by simp) 0 (by simp [Term.vars, Term.occ_app])
      have h11 := hyl y₁ (by simp) 1 (by simp [Term.vars, Term.occ_app])
      have h12' := hyl y₁ (by simp) 2 (by simp [Term.vars, Term.occ_app])
      have h20 := hyl y₂ (by simp) 0 (by simp [Term.vars, Term.occ_app])
      have h21 := hyl y₂ (by simp) 1 (by simp [Term.vars, Term.occ_app])
      have h22 := hyl y₂ (by simp) 2 (by simp [Term.vars, Term.occ_app])
      have h12 : y₁ ≠ y₂ := by simpa using hnd
      simp at e2
      let θ : Nat → Tm := fun z => if z = y₁ then pairT (.var 0) (.var 1)
        else if z = y₂ then .var 2 else .var z
      have hθ : (Term.app Hom.dec [pairT (.var 0) (.var 1), .var 2]).subst θ =
          (Term.app Hom.dec ([y₁, y₂].map Term.var)).subst θ := by
        simp [θ, Ne.symm h10, Ne.symm h11, Ne.symm h12', Ne.symm h20, Ne.symm h21,
          Ne.symm h22, Ne.symm h12]
      have hθ0 : θ 0 = .var 0 := by simp [θ, Ne.symm h10, Ne.symm h20]
      have hθ1 : θ 1 = .var 1 := by simp [θ, Ne.symm h11, Ne.symm h21]
      have hθ2 : θ 2 = .var 2 := by simp [θ, Ne.symm h12', Ne.symm h22]
      obtain ⟨a, ha⟩ := mgu_var hσ' hθ hθ0
      obtain ⟨b, hb⟩ := mgu_var hσ' hθ hθ1
      obtain ⟨c, hc⟩ := mgu_var hσ' hθ hθ2
      refine .tk .dec a b c (Or.inr rfl) (mgu_ne hσ' hθ hθ0 hθ1 (by decide) ha hb)
        (mgu_ne hσ' hθ hθ0 hθ2 (by decide) ha hc) (mgu_ne hσ' hθ hθ1 hθ2 (by decide) hb hc)
        (by simp [ha, hb, hc]) ?_
      rw [hS]; simp [← e2.1, ← e2.2, ha, hb, hc]


/-! ### F-Solving -/

/-- Unifying a ground term: every variable goes to a variable or a ground term. -/
theorem key_all {σ : Nat → Tm} {s u : Tm} (hσ : IsMGU σ s u) (hu : u.Ground) :
    ∀ x, Key (σ x) := by
  intro x
  by_cases hx : s.vars x
  · right
    intro a ha
    have e := hσ.1
    rw [Term.subst_ground hu] at e
    exact hu a (e ▸ Term.occ_bind.2 ⟨.var x, hx, ha⟩)
  · exact Or.inl ⟨x, hσ.2.2.1 x hx (Term.ground_noVars hu x)⟩

theorem Ctxt.inv2 {g : Hom} {a b : Tm} (h : Ctxt (.app g [a, b])) : Ctxt a ∧ Key b ∨
    g = .pair ∧ Ctxt a ∧ Ctxt b := by
  generalize hu : Term.app g [a, b] = u at h
  cases h with
  | leaf hg =>
    subst hu
    have := ground_app.1 hg
    exact Or.inl ⟨.leaf (this a (by simp)), Or.inr (this b (by simp))⟩
  | enc hc hk | dec hc hk => simp at hu; obtain ⟨-, rfl, rfl⟩ := hu; exact Or.inl ⟨hc, hk⟩
  | pair ha hb => simp at hu; obtain ⟨rfl, rfl, rfl⟩ := hu; exact Or.inr ⟨rfl, ha, hb⟩

theorem Ctxt.fst2 {g : Hom} {a b : Tm} (h : Ctxt (.app g [a, b])) : Ctxt a := by
  rcases h.inv2 with ⟨h, _⟩ | ⟨_, h, _⟩ <;> exact h

theorem Ctxt.snd_pair {a b : Tm} (h : Ctxt (pairT a b)) : Ctxt b := by
  rcases h.inv2 with ⟨_, hk⟩ | ⟨_, _, h⟩
  · rcases hk with ⟨x, rfl⟩ | hg
    · -- `pair(a, x)` is not a context term
      generalize hu : pairT a (.var x) = u at h
      cases h with
      | leaf hg => subst hu; exact absurd ((ground_app.1 hg) (.var x) (by simp)) ground_var
      | pair _ hb => simp at hu; obtain ⟨rfl, rfl⟩ := hu; exact hb
      | enc => simp at hu
      | dec => simp at hu
    · exact .leaf hg
  · exact h

theorem side_one {Δ pre post : Side Hom} {X : Nat} {u w : Tm} (h : Δ.map Prod.snd = [w])
    (hs : Δ = pre ++ (X, u) :: post) : pre = [] ∧ post = [] ∧ u = w := by
  subst hs
  rcases pre with _ | ⟨p, pre⟩ <;> simp at h ⊢
  exact ⟨h.2, h.1⟩

theorem side_two {Δ pre post : Side Hom} {X : Nat} {u w : Tm} {y : Nat}
    (h : Δ.map Prod.snd = [w, .var y]) (hs : Δ = pre ++ (X, u) :: post)
    (hu : ∀ x, u ≠ .var x) : pre = [] ∧ u = w ∧ post.map Prod.snd = [.var y] := by
  subst hs
  rcases pre with _ | ⟨p, _ | ⟨q, pre⟩⟩ <;> simp at h ⊢
  · exact ⟨h.1, h.2⟩
  · exact absurd h.2.1 (hu y)

/-- Solving `X ▷ h(a, b)` with a fact whose term is `h(s₁, s₂)`. -/
theorem solve2 {σ : Nat → Tm} {s : Tm} {h : Hom} {a b : Nat} {s₁ s₂ : Tm} (hab : a ≠ b)
    (hσ : IsMGU σ s (.app h [.var a, .var b])) (hs : s = .app h [s₁, s₂])
    (ha : ¬ s.vars a) (hb : ¬ s.vars b) :
    (∀ x, x ≠ a → x ≠ b → ∃ z, σ x = .var z) ∧ σ a = s₁.subst σ ∧ σ b = s₂.subst σ := by
  let θ : Nat → Tm := fun z => if z = a then s₁ else if z = b then s₂ else .var z
  have hθ : s.subst θ = (Term.app h [.var a, .var b]).subst θ := by
    rw [subst_fix fun x hx => by
      have h1 : x ≠ a := fun e => ha (e ▸ hx)
      have h2 : x ≠ b := fun e => hb (e ▸ hx)
      simp [θ, h1, h2]]
    simp [θ, hs, Ne.symm hab]
  refine ⟨fun x h1 h2 => mgu_var hσ hθ (show θ x = .var x by simp [θ, h1, h2]), ?_⟩
  have e := hσ.1
  rw [hs] at e
  simp at e
  exact ⟨e.1.symm, e.2.symm⟩

theorem key_res {σ : Nat → Tm} {Δ₁ Δ₂ : Side Hom} (h1 : ∀ q ∈ Δ₁, Key (q.2.subst σ))
    (h2 : ∀ q ∈ Δ₂, Key (q.2.subst σ)) : ∀ p ∈ Side.subst σ Δ₁ ++ Side.subst σ Δ₂, Key p.2 := by
  intro p hp
  simp only [Side.subst, List.mem_append, List.mem_map] at hp
  rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · exact h1 q hq
  · exact h2 q hq

theorem solved_res {σ : Nat → Tm} {Δ₁ Δ₂ : Side Hom} (h1 : ∀ q ∈ Δ₁, ∃ x, q.2.subst σ = .var x)
    (h2 : ∀ q ∈ Δ₂, ∃ x, q.2.subst σ = .var x) : (Side.subst σ Δ₁ ++ Side.subst σ Δ₂).Solved := by
  intro p hp
  simp only [Side.subst, List.mem_append, List.mem_map] at hp
  rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · exact h1 q hq
  · exact h2 q hq

theorem mem_post {post : Side Hom} {y : Nat} (h : post.map Prod.snd = [.var y]) {q : Nat × Tm}
    (hq : q ∈ post) : q.2 = .var y := by
  have : q.2 ∈ post.map Prod.snd := List.mem_map_of_mem hq
  rw [h] at this; simpa using this

theorem gen_app2 {ϕ : Frame Hom} {kb : KB Hom} (hcov : ∀ f ∈ initFacts sigHom ϕ, Covered kb f)
    {g : Hom} (hg : g = .enc ∨ g = .dec ∨ g = .pair) {s t : Tm} (hs : Generated kb.facts s)
    (ht : Generated kb.facts t) : Generated kb.facts (.app g [s, t]) :=
  gen_app hcov (by cases g <;> simp [sigHom]) (by rcases hg with rfl | rfl | rfl <;> simp [sigHom])
    fun u hu => by simp at hu; rcases hu with rfl | rfl; exact hs; exact ht

/-- A context fact (with side terms variables or ground terms). -/
inductive CtxF (f : DFact Hom) : Prop
  | ctx : Ctxt f.t → (∀ p ∈ f.side, Key p.2) → CtxF f

/-- The result of F-Solving: a context fact, or solved and already generated. -/
def FRes (Fs : List (DFact Hom)) (f : DFact Hom) : Prop :=
  CtxF f ∨ (f.Solved ∧ Generated Fs f.t)

theorem fres_fSolving {ϕ : Frame Hom} {kb : KB Hom} (hinv : HInv kb.facts)
    (hcov : ∀ f ∈ initFacts sigHom ϕ, Covered kb f)
    {f₁ f₂ : DFact Hom} (h₁ : MemRen f₁ kb.facts) (h₂ : MemRen f₂ kb.facts)
    (hs₂ : f₂.Solved) {pre post : Side Hom} {X : Nat} {u : Tm}
    (hside : f₁.side = pre ++ (X, u) :: post) (huv : ∀ x, u ≠ .var x)
    {σ : Nat → Tm} (hσ : IsMGU σ f₂.t u) (hdisj : ∀ x, f₁.Vars x → ¬ f₂.Vars x) :
    FRes kb.facts ⟨f₁.R.subst (Term.upd Term.idS X f₂.R), f₁.t.subst σ,
      Side.subst σ (pre ++ post) ++ f₂.side.subst σ⟩ := by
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
    -- `u` is ground
    have hug : u.Ground := by
      rcases hk (X, u) (by rw [hside]; simp) with ⟨x, hx⟩ | hg
      · exact absurd hx (huv x)
      · exact hg
    have hK := key_all hσ hug
    left
    refine .ctx (hct.subst fun x _ => hK x) (key_res (fun q hq => ?_) (fun q hq => ?_))
    · exact (hk q (by
      rw [hside]; simp only [List.mem_append, List.mem_cons] at hq ⊢
      rcases hq with h | h <;> simp [h])).subst fun x _ => hK x
    · obtain ⟨y, hy, _⟩ := hs2v q hq
      rw [hy, Term.subst_var]; exact hK y
  | sym g ys _ _ _ hsd =>
    exact absurd (by rw [← hsd]; exact List.mem_map.2 ⟨(X, u), by rw [hside]; simp, rfl⟩ :
      u ∈ ys.map Term.var) (fun h => by obtain ⟨y, _, hy⟩ := List.mem_map.1 h; exact huv y hy.symm)
  | tpair a b hab ht hsd =>
    obtain ⟨rfl, rfl, rfl⟩ := side_one hsd hside
    have ha2 : ¬ f₂.Vars a := hdisj a (hu1 a (Term.occ_app.2 ⟨_, by simp, .here⟩))
    have hb2 : ¬ f₂.Vars b := hdisj b (hu1 b (Term.occ_app.2 ⟨_, by simp, .here⟩))
    have hres : f₁.t.subst σ = σ a ∨ f₁.t.subst σ = σ b := by
      rcases ht with h | h <;> rw [h, Term.subst_var] <;> simp
    rcases hsh2 with ⟨hc2, _⟩ | ⟨g, ys, hnd, hl, h3, h4⟩
    · have e := hσ.1
      simp only [pairT, Term.subst_app, List.map_cons, List.map_nil, Term.subst_var] at e
      obtain ⟨c₁, c₂, hc⟩ := app2_of_subst hc2.not_var e
      obtain ⟨hv, hσa, hσb⟩ := solve2 hab hσ hc (fun h => ha2 (h2t a h)) (fun h => hb2 (h2t b h))
      have hK : ∀ x, f₂.Vars x → Key (σ x) := fun x hx => by
        obtain ⟨z, hz⟩ := hv x (fun e => ha2 (e ▸ hx)) (fun e => hb2 (e ▸ hx))
        exact Or.inl ⟨z, hz⟩
      have hc' : Ctxt (pairT c₁ c₂) := by unfold pairT; rw [← hc]; exact hc2
      have hsub : ∀ c, Ctxt c → (∀ x, c.vars x → f₂.t.vars x) → Ctxt (c.subst σ) :=
        fun c h hcv => h.subst fun x hx => hK x (h2t x (hcv x hx))
      left
      refine .ctx ?_ (key_res (by simp) fun q hq => ?_)
      · rcases hres with h | h <;> rw [h]
        · rw [hσa]; exact hsub c₁ hc'.fst2 fun x hx => by
            rw [hc]; exact Term.occ_app.2 ⟨_, by simp, hx⟩
        · rw [hσb]; exact hsub c₂ hc'.snd_pair fun x hx => by
            rw [hc]; exact Term.occ_app.2 ⟨_, by simp, hx⟩
      · obtain ⟨y, hy, hyv⟩ := hs2v q hq
        rw [hy, Term.subst_var]; exact hK y hyv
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
      right
      refine ⟨solved_res (by simp) fun q hq => ?_, ?_⟩
      · have : q.2 ∈ [y₁, y₂].map Term.var := by rw [← h4]; exact List.mem_map_of_mem hq
        obtain ⟨y, hy', e⟩ := List.mem_map.1 this
        rw [← e, Term.subst_var]; exact hz y hy'
      · show Generated kb.facts (f₁.t.subst σ)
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
    rcases hsh2 with ⟨hc2, _⟩ | ⟨g, ys, hnd, hl, h3, h4⟩
    · have e := hσ.1
      simp only [Term.subst_app, List.map_cons, List.map_nil, Term.subst_var] at e
      obtain ⟨c₁, k, hc⟩ := app2_of_subst hc2.not_var e
      obtain ⟨hv, hσa, hσb⟩ := solve2 hab hσ hc (fun h => ha2 (h2t a h)) (fun h => hb2 (h2t b h))
      have hK : ∀ x, f₂.Vars x → Key (σ x) := fun x hx => by
        obtain ⟨z, hz⟩ := hv x (fun e => ha2 (e ▸ hx)) (fun e => hb2 (e ▸ hx))
        exact Or.inl ⟨z, hz⟩
      have hc' : Ctxt (.app .enc [c₁, k]) := by rw [← hc]; exact hc2
      left
      refine .ctx ?_ (key_res (fun q hq => ?_) fun q hq => ?_)
      · rw [hres, hσa]
        exact hc'.fst2.subst fun x hx => hK x (h2t x (by
          rw [hc]; exact Term.occ_app.2 ⟨_, by simp, hx⟩))
      · have hq' : q ∈ post := by simpa using hq
        rw [mem_post hpost hq', Term.subst_var, hσb]
        exact hc'.key_of_enc.subst fun x hx => hK x (h2t x (by
          rw [hc]; exact Term.occ_app.2 ⟨_, by simp, hx⟩))
      · obtain ⟨y, hy, hyv⟩ := hs2v q hq
        rw [hy, Term.subst_var]; exact hK y hyv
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
      right
      refine ⟨solved_res (fun q hq => ?_) fun q hq => ?_, ?_⟩
      · have hq' : q ∈ post := by simpa using hq
        rw [mem_post hpost hq', Term.subst_var, hσb, Term.subst_var]; exact hz y₂ (by simp)
      · have : q.2 ∈ [y₁, y₂].map Term.var := by rw [← h4]; exact List.mem_map_of_mem hq
        obtain ⟨y, hy', e⟩ := List.mem_map.1 this
        rw [← e, Term.subst_var]; exact hz y hy'
      · show Generated kb.facts (f₁.t.subst σ)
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
    rcases hsh2 with ⟨hc2, _⟩ | ⟨g', ys, hnd, hl, h3, h4⟩
    · have e := hσ.1
      simp only [pairT, Term.subst_app, List.map_cons, List.map_nil, Term.subst_var] at e
      obtain ⟨c₁, c₂, hc⟩ := app2_of_subst hc2.not_var e
      obtain ⟨hv, hσa, hσb⟩ := solve2 hab hσ hc (fun h => ha2 (h2t a h)) (fun h => hb2 (h2t b h))
      have hK : ∀ x, f₂.Vars x → Key (σ x) := fun x hx => by
        obtain ⟨z, hz⟩ := hv x (fun e => ha2 (e ▸ hx)) (fun e => hb2 (e ▸ hx))
        exact Or.inl ⟨z, hz⟩
      have hc' : Ctxt (pairT c₁ c₂) := by unfold pairT; rw [← hc]; exact hc2
      have h1 : Ctxt (c₁.subst σ) := hc'.fst2.subst fun x hx => hK x (h2t x (by
          rw [hc]; exact Term.occ_app.2 ⟨_, by simp, hx⟩))
      have h2 : Ctxt (c₂.subst σ) := hc'.snd_pair.subst fun x hx => hK x (h2t x (by
          rw [hc]; exact Term.occ_app.2 ⟨_, by simp, hx⟩))
      left
      refine .ctx ?_ (key_res (fun q hq => ?_) fun q hq => ?_)
      · rw [hres, hσa, hσb]
        rcases hg with rfl | rfl
        · exact .pair (.enc h1 (Or.inl ⟨c, rfl⟩)) (.enc h2 (Or.inl ⟨c, rfl⟩))
        · exact .pair (.dec h1 (Or.inl ⟨c, rfl⟩)) (.dec h2 (Or.inl ⟨c, rfl⟩))
      · have hq' : q ∈ post := by simpa using hq
        rw [mem_post hpost hq', Term.subst_var, hσc]; exact Or.inl ⟨c, rfl⟩
      · obtain ⟨y, hy, hyv⟩ := hs2v q hq
        rw [hy, Term.subst_var]; exact hK y hyv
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
      right
      refine ⟨solved_res (fun q hq => ?_) fun q hq => ?_, ?_⟩
      · have hq' : q ∈ post := by simpa using hq
        rw [mem_post hpost hq', Term.subst_var, hσc]; exact ⟨c, rfl⟩
      · have : q.2 ∈ [y₁, y₂].map Term.var := by rw [← h4]; exact List.mem_map_of_mem hq
        obtain ⟨y, hy', e⟩ := List.mem_map.1 this
        rw [← e, Term.subst_var]; exact hz y hy'
      · show Generated kb.facts (f₁.t.subst σ)
        obtain ⟨z₁, hz₁⟩ := hz y₁ (by simp)
        obtain ⟨z₂, hz₂⟩ := hz y₂ (by simp)
        rw [hres, hσa, hσb, Term.subst_var, Term.subst_var, hz₁, hz₂]
        have hg' : g = .enc ∨ g = .dec ∨ g = .pair := by rcases hg with h | h <;> simp [h]
        exact gen_app2 hcov (Or.inr (Or.inr rfl))
          (gen_app2 hcov hg' ⟨_, .var _⟩ ⟨_, .var _⟩) (gen_app2 hcov hg' ⟨_, .var _⟩ ⟨_, .var _⟩)



theorem goodH_fSolving {ϕ : Frame Hom} {kb : KB Hom} (hinv : HInv kb.facts)
    (hcov : ∀ f ∈ initFacts sigHom ϕ, Covered kb f)
    {f₁ f₂ : DFact Hom} (h₁ : MemRen f₁ kb.facts) (h₂ : MemRen f₂ kb.facts)
    (hs₂ : f₂.Solved) {pre post : Side Hom} {X : Nat} {u : Tm}
    (hside : f₁.side = pre ++ (X, u) :: post) (huv : ∀ x, u ≠ .var x)
    {σ : Nat → Tm} (hσ : IsMGU σ f₂.t u) (hdisj : ∀ x, f₁.Vars x → ¬ f₂.Vars x) :
    GoodH kb.facts ⟨f₁.R.subst (Term.upd Term.idS X f₂.R), f₁.t.subst σ,
      Side.subst σ (pre ++ post) ++ f₂.side.subst σ⟩ := by
  rcases fres_fSolving hinv hcov h₁ h₂ hs₂ hside huv hσ hdisj with ⟨h1, h2⟩ | h
  · exact Or.inl (.ctx h1 h2)
  · exact Or.inr h

/-! ### The invariant holds on every reachable knowledge base -/

/-- **Shape invariant (Lemma 15).**  Every deduction fact of a knowledge base reachable from
`Init(ϕ)` for `R_hom` has one of the shapes `HShape`. -/
theorem inv_reachH {ch : RecipeChoice Hom} {ϕ : Frame Hom} {kb₀ kb : KB Hom}
    (hinit : Init ch sigHom ϕ kb₀) (hsat : SatStar Rhom ch kb₀ kb) : HInv kb.facts := by
  induction hsat with
  | refl => exact inv_initH hinit
  | tail a hs ih =>
    have hcov := reachable_covered hinit a
    cases hs with
    | narrowing f hf hs C t hft htv l r hlr σ hσ hd hu =>
      exact inv_updateH ih hu (goodH_narrowing ih hf hs hft htv hlr hσ hd)
    | fSolving f₁ f₂ h₁ h₂ hs₂ pre post X u hside _ huv σ hσ hd hu =>
      exact inv_updateH ih hu (goodH_fSolving ih hcov h₁ h₂ hs₂ hside huv hσ hd)
    | unifying => exact ih
    | eSolving => exact ih

/-- The invariant along a run. -/
theorem Run.hinv (ρ : Run Rhom ch sigHom) (i : Nat) : HInv (ρ.s i).facts :=
  inv_reachH ρ.init (ρ.reach i)

end CK.HomT
