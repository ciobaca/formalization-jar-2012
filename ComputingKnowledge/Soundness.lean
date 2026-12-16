import ComputingKnowledge.Procedure

/-!
# Section 4.1 and Appendix A.1 — Soundness

**Definition 6** (a fact holds in `ϕ`).  We use a slight generalisation of the paper's
definition: the substitution `τ` need not be grounding and the recipes may contain
variables (they must be *valid*: no bound names, no parameters outside `dom(ϕ)`).
This makes the invariant closed under all the operations of the procedure, including
the canonical-form rule (2) which leaves recipe variables without side condition
(Example 4), and the redundant case of `⊕`, which creates equational facts with free
variables.  Every fact that holds in our sense holds in the sense of the paper.
-/

namespace CK

variable {F : Type} (R : RewriteSystem F) (ϕ : Frame F)

/-- All values of `ρ` are valid recipes. -/
def ValidSubst (ρ : Nat → Term F) : Prop := ∀ X, ValidRecipe ϕ (ρ X)

/-- `ϕ ⊢ tᵢτ` with recipe `ρ Xᵢ` for every side condition `Xᵢ ▷ tᵢ`. -/
def SideOK (Δ : Side F) (τ ρ : Nat → Term F) : Prop :=
  ∀ p ∈ Δ, RecipeFor R ϕ (ρ p.1) (p.2.subst τ)

/-- **Definition 6** for deduction facts. -/
def DFact.Holds (f : DFact F) : Prop :=
  ∀ τ ρ, ValidSubst ϕ ρ → SideOK R ϕ f.side τ ρ → RecipeFor R ϕ (f.R.subst ρ) (f.t.subst τ)

/-- **Definition 6** for equational facts. -/
def EFact.Holds (e : EFact F) : Prop :=
  ∀ τ ρ, ValidSubst ϕ ρ → SideOK R ϕ e.side τ ρ →
    EqE R (ϕ.apply (e.U.subst ρ)) (ϕ.apply (e.V.subst ρ))

/-- Every fact of the knowledge base holds in `ϕ`. -/
def KB.Holds (kb : KB F) : Prop :=
  (∀ f ∈ kb.facts, f.Holds R ϕ) ∧ ∀ e ∈ kb.eqs, e.Holds R ϕ

variable {R ϕ} {ch : RecipeChoice F}

/-! ### Auxiliary lemmas on substitutions -/

theorem comp_upd_idS (X : Nat) (N : Term F) (ρ : Nat → Term F) :
    Term.comp (Term.upd Term.idS X N) ρ = Term.upd ρ X (N.subst ρ) := by
  funext Y
  by_cases h : Y = X
  · subst h; simp [Term.comp]
  · simp [Term.comp, Term.upd, h, Term.idS]

theorem validSubst_upd {ρ : Nat → Term F} (hρ : ValidSubst ϕ ρ) {X : Nat} {N : Term F}
    (hN : ValidRecipe ϕ N) : ValidSubst ϕ (Term.upd ρ X N) := by
  intro Y; by_cases h : Y = X
  · subst h; simpa using hN
  · rw [Term.upd_other _ _ h]; exact hρ Y

theorem sideOK_append {Δ₁ Δ₂ : Side F} {τ ρ : Nat → Term F} :
    SideOK R ϕ (Δ₁ ++ Δ₂) τ ρ ↔ SideOK R ϕ Δ₁ τ ρ ∧ SideOK R ϕ Δ₂ τ ρ := by
  simp [SideOK, or_imp, forall_and]

theorem sideOK_subst {Δ : Side F} {σ τ ρ : Nat → Term F} :
    SideOK R ϕ (Δ.subst σ) τ ρ ↔ SideOK R ϕ Δ (Term.comp σ τ) ρ := by
  constructor
  · intro h p hp
    have := h (p.1, p.2.subst σ) (List.mem_map_of_mem hp)
    simpa [Term.subst_subst] using this
  · intro h p hp
    simp only [Side.subst, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    simpa [Term.subst_subst] using h q hq

/-- The recipes obtained by instantiating a valid recipe with valid recipes are valid. -/
theorem validSubst_valid {ρ : Nat → Term F} (hρ : ValidSubst ϕ ρ) {M : Term F}
    (hM : ValidRecipe ϕ M) : ValidRecipe ϕ (M.subst ρ) := hM.subst fun x _ => hρ x

theorem validSubst_var : ValidSubst ϕ (Term.var : Nat → Term F) := fun X => ValidRecipe.var ϕ X

/-- `(Mρ)ϕ =_E (Nρ)ϕ` follows from `Mϕ =_E Nϕ`. -/
theorem eqIn_subst {M N : Term F} (h : EqE R (ϕ.apply M) (ϕ.apply N)) (ρ : Nat → Term F) :
    EqE R (ϕ.apply (M.subst ρ)) (ϕ.apply (N.subst ρ)) := by
  rw [ϕ.apply_subst, ϕ.apply_subst]; exact h.subst _

theorem lookup_of_mem {Δ : Side F} (hd : Δ.Distinct) {X : Nat} {t : Term F} (h : (X, t) ∈ Δ) :
    Δ.toSubst X = t := by
  unfold Side.toSubst
  induction Δ with
  | nil => simp at h
  | cons p Δ ih =>
    obtain ⟨Y, u⟩ := p
    simp only [Side.Distinct, List.map_cons, List.nodup_cons, List.mem_map] at hd
    simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · simp [List.lookup]
    · have hne : X ≠ Y := by
        rintro rfl; exact hd.1 ⟨(X, t), h, rfl⟩
      simp only [List.lookup]
      have : (X == Y) = false := by simpa using hne
      rw [this]
      exact ih hd.2 h

theorem toSubst_valid {Δ : Side F} (hs : Δ.Solved) : ValidSubst ϕ Δ.toSubst := by
  intro X
  unfold Side.toSubst
  split
  · rename_i t ht
    have : (X, t) ∈ Δ := by
      clear hs
      induction Δ with
      | nil => simp [List.lookup] at ht
      | cons p Δ ih =>
        obtain ⟨Y, u⟩ := p
        simp only [List.lookup] at ht
        split at ht
        · simp at ht; rename_i h; simp at h; subst h ht; simp
        · exact List.mem_cons_of_mem _ (ih ht)
    obtain ⟨x, hx⟩ := hs _ this
    simp at hx; subst hx; exact ValidRecipe.var ϕ x
  · exact ValidRecipe.var ϕ X

/-- A solved fact with distinct recipe variables `Xᵢ ▷ xᵢ` can be instantiated with
`ρ = {Xᵢ ↦ xᵢ}` and the identity `τ`. -/
theorem sideOK_toSubst {Δ : Side F} (hs : Δ.Solved) (hd : Δ.Distinct) :
    SideOK R ϕ Δ Term.idS Δ.toSubst := by
  intro p hp
  obtain ⟨x, hx⟩ := hs p hp
  obtain ⟨X, t⟩ := p
  simp at hx; subst hx
  rw [lookup_of_mem hd hp]
  simpa [Term.idS] using RecipeFor.var (R := R) ϕ x

/-! ### Generation is sound -/

/-- If all the facts of `Fs` hold in `ϕ`, every generated term has a valid recipe
(this is the core of Lemma 2, item 1). -/
theorem gen_sound {Fs : List (DFact F)} (hF : ∀ f ∈ Fs, f.Holds R ϕ) {M t : Term F}
    (h : Gen Fs M t) : RecipeFor R ϕ M t := by
  induction h with
  | var x => exact RecipeFor.var ϕ x
  | fact f hf hs σ ρ gu hρ hgen ihρ ih =>
    apply hF f hf σ ρ
    · intro X
      by_cases hX : ∃ p ∈ f.side, p.1 = X
      · obtain ⟨p, hp, rfl⟩ := hX; exact (ih p hp).1
      · exact (ihρ X (fun p hp h => hX ⟨p, hp, h⟩)).1
    · exact ih

/-- Every consequence of solved equational facts that hold as open equations is a true
equation in the frame (core of Lemma 2, item 2).  Note that this does not even require
`fn(M, N) ∩ bn(ϕ) = ∅`. -/
theorem eqCons_sound {Es : List (EFact F)}
    (hE : ∀ e ∈ Es, e.Solved → e.side.Distinct →
      EqE R (ϕ.apply (e.U.subst e.side.toSubst)) (ϕ.apply (e.V.subst e.side.toSubst)))
    {M N : Term F} (h : EqCons Es M N) : EqE R (ϕ.apply M) (ϕ.apply N) := by
  induction h with
  | inst e he hs hd θ => exact eqIn_subst (hE e he hs hd) θ
  | refl => exact .refl _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cong C _ ih => rw [ϕ.apply_fill, ϕ.apply_fill]; exact ih.fill _

theorem EFact.Holds.open {e : EFact F} (h : e.Holds R ϕ) (hs : e.Solved) (hd : e.side.Distinct) :
    EqE R (ϕ.apply (e.U.subst e.side.toSubst)) (ϕ.apply (e.V.subst e.side.toSubst)) :=
  h Term.idS _ (toSubst_valid hs) (sideOK_toSubst hs hd)

/-! ### Renaming preserves validity of facts -/

theorem DFact.Holds.rename {f : DFact F} (h : f.Holds R ϕ) (π : Nat → Nat) :
    (f.rename π).Holds R ϕ := by
  intro τ ρ hρ hside
  simp only [DFact.rename, Term.subst_subst]
  apply h (Term.comp (Term.ren π) τ) (Term.comp (Term.ren π) ρ)
  · intro X; simpa [Term.comp, Term.ren] using hρ (π X)
  · intro p hp
    have := hside (π p.1, p.2.subst (Term.ren π)) (List.mem_map_of_mem hp)
    simpa [Term.comp, Term.ren, Term.subst_subst] using this

theorem EFact.Holds.rename {e : EFact F} (h : e.Holds R ϕ) (π : Nat → Nat) :
    (e.rename π).Holds R ϕ := by
  intro τ ρ hρ hside
  simp only [EFact.rename, Term.subst_subst]
  apply h (Term.comp (Term.ren π) τ) (Term.comp (Term.ren π) ρ)
  · intro X; simpa [Term.comp, Term.ren] using hρ (π X)
  · intro p hp
    have := hside (π p.1, p.2.subst (Term.ren π)) (List.mem_map_of_mem hp)
    simpa [Term.comp, Term.ren, Term.subst_subst] using this

/-! ### Canonical forms preserve validity -/

theorem CanonStep.holds {f g : DFact F} (hstep : CanonStep f g) (h : f.Holds R ϕ) :
    g.Holds R ϕ := by
  cases hstep with
  | merge R' t pre post Xi Xj x hs hj hfresh =>
    intro τ ρ hρ hside
    simp only [Term.subst_subst, comp_upd_idS]
    apply h τ _ (validSubst_upd hρ (by simpa using hρ Xj))
    intro p hp
    simp only [List.mem_append, List.mem_cons] at hp
    rcases hp with hp | rfl | hp
    · rw [Term.upd_other _ _ (hfresh p (by simp [hp]))]; exact hside p (by simp [hp])
    · simpa using hside _ hj
    · rw [Term.upd_other _ _ (hfresh p (by simp [hp]))]; exact hside p (by simp [hp])
  | drop R' t pre post Xi x hs ht hother =>
    intro τ ρ hρ hside
    have key : ∀ u : Term F, ¬ u.vars x → u.subst (Term.upd τ x (ϕ.apply (ρ Xi))) = u.subst τ := by
      intro u hu
      apply Term.subst_congr
      intro y hy
      have : y ≠ x := by rintro rfl; exact hu hy
      exact Term.upd_other _ _ this
    have := h (Term.upd τ x (ϕ.apply (ρ Xi))) ρ hρ (by
      intro p hp
      simp only [List.mem_append, List.mem_cons] at hp
      rcases hp with hp | rfl | hp
      · rw [key _ (hother p (by simp [hp]))]; exact hside p (by simp [hp])
      · exact ⟨hρ Xi, by simpa using EqE.refl R _⟩
      · rw [key _ (hother p (by simp [hp]))]; exact hside p (by simp [hp]))
    rwa [key _ ht] at this

theorem IsCanonical.holds {f g : DFact F} (hc : IsCanonical f g) (h : f.Holds R ϕ) :
    g.Holds R ϕ := by
  have hstar := hc.1
  clear hc
  induction hstar with
  | refl => exact h
  | tail _ hs ih => exact hs.holds ih

/-! ### Lemma 7 -/

/-- **Lemma 7**: updating a knowledge base whose facts hold by a fact that holds yields a
knowledge base whose facts hold. -/
theorem Update.holds {kb kb' : KB F} {f : DFact F} (hu : Update ch kb f kb')
    (hkb : kb.Holds R ϕ) (hf : f.Holds R ϕ) : kb'.Holds R ϕ := by
  cases hu with
  | useful hs hng f' hc =>
    refine ⟨?_, hkb.2⟩
    intro g hg
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact hc.holds hf
    · exact hkb.1 g hg
  | redundant hs hd hg =>
    refine ⟨hkb.1, ?_⟩
    intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · intro τ ρ _ _
      apply eqIn_subst
      have h1 := (gen_sound hkb.1 hg).2
      have h2 := (hf Term.idS f.side.toSubst (toSubst_valid hs) (sideOK_toSubst hs hd)).2
      rw [Term.subst_id] at h2
      exact h1.trans h2.symm
    · exact hkb.2 e he
  | unsolved hs =>
    refine ⟨?_, hkb.2⟩
    intro g hg
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact hf
    · exact hkb.1 g hg

theorem UpdateAll.holds {kb kb' : KB F} {fs : List (DFact F)} (hu : UpdateAll ch kb fs kb')
    (hkb : kb.Holds R ϕ) (hfs : ∀ f ∈ fs, f.Holds R ϕ) : kb'.Holds R ϕ := by
  induction hu with
  | nil => exact hkb
  | cons h _ ih =>
    exact ih (h.holds hkb (hfs _ (by simp))) (fun f hf => hfs f (by simp [hf]))

/-! ### The initial facts hold -/

theorem symFact_holds (f : F) (k : Nat) : (symFact f k).Holds R ϕ := by
  intro τ ρ hρ hside
  have hi : ∀ i ∈ List.range k, RecipeFor R ϕ (ρ (2 * i)) (τ (2 * i + 1)) := by
    intro i hi
    have := hside (2 * i, .var (2 * i + 1)) (by simp [symFact]; exact ⟨i, by simpa using hi, rfl⟩)
    simpa using this
  simp only [symFact, Term.subst_app, List.map_map]
  have hv : ValidRecipe ϕ (Term.app f ((List.range k).map fun i => ρ (2 * i))) := by
    constructor
    · intro n hn
      simp only [Term.names, Term.occ_app, List.mem_map] at hn
      obtain ⟨_, ⟨i, _, rfl⟩, hn⟩ := hn
      exact (hρ (2 * i)).1 n hn
    · intro w hw
      simp only [Term.params, Term.occ_app, List.mem_map] at hw
      obtain ⟨_, ⟨i, _, rfl⟩, hw⟩ := hw
      exact (hρ (2 * i)).2 w hw
  refine ⟨by simpa [Function.comp_def] using hv, ?_⟩
  rw [ϕ.apply_app, List.map_map]
  exact EqE.app f _ _ fun i hi' => by simpa [Function.comp] using (hi i hi').2

theorem initFacts_hold (sig : Signature F) : ∀ f ∈ initFacts sig ϕ, f.Holds R ϕ := by
  intro f hf
  simp only [initFacts, List.mem_append, List.mem_map] at hf
  rcases hf with (⟨w, hw, rfl⟩ | ⟨n, hn, rfl⟩) | ⟨g, _, rfl⟩
  · intro τ ρ _ _
    simp only [Term.subst_param, Term.subst_ground (ϕ.ground w)]
    refine ⟨⟨?_, ?_⟩, by simpa using EqE.refl R _⟩
    · intro n h; simp [Term.names] at h
    · intro v h; simp [Term.params] at h; subst h; exact hw
  · intro τ ρ _ _
    simp only [Term.subst_name]
    refine ⟨⟨?_, ?_⟩, by simpa using EqE.refl R _⟩
    · intro m h; simp [Term.names] at h; subst h
      simp only [Frame.freeNames, List.mem_filter] at hn
      simpa using hn.2
    · intro v h; simp [Term.params] at h
  · exact symFact_holds g _

/-! ### The saturation rules preserve validity -/

theorem MemRen.holds {kb : KB F} (hkb : kb.Holds R ϕ) {f : DFact F} (h : MemRen f kb.facts) :
    f.Holds R ϕ := by
  obtain ⟨g, hg, π, _, rfl⟩ := h
  exact (hkb.1 g hg).rename π

theorem EMemRen.holds {kb : KB F} (hkb : kb.Holds R ϕ) {e : EFact F} (h : EMemRen e kb.eqs) :
    e.Holds R ϕ := by
  obtain ⟨g, hg, π, _, rfl⟩ := h
  exact (hkb.2 g hg).rename π

theorem SatStep.holds {kb kb' : KB F} (hstep : SatStep R ch kb kb') (hkb : kb.Holds R ϕ) :
    kb'.Holds R ϕ := by
  cases hstep with
  | narrowing f hf hs C t hft htv l r hlr σ hσ hdisj hu =>
    apply hu.holds hkb
    intro τ ρ hρ hside
    have h := MemRen.holds hkb hf (Term.comp σ τ) ρ hρ (sideOK_subst.1 hside)
    apply h.trans
    show EqE R (f.t.subst (Term.comp σ τ)) (((C.fill r).subst σ).subst τ)
    have hl : t.subst (Term.comp σ τ) = l.subst (Term.comp σ τ) := by
      rw [← Term.subst_subst, ← Term.subst_subst, hσ.1]
    rw [hft, Term.subst_subst, Ctx.subst_fill, Ctx.subst_fill, hl]
    exact .base (.mk _ _ _ _ hlr)
  | fSolving f₁ f₂ h₁ h₂ hs₂ pre post X u hside hX huv σ hσ hdisj hu =>
    apply hu.holds hkb
    intro τ ρ hρ hsd
    obtain ⟨hsd1, hsd2⟩ := sideOK_append.1 hsd
    have hN := MemRen.holds hkb h₂ (Term.comp σ τ) ρ hρ (sideOK_subst.1 hsd2)
    simp only [Term.subst_subst, comp_upd_idS]
    apply MemRen.holds hkb h₁ (Term.comp σ τ) _ (validSubst_upd hρ hN.1)
    rw [hside]
    intro p hp
    simp only [List.mem_append, List.mem_cons] at hp
    have hother : ∀ p ∈ pre ++ post,
        RecipeFor R ϕ (Term.upd ρ X (f₂.R.subst ρ) p.1) (p.2.subst (Term.comp σ τ)) := by
      intro p hp
      rw [Term.upd_other _ _ (hX p hp)]
      exact sideOK_subst.1 hsd1 p hp
    rcases hp with hp | rfl | hp
    · exact hother p (by simp [hp])
    · simp only [Term.upd_same]
      rw [← Term.subst_subst, ← hσ.1, Term.subst_subst]
      exact hN
    · exact hother p (by simp [hp])
  | unifying f₁ f₂ h₁ h₂ hs₁ hs₂ σ hσ hdisj =>
    refine ⟨hkb.1, ?_⟩
    intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · intro τ ρ hρ hsd
      obtain ⟨hsd1, hsd2⟩ := sideOK_append.1 hsd
      have hM := MemRen.holds hkb h₁ (Term.comp σ τ) ρ hρ (sideOK_subst.1 hsd1)
      have hN := MemRen.holds hkb h₂ (Term.comp σ τ) ρ hρ (sideOK_subst.1 hsd2)
      have heq : f₂.t.subst (Term.comp σ τ) = f₁.t.subst (Term.comp σ τ) := by
        rw [← Term.subst_subst, ← Term.subst_subst, hσ.1]
      show EqE R (ϕ.apply (f₁.R.subst ρ)) (ϕ.apply (f₂.R.subst ρ))
      rw [heq] at hN
      exact hM.2.trans hN.2.symm
    · exact hkb.2 e he
  | eSolving e f he hf hs pre post Y s hside hY hsv σ hσ hdisj =>
    refine ⟨hkb.1, ?_⟩
    intro e' he'
    simp only [List.mem_cons] at he'
    rcases he' with rfl | he'
    · intro τ ρ hρ hsd
      obtain ⟨hsd1, hsd2⟩ := sideOK_append.1 hsd
      have hN := MemRen.holds hkb hf (Term.comp σ τ) ρ hρ (sideOK_subst.1 hsd2)
      simp only [Term.subst_subst, comp_upd_idS]
      apply EMemRen.holds hkb he (Term.comp σ τ) _ (validSubst_upd hρ hN.1)
      rw [hside]
      intro p hp
      simp only [List.mem_append, List.mem_cons] at hp
      have hother : ∀ p ∈ pre ++ post,
          RecipeFor R ϕ (Term.upd ρ Y (f.R.subst ρ) p.1) (p.2.subst (Term.comp σ τ)) := by
        intro p hp
        rw [Term.upd_other _ _ (hY p hp)]
        exact sideOK_subst.1 hsd1 p hp
      rcases hp with hp | rfl | hp
      · exact hother p (by simp [hp])
      · simp only [Term.upd_same]
        rw [← Term.subst_subst, hσ.1, Term.subst_subst]
        exact hN
      · exact hother p (by simp [hp])
    · exact hkb.2 e' he'

/-! ### Lemma 1 and Lemma 2 -/

/-- **Lemma 1**: if `Init(ϕ) =⇒* (F, E)` then every fact of `F ∪ E` holds in `ϕ`. -/
theorem lemma1 {sig : Signature F} {kb₀ kb : KB F} (hinit : Init ch sig ϕ kb₀)
    (hsat : SatStar R ch kb₀ kb) : kb.Holds R ϕ := by
  have h0 : kb₀.Holds R ϕ :=
    hinit.holds ⟨by simp, by simp⟩ (initFacts_hold sig)
  induction hsat with
  | refl => exact h0
  | tail _ hs ih => exact hs.holds ih

/-- The facts `[n ▷ n]` added for public names hold. -/
theorem plusNames_holds {Fs : List (DFact F)} (hF : ∀ f ∈ Fs, f.Holds R ϕ) (t : Term F) :
    ∀ f ∈ plusNames ϕ t Fs, f.Holds R ϕ := by
  intro f hf
  simp only [plusNames, List.mem_append, List.mem_map, List.mem_filter] at hf
  rcases hf with hf | ⟨n, ⟨_, hn⟩, rfl⟩
  · exact hF f hf
  · intro τ ρ _ _
    simp only [Term.subst_name]
    refine ⟨⟨?_, ?_⟩, by simpa using EqE.refl R _⟩
    · intro m h; simp [Term.names] at h; subst h; simpa using hn
    · intro v h; simp [Term.params] at h

/-- **Lemma 2** (soundness). -/
theorem lemma2 {sig : Signature F} {kb₀ kb : KB F} (hinit : Init ch sig ϕ kb₀)
    (hsat : SatStar R ch kb₀ kb) (t : Term F) :
    (∀ M, Gen (plusNames ϕ t kb.facts) M t → EqE R (ϕ.apply M) t) ∧
    (∀ M N, EqCons kb.eqs M N → EqE R (ϕ.apply M) (ϕ.apply N)) := by
  have hkb := lemma1 hinit hsat
  refine ⟨fun M hM => (gen_sound (plusNames_holds hkb.1 t) hM).2, fun M N h => ?_⟩
  exact eqCons_sound (fun e he hs hd => (hkb.2 e he).open hs hd) h

/-- Generated recipes are valid recipes (used to turn them into ground recipes). -/
theorem gen_recipeFor {sig : Signature F} {kb₀ kb : KB F} (hinit : Init ch sig ϕ kb₀)
    (hsat : SatStar R ch kb₀ kb) (t : Term F) {M u : Term F}
    (h : Gen (plusNames ϕ t kb.facts) M u) : RecipeFor R ϕ M u :=
  gen_sound (plusNames_holds (lemma1 hinit hsat).1 t) h

end CK
