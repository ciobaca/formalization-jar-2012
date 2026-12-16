import ComputingKnowledge.Equation

/-!
# Lemma 4 and Proposition 2 (completeness for reduction)

Proofs following Appendix A.2 of the paper.  We first prove the remaining condition of
Definition 3, `var(t) ⊆ var(t₁, …, tₙ)`, as an invariant of reachable knowledge bases, then
a generalisation of Lemma 9, Lemma 4 (by induction on `Σ |tᵢσ|`, firing F-Solving) and
Proposition 2 (by induction on `|t|`, firing Narrowing).
-/

namespace CK

variable {F : Type}

open Classical

/-- The implementation's choice of recipes is correct: it returns a generation recipe
whenever there is one. -/
def ChoiceOK (ch : RecipeChoice F) : Prop :=
  ∀ Fs (f : DFact F), Generated Fs f.t → Gen Fs (ch Fs f) f.t

/-- `(F, E) ⊕ f = (F, E)` (up to renaming). -/
def UpdateFixes (ch : RecipeChoice F) (kb : KB F) (f : DFact F) : Prop :=
  ∀ kb', Update ch kb f kb' → KB.Subsumed kb' kb

/-! ### The invariant `var(t) ⊆ var(t₁, …, tₙ)` -/

/-- Definition 3: every variable of `t` occurs in some `tᵢ`. -/
def DFact.VarsOK (f : DFact F) : Prop := ∀ x, f.t.vars x → ∃ p ∈ f.side, p.2.vars x

def KB.VarsOK (kb : KB F) : Prop := ∀ f ∈ kb.facts, f.VarsOK

theorem vars_side_subst {u : Term F} {Δ : Side F} (h : ∀ y, u.vars y → ∃ p ∈ Δ, p.2.vars y)
    {σ : Nat → Term F} {z : Nat} (hz : (u.subst σ).vars z) : ∃ p ∈ Δ.subst σ, p.2.vars z := by
  obtain ⟨b, hb, hzb⟩ := Term.occ_bind.1 hz
  cases b with
  | name n => simp at hzb
  | param w => simp at hzb
  | var y =>
    obtain ⟨p, hp, hpy⟩ := h y hb
    exact ⟨_, Side.mem_subst_of hp, Term.occ_bind.2 ⟨.var y, hpy, hzb⟩⟩

theorem DFact.varsOK_rename {f : DFact F} (h : f.VarsOK) (π : Nat → Nat) :
    (f.rename π).VarsOK := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := vars_ren hz
  obtain ⟨p, hp, hpy⟩ := h y hy
  exact ⟨_, Side.mem_rename_iff.2 ⟨p, hp, rfl⟩, vars_ren_of hpy⟩

theorem CanonStep.varsOK {f g : DFact F} (h : CanonStep f g) (hf : f.VarsOK) : g.VarsOK := by
  cases h with
  | merge R t pre post Xi Xj x hs hj hfresh =>
    intro z hz
    obtain ⟨p, hp, hpz⟩ := hf z hz
    rcases mem_remove_or hp with rfl | hp
    · exact ⟨_, hj, hpz⟩
    · exact ⟨p, hp, hpz⟩
  | drop R t pre post Xi x hs ht hother =>
    intro z hz
    obtain ⟨p, hp, hpz⟩ := hf z hz
    rcases mem_remove_or hp with rfl | hp
    · have hzx : z = x := by simpa [Term.vars] using hpz
      rw [hzx] at hz; exact absurd hz ht
    · exact ⟨p, hp, hpz⟩

theorem Update.varsOK {ch : RecipeChoice F} {kb kb' : KB F} {f : DFact F}
    (hu : Update ch kb f kb') (hkb : kb.VarsOK) (hf : f.VarsOK) : kb'.VarsOK := by
  cases hu with
  | useful hs hng f' hc =>
    have hf' : f'.VarsOK := by
      have hstar := hc.1
      clear hc
      induction hstar with
      | refl => exact hf
      | tail _ h ih => exact h.varsOK ih
    intro g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact hf'
    · exact hkb g hg
  | redundant => exact hkb
  | unsolved hs =>
    intro g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact hf
    · exact hkb g hg

theorem UpdateAll.varsOK {ch : RecipeChoice F} {kb kb' : KB F} {fs : List (DFact F)}
    (hu : UpdateAll ch kb fs kb') (hkb : kb.VarsOK) (hfs : ∀ f ∈ fs, f.VarsOK) :
    kb'.VarsOK := by
  induction hu with
  | nil => exact hkb
  | cons h _ ih =>
    exact ih (h.varsOK hkb (hfs _ (by simp))) (fun f hf => hfs f (by simp [hf]))

theorem MemRen.varsOK {kb : KB F} (hkb : kb.VarsOK) {f : DFact F} (h : MemRen f kb.facts) :
    f.VarsOK := by
  obtain ⟨g, hg, π, _, rfl⟩ := h
  exact DFact.varsOK_rename (hkb g hg) π

/-- The fact produced by Narrowing satisfies `var(t) ⊆ var(t₁, …, tₙ)`. -/
theorem narrowing_fact_varsOK {R : RewriteSystem F} {f : DFact F} (hfv : f.VarsOK)
    {C : Ctx F} {t l r : Term F} (hft : f.t = C.fill t) (hlr : (l, r) ∈ R.rules)
    {σ : Nat → Term F} (hσ : IsMGU σ l t) :
    (⟨f.R, (C.fill r).subst σ, f.side.subst σ⟩ : DFact F).VarsOK := by
  intro z hz
  obtain ⟨b, hb, hzb⟩ := Term.occ_bind.1 hz
  cases b with
  | name n => simp at hzb
  | param w => simp at hzb
  | var y =>
    have hft' : ∀ y, t.vars y → f.t.vars y := fun y h => by rw [hft]; exact Ctx.fill_occ h
    rcases vars_fill (u' := t) hb with h | h
    · rw [← hft] at h
      obtain ⟨p, hp, hpy⟩ := hfv y h
      exact ⟨_, Side.mem_subst_of hp, Term.occ_bind.2 ⟨.var y, hpy, hzb⟩⟩
    · have hl : l.vars y := R.varsRhs _ hlr y h
      have hz' : (t.subst σ).vars z := by
        rw [← hσ.1]; exact Term.occ_bind.2 ⟨.var y, hl, hzb⟩
      exact vars_side_subst (fun y hy => hfv y (hft' y hy)) hz'

/-- The fact produced by F-Solving satisfies `var(t) ⊆ var(t₁, …, tₙ)`. -/
theorem fSolving_fact_varsOK {f₁ f₂ : DFact F} (hv₁ : f₁.VarsOK) (hv₂ : f₂.VarsOK)
    {pre post : Side F} {X : Nat} {u : Term F} (hside : f₁.side = pre ++ (X, u) :: post)
    {σ : Nat → Term F} (hσ : IsMGU σ f₂.t u) :
    (⟨f₁.R.subst (Term.upd Term.idS X f₂.R), f₁.t.subst σ,
        Side.subst σ (pre ++ post) ++ f₂.side.subst σ⟩ : DFact F).VarsOK := by
  intro z hz
  obtain ⟨b, hb, hzb⟩ := Term.occ_bind.1 hz
  cases b with
  | name n => simp at hzb
  | param w => simp at hzb
  | var y =>
    obtain ⟨p, hp, hpy⟩ := hv₁ y hb
    rw [hside] at hp
    rcases mem_remove_or hp with rfl | hp
    · have hz' : (f₂.t.subst σ).vars z := by
        rw [hσ.1]; exact Term.occ_bind.2 ⟨.var y, hpy, hzb⟩
      obtain ⟨q, hq, hqz⟩ := vars_side_subst hv₂ hz'
      exact ⟨q, List.mem_append_right _ hq, hqz⟩
    · exact ⟨_, List.mem_append_left _ (Side.mem_subst_of hp),
        Term.occ_bind.2 ⟨.var y, hpy, hzb⟩⟩

theorem gSolving_fact_varsOK {f₁ : DFact F} (hv₁ : f₁.VarsOK) {pre post : Side F} {X : Nat}
    {u N : Term F} (hside : f₁.side = pre ++ (X, u) :: post) (hug : u.Ground) :
    (⟨f₁.R.subst (Term.upd Term.idS X N), f₁.t, pre ++ post⟩ : DFact F).VarsOK := by
  intro z hz
  obtain ⟨p, hp, hzp⟩ := hv₁ z hz
  rw [hside] at hp
  rcases mem_remove_or hp with rfl | hp
  · exact absurd hzp (Term.ground_noVars hug z)
  · exact ⟨p, hp, hzp⟩

theorem SatStep.varsOK {R : RewriteSystem F} {ch : RecipeChoice F} {kb kb' : KB F}
    (hstep : SatStep R ch kb kb') (hkb : kb.VarsOK) : kb'.VarsOK := by
  cases hstep with
  | narrowing f hf hs C t hft htv l r hlr σ hσ hdisj hu =>
    exact hu.varsOK hkb (narrowing_fact_varsOK (MemRen.varsOK hkb hf) hft hlr hσ)
  | fSolving f₁ f₂ h₁ h₂ hs₂ pre post X u hside hX huv σ hσ hdisj hu =>
    exact hu.varsOK hkb
      (fSolving_fact_varsOK (MemRen.varsOK hkb h₁) (MemRen.varsOK hkb h₂) hside hσ)
  | unifying => exact hkb
  | eSolving => exact hkb

theorem symFact_varsOK (f : F) (k : Nat) : (symFact f k).VarsOK := by
  intro z hz
  simp only [symFact, Term.vars, Term.occ_app, List.mem_map] at hz
  obtain ⟨_, ⟨i, hi, rfl⟩, h⟩ := hz
  exact ⟨(2 * i, .var (2 * i + 1)), List.mem_map.2 ⟨i, hi, rfl⟩, h⟩

/-- Reachable knowledge bases satisfy `var(t) ⊆ var(t₁, …, tₙ)`. -/
theorem reachable_varsOK {R : RewriteSystem F} {ch : RecipeChoice F} {sig : Signature F}
    {ϕ : Frame F} {kb₀ kb : KB F} (hinit : Init ch sig ϕ kb₀) (hsat : SatStar R ch kb₀ kb) :
    kb.VarsOK := by
  have h0 : kb₀.VarsOK := UpdateAll.varsOK hinit (fun _ h => by simp at h) (by
    intro f hf
    simp only [initFacts, List.mem_append, List.mem_map] at hf
    rcases hf with (⟨w, _, rfl⟩ | ⟨n, _, rfl⟩) | ⟨g, _, rfl⟩
    · intro z h; obtain ⟨n, hn⟩ := ϕ.ground w _ h; cases hn
    · intro z h; simp [Term.vars] at h
    · exact symFact_varsOK g _)
  induction hsat with
  | refl => exact h0
  | tail _ hs ih => exact hs.varsOK ih

/-! ### Rewriting -/

section Rewriting

variable {R : RewriteSystem F}

theorem Star.fill' (C : Ctx F) {a b : Term F} (h : Star (Step R) a b) :
    Star (Step R) (C.fill a) (C.fill b) := by
  induction h with
  | refl => exact .refl _
  | tail _ h ih => exact .tail ih (h.fill C)

theorem Plus.fill' (C : Ctx F) {a b : Term F} (h : Plus (Step R) a b) :
    Plus (Step R) (C.fill a) (C.fill b) := by
  induction h with
  | single h => exact .single (h.fill C)
  | tail _ h ih => exact .tail ih (h.fill C)

theorem plus_of_star_step {α : Type} {r : α → α → Prop} {a b c : α} (h1 : Star r a b)
    (h2 : r b c) : Plus r a c := by
  induction h1 generalizing c with
  | refl => exact .single h2
  | tail _ h ih => exact .tail (ih h) h2

theorem Star.plus_trans {α : Type} {r : α → α → Prop} {a b c : α} (h1 : Star r a b)
    (h2 : Plus r b c) : Plus r a c := by
  induction h2 with
  | single h => exact plus_of_star_step h1 h
  | tail _ h ih => exact .tail ih h

theorem Plus.trans_star {α : Type} {r : α → α → Prop} {a b c : α} (h1 : Plus r a b)
    (h2 : Star r b c) : Plus r a c := by
  induction h2 with
  | refl => exact h1
  | tail _ h ih => exact .tail ih h

theorem star_args (f : F) (g h : Term F → Term F) :
    ∀ (us pre post : List (Term F)), (∀ u ∈ us, Star (Step R) (g u) (h u)) →
      Star (Step R) (.app f (pre ++ us.map g ++ post)) (.app f (pre ++ us.map h ++ post))
  | [], pre, post, _ => by simp only [List.map_nil, List.append_nil]; exact .refl _
  | u :: us, pre, post, hu => by
    have h1 := Star.fill' (R := R) (Ctx.app f pre .hole (us.map g ++ post))
      (hu u (List.mem_cons_self ..))
    have h2 := star_args f g h us (pre ++ [h u]) post
      (fun v hv => hu v (List.mem_cons_of_mem _ hv))
    simp only [Ctx.fill, List.append_assoc, List.singleton_append, List.map_cons,
      List.cons_append] at h1 h2 ⊢
    exact h1.trans h2

theorem star_subst {σ σ' : Nat → Term F} (u : Term F)
    (h : ∀ x, u.vars x → Star (Step R) (σ x) (σ' x)) : Star (Step R) (u.subst σ) (u.subst σ') := by
  induction u using Term.ind with
  | ha a =>
    cases a with
    | var x => simpa using h x (by simp [Term.vars])
    | name n => simp only [Term.subst_name]; exact .refl _
    | param w => simp only [Term.subst_param]; exact .refl _
  | happ f ts ih =>
    simp only [Term.subst_app]
    have := star_args (R := R) f (Term.subst σ) (Term.subst σ') ts [] []
      (fun v hv => ih v hv fun x hx => h x (Term.occ_app.2 ⟨v, hv, hx⟩))
    simpa using this

/-- Rewriting a variable of `u` (at all its occurrences) rewrites `u`. -/
theorem plus_subst {σ σ' : Nat → Term F} (u : Term F)
    (h : ∀ x, u.vars x → Star (Step R) (σ x) (σ' x)) {x : Nat} (hx : u.vars x)
    (hp : Plus (Step R) (σ x) (σ' x)) : Plus (Step R) (u.subst σ) (u.subst σ') := by
  induction u using Term.ind with
  | ha a =>
    cases a with
    | var y =>
      have hxy : x = y := by simpa [Term.vars] using hx
      subst hxy; simpa using hp
    | name n => simp [Term.vars] at hx
    | param w => simp [Term.vars] at hx
  | happ f ts ih =>
    obtain ⟨v, hv, hxv⟩ := Term.occ_app.1 hx
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hv
    have hA : ∀ w ∈ A, ∀ y, w.vars y → Star (Step R) (σ y) (σ' y) :=
      fun w hw y hy => h y (Term.occ_app.2 ⟨w, by simp [hw], hy⟩)
    have hB : ∀ w ∈ B, ∀ y, w.vars y → Star (Step R) (σ y) (σ' y) :=
      fun w hw y hy => h y (Term.occ_app.2 ⟨w, by simp [hw], hy⟩)
    have s1 := star_args (R := R) f (Term.subst σ) (Term.subst σ') A []
      (v.subst σ :: B.map (Term.subst σ)) (fun w hw => star_subst w (hA w hw))
    have p2 := Plus.fill' (R := R) (Ctx.app f (A.map (Term.subst σ')) .hole
      (B.map (Term.subst σ))) (ih v (by simp)
        (fun y hy => h y (Term.occ_app.2 ⟨v, by simp, hy⟩)) hxv)
    have s3 := star_args (R := R) f (Term.subst σ) (Term.subst σ') B
      (A.map (Term.subst σ') ++ [v.subst σ']) [] (fun w hw => star_subst w (hB w hw))
    simp only [Term.subst_app, List.map_append, List.map_cons, Ctx.fill, List.nil_append,
      List.append_nil, List.append_assoc, List.singleton_append, List.cons_append] at s1 p2 s3 ⊢
    exact (s1.plus_trans p2).trans_star s3

/-- If `uσ` contains a redex and `σ` maps the variables of `u` to normal forms, then the
redex is an instance of a non-variable subterm of `u`. -/
theorem redex_decomp {l r : Term F} (hlr : (l, r) ∈ R.rules) {τ σ : Nat → Term F} :
    ∀ (D : Ctx F) (u : Term F), u.subst σ = D.fill (l.subst τ) →
      (∀ y, u.vars y → NormalForm R (σ y)) →
      ∃ (C : Ctx F) (u' : Term F), u = C.fill u' ∧ (∀ y, u' ≠ .var y) ∧
        u'.subst σ = l.subst τ := by
  intro D
  induction D with
  | hole =>
    intro u hu hnf
    by_cases hv : ∃ y, u = .var y
    · obtain ⟨y, rfl⟩ := hv
      exfalso
      rw [Term.subst_var] at hu
      apply hnf y (by simp [Term.vars]) (r.subst τ)
      rw [hu]; exact Step.mk .hole l r τ hlr
    · exact ⟨.hole, u, rfl, fun y h => hv ⟨y, h⟩, hu⟩
  | app f pre D post ih =>
    intro u hu hnf
    cases u with
    | atom a =>
      cases a with
      | var y =>
        exfalso
        rw [Term.subst_var] at hu
        apply hnf y (by simp [Term.vars]) ((Ctx.app f pre D post).fill (r.subst τ))
        rw [hu]; exact Step.mk _ l r τ hlr
      | name n => simp [Ctx.fill] at hu
      | param w => simp [Ctx.fill] at hu
    | app g us =>
      simp only [Term.subst_app, Ctx.fill, Term.app.injEq] at hu
      obtain ⟨_, hus⟩ := hu
      obtain ⟨A, B, rfl, _, hB⟩ := List.map_eq_append_iff.1 hus
      obtain ⟨w, B', rfl, hw, _⟩ := List.map_eq_cons_iff.1 hB
      obtain ⟨C, u', hwC, hu', hσ⟩ :=
        ih w hw (fun y hy => hnf y (Term.occ_app.2 ⟨w, by simp, hy⟩))
      refine ⟨.app g A C B', u', ?_, hu', hσ⟩
      simp [Ctx.fill, hwC]

/-- With a terminating rewrite system, variables are in normal form (no rule has a variable
as left-hand side). -/
theorem nf_var (hterm : Terminating R) (y : Nat) : NormalForm R (.var y) := by
  intro v hv
  have key : ∀ T, Step R T v → T = .var y → ∃ x r, (Term.var x, r) ∈ R.rules := by
    intro T h e
    cases h with
    | mk C l r τ hlr =>
      cases C with
      | hole =>
        simp only [Ctx.fill] at e
        by_cases hl : ∃ x, l = .var x
        · obtain ⟨x, rfl⟩ := hl; exact ⟨x, r, hlr⟩
        · exact absurd e (subst_not_var (fun x h => hl ⟨x, h⟩) τ y)
      | app f pre D post => simp [Ctx.fill] at e
  obtain ⟨x, r, hr⟩ := key _ hv rfl
  have step : ∀ u, Step R u (r.subst fun _ => u) := by
    intro u
    have := Step.mk (R := R) .hole (.var x) r (fun _ => u) hr
    simpa [Ctx.fill] using this
  have : ∀ u, ¬ Acc (fun b a => Step R a b) u := by
    intro u h
    induction h with
    | intro u _ ih => exact ih _ (step u)
  exact this _ (hterm.apply (.var y))

end Rewriting

/-! ### Auxiliary lemmas -/

theorem subst_ren_not_var {u : Term F} (hu : ∀ y, u ≠ .var y) (π : Nat → Nat) (y : Nat) :
    u.subst (Term.ren π) ≠ .var y := by
  cases u with
  | atom a =>
    cases a with
    | var z => exact absurd rfl (hu z)
    | name n => simp
    | param w => simp
  | app f ts => simp

/-- The side terms of a solved fact in canonical shape used to generate `t` are strict
subterms of `t`. -/
theorem side_small {f : DFact F} (hc : f.Canon) {σ : Nat → Term F} {t : Term F}
    (hft : t = f.t.subst σ) {q : Nat × Term F} (hq : q ∈ f.side) :
    tsz (q.2.subst σ) < tsz t := by
  obtain ⟨x, hx, hxt⟩ := hc.2.1 q hq
  rw [hx, Term.subst_var]
  have := sum_vars_lt σ hc.1 (xs := [x]) (List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩)
    (fun y hy => by simp at hy; subst hy; exact hxt)
  rw [hft]; simpa using this

theorem Side.eq_of_key {Δ : Side F} (hd : Δ.Distinct) {p q : Nat × Term F} (hp : p ∈ Δ)
    (hq : q ∈ Δ) (h : p.1 = q.1) : p = q := by
  obtain ⟨X, u⟩ := p
  obtain ⟨Y, v⟩ := q
  simp only at h; subst h
  have h1 := lookup_of_mem hd hp
  have h2 := lookup_of_mem hd hq
  rw [h1] at h2; rw [h2]

/-- Recipes used by generation always generate something. -/
theorem gen_all {Fs : List (DFact F)} {f : DFact F} {σ ρ gu : Nat → Term F}
    (hρ : ∀ X, (∀ p ∈ f.side, p.1 ≠ X) → Gen Fs (ρ X) (gu X))
    (hgen : ∀ p ∈ f.side, Gen Fs (ρ p.1) (p.2.subst σ)) : ∀ X, ∃ u, Gen Fs (ρ X) u := by
  intro X
  by_cases hk : ∃ q ∈ f.side, q.1 = X
  · obtain ⟨q, hq, rfl⟩ := hk; exact ⟨_, hgen q hq⟩
  · exact ⟨_, hρ X fun q hq e => hk ⟨q, hq, e⟩⟩

section

variable {R : RewriteSystem F} {ch : RecipeChoice F} {kb : KB F}

/-! ### Lemma 9 (generalised) -/

/-- **Lemma 9**, with control on the recipe variables of `R` that are not among the `Xᵢ`. -/
theorem lemma9_core (hwf : kb.WF) (hch : ChoiceOK ch) (f : DFact F) (hs : f.Solved)
    (hd : f.side.Distinct) (hsep : f.Sep) (hvars : f.VarsOK) (hfix : UpdateFixes ch kb f)
    (σ ρ₀ : Nat → Term F) (hρ₀ : ∀ X, ∃ u, Gen kb.facts (ρ₀ X) u)
    (hg : ∀ p ∈ f.side, Generated kb.facts (p.2.subst σ)) :
    ∃ (W : Term F) (ρ : Nat → Term F),
      (∀ X, f.R.vars X → (∀ p ∈ f.side, p.1 ≠ X) → ρ X = ρ₀ X) ∧
      Gen kb.facts W (f.t.subst σ) ∧
      (∀ p ∈ f.side, Gen kb.facts (ρ p.1) (p.2.subst σ)) ∧ EqCons kb.eqs W (f.R.subst ρ) := by
  let SV : Nat → Prop := fun y => ∃ p ∈ f.side, p.2 = .var y
  have hgen : ∀ y, SV y → Generated kb.facts (σ y) := by
    rintro y ⟨p, hp, hpy⟩
    have := hg p hp
    rwa [hpy, Term.subst_var] at this
  let θ : Nat → Term F := fun y => if h : SV y then Classical.choose (hgen y h) else ρ₀ y
  let σ' : Nat → Term F := fun y => if SV y then σ y else Classical.choose (hρ₀ y)
  have hθσ : ∀ y, Gen kb.facts (θ y) (σ' y) := by
    intro y
    by_cases h : SV y
    · simp only [θ, σ', h, dite_true, ite_true]; exact Classical.choose_spec (hgen y h)
    · simp only [θ, σ', h, dite_false, ite_false]; exact Classical.choose_spec (hρ₀ y)
  have htσ : f.t.subst σ' = f.t.subst σ := by
    apply Term.subst_congr
    intro x hx
    obtain ⟨p, hp, hpx⟩ := hvars x hx
    obtain ⟨y, hy⟩ := hs p hp
    rw [hy] at hpx
    simp [Term.vars] at hpx
    subst hpx
    simp only [σ', show SV x from ⟨p, hp, hy⟩, ite_true]
  -- there is `W₀` with `F ⊢^{W₀} t` and `E ⊨ W₀ ∼ R{Xᵢ ↦ xᵢ}`
  have key : ∃ W₀, Gen kb.facts W₀ f.t ∧ EqCons kb.eqs W₀ (f.R.subst f.side.toSubst) := by
    by_cases hgt : Generated kb.facts f.t
    · have hW := hch kb.facts f hgt
      have hsub := hfix _ (.redundant hs hd hW)
      obtain ⟨g, hg', π, _, hgπ⟩ := hsub.2 _ (List.mem_cons_self ..)
      have hside : g.side = [] := by
        have := congrArg EFact.side hgπ
        simp only [EFact.rename, Side.rename] at this
        exact List.map_eq_nil_iff.1 this.symm
      have hinst := EqCons.inst g hg' (by simp [EFact.Solved, Side.Solved, hside])
        (by simp [Side.Distinct, hside]) (Term.ren π)
      have htoS : g.side.toSubst = (Term.idS : Nat → Term F) := by
        funext X; simp [Side.toSubst, hside, Term.idS]
      rw [htoS, Term.subst_id, Term.subst_id] at hinst
      refine ⟨_, hW, ?_⟩
      have e1 := congrArg EFact.U hgπ
      have e2 := congrArg EFact.V hgπ
      simp only [EFact.rename] at e1 e2
      rw [e1, e2]; exact hinst
    · exfalso
      obtain ⟨f', hc⟩ := exists_canonical f
      have hsub := hfix _ (.useful hs hgt f' hc)
      obtain ⟨g, hg', π, _, hgπ⟩ := hsub.1 _ (List.mem_cons_self ..)
      apply hgt
      have hgd := hwf.distinct g hg'
      have hgs : g.Solved := by
        have : f'.Solved := fun p hp => hs p (hc.1.canon_side p hp)
        rw [hgπ] at this
        exact Side.solved_rename this
      have ht : f.t = g.t.subst (Term.ren π) := by rw [← hc.1.canon_t, hgπ]; rfl
      rw [ht]
      refine ⟨_, .fact g hg' hgs (Term.ren π) (Term.comp g.side.toSubst (Term.ren π)) (Term.ren π)
        (fun X hX => ?_) (fun p hp => ?_)⟩
      · simp only [Term.comp, toSubst_of_not_key hX, Term.subst_var]; exact .var _
      · obtain ⟨x, hx⟩ := hgs p hp
        obtain ⟨X, u⟩ := p
        simp only at hx; subst hx
        simp only [Term.comp, lookup_of_mem hgd hp, Term.subst_var, Term.ren]
        exact .var _
  obtain ⟨W₀, hW₀, hEq⟩ := key
  refine ⟨W₀.subst θ, Term.comp f.side.toSubst θ, fun X hX hnk => ?_, htσ ▸ hW₀.subst hθσ,
    fun p hp => ?_, ?_⟩
  · simp only [Term.comp, toSubst_of_not_key hnk, Term.subst_var]
    have : ¬ SV X := by
      rintro ⟨p, hp, hpX⟩
      exact hsep X (Or.inl hX) (Or.inr ⟨p, hp, by rw [hpX]; simp [Term.vars]⟩)
    simp only [θ, this, dite_false]
  · obtain ⟨x, hx⟩ := hs p hp
    obtain ⟨X, u⟩ := p
    simp only at hx; subst hx
    have hsv : SV x := ⟨_, hp, rfl⟩
    have := hθσ x
    simp only [σ', hsv, ite_true] at this
    simpa [Term.comp, lookup_of_mem hd hp] using this
  · rw [← Term.subst_subst]; exact hEq.subst θ

/-! ### Lemma 4 -/

/-- **Lemma 4** (stronger form, with control on the other recipe variables of `R`). -/
theorem lemma4_core {opt : Option (GroundChoice F)} (hwf : kb.WF) (hvk : kb.VarsOK)
    (hsat : Closed R ch opt kb) (hgch : OptOK opt) (hch : ChoiceOK ch) (n : Nat) :
    ∀ (f : DFact F), f.side.Distinct → f.Sep → f.VarsOK → UpdateFixes ch kb f →
      ∀ (σ ρ₀ : Nat → Term F), (∀ X, ∃ u, Gen kb.facts (ρ₀ X) u) →
      (f.side.map fun p => tsz (p.2.subst σ)).sum ≤ n →
      (∀ p ∈ f.side, Generated kb.facts (p.2.subst σ)) →
      ∃ (W : Term F) (ρ : Nat → Term F),
        (∀ X, f.R.vars X → (∀ p ∈ f.side, p.1 ≠ X) → ρ X = ρ₀ X) ∧
        Gen kb.facts W (f.t.subst σ) ∧
        (∀ p ∈ f.side, Gen kb.facts (ρ p.1) (p.2.subst σ)) ∧ EqCons kb.eqs W (f.R.subst ρ) := by
  induction n with
  | zero =>
    intro f hd hsep hv hfix σ ρ₀ hρ₀ hn hg
    by_cases hs : f.Solved
    · exact lemma9_core hwf hch f hs hd hsep hv hfix σ ρ₀ hρ₀ hg
    · exfalso
      obtain ⟨p, hp, _⟩ := not_solved hs
      have := le_sum_of_mem' (g := fun p : Nat × Term F => tsz (p.2.subst σ)) hp
      have := tsz_pos (p.2.subst σ)
      omega
  | succ n ih =>
    intro f hd hsep hv hfix σ ρ₀ hρ₀ hn hg
    by_cases hs : f.Solved
    · exact lemma9_core hwf hch f hs hd hsep hv hfix σ ρ₀ hρ₀ hg
    obtain ⟨⟨X, u⟩, hXu, huv⟩ := not_solved hs
    simp only at huv
    -- `f` is unsolved, hence (up to renaming) in `F`
    obtain ⟨gf, hgf, πf, hπf, hfeq⟩ := (hfix _ (.unsolved hs)).1 f (List.mem_cons_self ..)
    have hmemf : MemRen f kb.facts := ⟨gf, hgf, πf, hπf, hfeq⟩
    obtain ⟨pre, post, hside⟩ := List.append_of_mem hXu
    have hX : ∀ p ∈ pre ++ post, p.1 ≠ X := by rw [hside] at hd; exact Side.key_fresh hd
    have hfV : ∀ y, f.Vars y → y ≤ f.maxVar := fun y hy => DFact.le_maxVar hy
    have hmem : ∀ p ∈ pre ++ post, p ∈ f.side := fun p hp => hside ▸ mem_of_mem_remove hp
    by_cases hopt : ∃ gch, opt = some gch ∧ u.Ground
    · -- F-Solving′: the side condition is ground
      obtain ⟨gch, rfl, hug⟩ := hopt
      have huσ : u.subst σ = u := Term.subst_ground hug σ
      have hN₀ : Gen kb.facts (gch kb.facts u) u :=
        hgch kb.facts u hug (by have := hg _ hXu; rwa [huσ] at this)
      obtain ⟨π, hπ, hfar⟩ := rename_apart (⟨gch kb.facts u, u, []⟩ : DFact F) f.maxVar
      obtain ⟨N, hNdef⟩ : ∃ N, N = (gch kb.facts u).subst (Term.ren π) := ⟨_, rfl⟩
      have hNfar : ∀ y, N.vars y → f.maxVar < y := fun y hy => hfar y (Or.inl (by
        show ((gch kb.facts u).subst (Term.ren π)).vars y
        rw [← hNdef]; exact hy))
      have hN : Gen kb.facts N u := by
        have := hN₀.subst (ρ := Term.ren π) (σ := Term.ren π) (fun y => .var (π y))
        rwa [Term.subst_ground hug, ← hNdef] at this
      have hdisj : ∀ x, f.Vars x → ¬ N.vars x := fun x hx hx' => by
        have := hfV x hx; have := hNfar x hx'; omega
      obtain ⟨f₀, hf₀⟩ : ∃ f₀ : DFact F,
          f₀ = ⟨f.R.subst (Term.upd Term.idS X N), f.t, pre ++ post⟩ := ⟨_, rfl⟩
      have hfix₀ : UpdateFixes ch kb f₀ := by
        intro kb' hu
        rw [hf₀, hNdef] at hu
        exact hsat _ (OStep.ground (GStep.fSolving' f hmemf pre post X u hside hX hug hN₀ π hπ
          (by rw [← hNdef]; exact hdisj) hu))
      have hwf₀ := gSolving_fact_wf hd hsep hside hug hdisj
      have hv₀ := gSolving_fact_varsOK (N := N) hv hside hug
      rw [← hf₀] at hwf₀ hv₀
      have hS₀ : f₀.side = pre ++ post := by rw [hf₀]
      have hR₀ : f₀.R = f.R.subst (Term.upd Term.idS X N) := by rw [hf₀]
      have ht₀ : f₀.t = f.t := by rw [hf₀]
      have hlt : (f₀.side.map fun p => tsz (p.2.subst σ)).sum ≤ n := by
        have C : (f.side.map fun p => tsz (p.2.subst σ)).sum =
            ((pre ++ post).map fun p => tsz (p.2.subst σ)).sum + tsz (u.subst σ) := by
          rw [hside]
          simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
          omega
        have := tsz_pos (u.subst σ)
        rw [hS₀]; omega
      have hg₀ : ∀ p ∈ f₀.side, Generated kb.facts (p.2.subst σ) := by
        rw [hS₀]; exact fun p hp => hg p (hmem p hp)
      let ρ₀' : Nat → Term F := fun Z => if Z ≤ f.maxVar then ρ₀ Z else .var Z
      have hρ₀' : ∀ Z, ∃ u, Gen kb.facts (ρ₀' Z) u := by
        intro Z
        by_cases hZ : Z ≤ f.maxVar
        · have e1 : ρ₀' Z = ρ₀ Z := ite_eq_left hZ
          rw [e1]; exact hρ₀ Z
        · have e1 : ρ₀' Z = .var Z := ite_eq_right hZ
          rw [e1]; exact ⟨_, .var Z⟩
      obtain ⟨W, ρ₂, hoff₂, hW, hgs₂, heq₂⟩ :=
        ih f₀ hwf₀.1 hwf₀.2 hv₀ hfix₀ σ ρ₀' hρ₀' hlt hg₀
      have hkey : ∀ Z, N.vars Z → ∀ p ∈ f₀.side, p.1 ≠ Z := by
        intro Z hZ p hp h
        rw [hS₀] at hp
        have := hfV _ (Or.inr (Or.inr ⟨p, hmem p hp, Or.inl h⟩))
        have := hNfar Z hZ; omega
      have hNfix : ∀ Z, N.vars Z → f.R.vars X → ρ₂ Z = .var Z := by
        intro Z hZ hXR
        have hZ2 : f₀.R.vars Z := by
          rw [hR₀]
          exact Term.occ_bind.2 ⟨.var X, hXR, by
            simp only [Term.substAtom_var, Term.upd_same]; exact hZ⟩
        rw [hoff₂ Z hZ2 (hkey Z hZ)]
        have := hNfar Z hZ
        show (if Z ≤ f.maxVar then _ else _) = _
        rw [ite_eq_right (by omega)]
      let ρ : Nat → Term F := fun W => if W = X then N else ρ₂ W
      have hρX : ρ X = N := ite_eq_left rfl
      have hρW : ∀ W, W ≠ X → ρ W = ρ₂ W := fun W h => ite_eq_right h
      have hcong : (f.R.subst (Term.upd Term.idS X N)).subst ρ₂ = f.R.subst ρ := by
        rw [Term.subst_subst]
        apply Term.subst_congr
        intro Z hZ
        simp only [Term.comp]
        by_cases hZX : Z = X
        · subst hZX
          rw [Term.upd_same, hρX]
          conv => rhs; rw [← Term.subst_id N]
          apply Term.subst_congr
          intro y hy
          exact hNfix y hy hZ
        · rw [Term.upd_other _ _ hZX, hρW Z hZX]
          exact Term.subst_var _ _
      refine ⟨W, ρ, fun Z hZ hnk => ?_, by rw [← ht₀]; exact hW, fun p hp => ?_, ?_⟩
      · have hZX : Z ≠ X := fun h => hnk _ hXu h.symm
        rw [hρW Z hZX]
        have hZe : Z ≤ f.maxVar := hfV Z (Or.inl hZ)
        have h₂ : f₀.R.vars Z := by rw [hR₀]; exact vars_subst_upd_of hZ hZX
        rw [hoff₂ Z h₂ (fun p hp => by rw [hS₀] at hp; exact hnk p (hmem p hp))]
        show (if Z ≤ f.maxVar then _ else _) = _
        rw [ite_eq_left hZe]
      · rw [hside] at hp
        rcases mem_remove_or hp with rfl | hp'
        · show Gen kb.facts (ρ X) (u.subst σ)
          rw [hρX, huσ]; exact hN
        · rw [hρW p.1 (hX p hp')]
          exact hgs₂ p (by rw [hS₀]; exact hp')
      · rw [← hcong, ← hR₀]; exact heq₂
    have hng : ∀ gch, opt = some gch → ¬ u.Ground := fun gch h1 h2 => hopt ⟨gch, h1, h2⟩
    obtain ⟨W₀, hW₀⟩ : Generated kb.facts (u.subst σ) := hg _ hXu
    obtain ⟨f₂, hf₂, hs₂, τ, ρ₂, -, huτ, ⟨gu₂, hρ₂⟩, hgen₂⟩ := hW₀.inv (subst_not_var huv σ)
    have hc₂ := hwf.canon f₂ hf₂ hs₂
    have hd₂ := hwf.distinct f₂ hf₂
    have hsp₂ := hwf.sepD f₂ hf₂
    have hv₂ := hvk f₂ hf₂
    obtain ⟨π₂, hπ₂, hfar⟩ := rename_apart f₂ f.maxVar
    have hπ₂b := hπ₂
    obtain ⟨π₂', hl₂, hr₂⟩ := hπ₂
    have hfar' : ∀ y, f₂.Vars y → f.maxVar < π₂ y :=
      fun y hy => hfar _ (DFact.vars_rename_of hy)
    let θ : Nat → Term F := fun y => if y ≤ f.maxVar then σ y else τ (π₂' y)
    have hθf : ∀ v : Term F, (∀ y, v.vars y → f.Vars y) → v.subst θ = v.subst σ := by
      intro v hv'; apply Term.subst_congr; intro y hy
      exact ite_eq_left (hfV y (hv' y hy))
    have hθ₂ : ∀ v : Term F, (∀ y, v.vars y → f₂.Vars y) →
        (v.subst (Term.ren π₂)).subst θ = v.subst τ := by
      intro v hv'; rw [subst_ren]; apply Term.subst_congr; intro y hy
      have := hfar' y (hv' y hy)
      show (if π₂ y ≤ f.maxVar then _ else _) = _
      rw [ite_eq_right (by omega), hl₂]
    have huvars : ∀ y, u.vars y → f.Vars y := fun y hy => Or.inr (Or.inr ⟨_, hXu, Or.inr hy⟩)
    have hunif : (f₂.rename π₂).t.subst θ = u.subst θ := by
      show (f₂.t.subst (Term.ren π₂)).subst θ = _
      rw [hθ₂ _ (fun y hy => Or.inr (Or.inl hy)), hθf u huvars]
      exact huτ.symm
    obtain ⟨σm, hσm⟩ := exists_mgu ⟨θ, hunif⟩
    obtain ⟨σ', hσ'⟩ := hσm.2.1 θ hunif
    have hσθ : ∀ v : Term F, (v.subst σm).subst σ' = v.subst θ := by
      intro v; rw [Term.subst_subst]; apply Term.subst_congr; intro x _; exact (hσ' x).symm
    have hdisj : ∀ x, f.Vars x → ¬ (f₂.rename π₂).Vars x := fun x hx hx' => by
      have := hfV x hx; have := hfar x hx'; omega
    -- the fact produced by F-Solving
    obtain ⟨f₀, hf₀⟩ : ∃ f₀ : DFact F, f₀ =
        ⟨f.R.subst (Term.upd Term.idS X (f₂.rename π₂).R), f.t.subst σm,
          Side.subst σm (pre ++ post) ++ (f₂.rename π₂).side.subst σm⟩ := ⟨_, rfl⟩
    have hfix₀ : UpdateFixes ch kb f₀ := by
      intro kb' hu
      rw [hf₀] at hu
      exact hsat _ (OptStep.mkFSolving R ch (opt := opt) f (f₂.rename π₂) hmemf ⟨f₂, hf₂, π₂, hπ₂b, rfl⟩
        (Side.solved_rename' hs₂ π₂) pre post X u hside hX huv hng σm hσm hdisj hu)
    have hwf₀ := fSolving_fact_wf hd hsep (Side.distinct_rename hπ₂b hd₂)
      (DFact.sep_rename hsp₂ hπ₂b) hside hσm hdisj
    have hv₀ := fSolving_fact_varsOK hv (DFact.varsOK_rename hv₂ π₂) hside hσm
    rw [← hf₀] at hwf₀ hv₀
    have hR₀ : f₀.R = f.R.subst (Term.upd Term.idS X (f₂.rename π₂).R) := by rw [hf₀]
    have ht₀ : f₀.t = f.t.subst σm := by rw [hf₀]
    have hS₀ : f₀.side = Side.subst σm (pre ++ post) ++ (f₂.rename π₂).side.subst σm := by
      rw [hf₀]
    have hside₀ : ∀ p ∈ f₀.side, (∃ q ∈ pre ++ post, p = (q.1, q.2.subst σm)) ∨
        (∃ q ∈ f₂.side, p = (π₂ q.1, (q.2.subst (Term.ren π₂)).subst σm)) := by
      intro p hp
      rw [hS₀] at hp
      rcases side_mem_app hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · exact Or.inl ⟨q, hq, rfl⟩
      · obtain ⟨q₀, hq₀, rfl⟩ := Side.mem_rename_iff.1 hq
        exact Or.inr ⟨q₀, hq₀, rfl⟩
    have hval₁ : ∀ q ∈ pre ++ post, (q.2.subst σm).subst σ' = q.2.subst σ := fun q hq => by
      rw [hσθ]; exact hθf _ (fun y hy => Or.inr (Or.inr ⟨q, hmem q hq, Or.inr hy⟩))
    have hval₂ : ∀ q ∈ f₂.side,
        ((q.2.subst (Term.ren π₂)).subst σm).subst σ' = q.2.subst τ := fun q hq => by
      rw [hσθ]; exact hθ₂ _ (fun y hy => Or.inr (Or.inr ⟨q, hq, Or.inr hy⟩))
    have hkey₁ : ∀ q ∈ pre ++ post, (q.1, q.2.subst σm) ∈ f₀.side := fun q hq => by
      rw [hS₀]; exact List.mem_append_left _ (Side.mem_subst_of hq)
    have hkey₂ : ∀ q ∈ f₂.side,
        (π₂ q.1, (q.2.subst (Term.ren π₂)).subst σm) ∈ f₀.side := fun q hq => by
      rw [hS₀]
      exact List.mem_append_right _ (Side.mem_subst_of (Side.mem_rename_iff.2 ⟨q, hq, rfl⟩))
    -- the measure decreases
    have hlt : (f₀.side.map fun p => tsz (p.2.subst σ')).sum ≤ n := by
      have h1 := side_sum_lt hc₂ hd₂ τ
      rw [← huτ] at h1
      have A : ((Side.subst σm (pre ++ post)).map fun p => tsz (p.2.subst σ')).sum =
          ((pre ++ post).map fun p => tsz (p.2.subst σ)).sum := by
        simp only [Side.subst, List.map_map]
        exact sum_map_congr fun q hq => by
          show tsz ((q.2.subst σm).subst σ') = tsz (q.2.subst σ)
          rw [hval₁ q hq]
      have B : ((Side.subst σm (f₂.rename π₂).side).map fun p => tsz (p.2.subst σ')).sum =
          (f₂.side.map fun p => tsz (p.2.subst τ)).sum := by
        simp only [Side.subst, DFact.rename, Side.rename, List.map_map]
        exact sum_map_congr fun q hq => by
          show tsz (((q.2.subst (Term.ren π₂)).subst σm).subst σ') = tsz (q.2.subst τ)
          rw [hval₂ q hq]
      have C : (f.side.map fun p => tsz (p.2.subst σ)).sum =
          ((pre ++ post).map fun p => tsz (p.2.subst σ)).sum + tsz (u.subst σ) := by
        rw [hside]
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
        omega
      rw [hS₀, List.map_append, List.sum_append, A, B]
      omega
    have hg₀ : ∀ p ∈ f₀.side, Generated kb.facts (p.2.subst σ') := by
      intro p hp
      rcases hside₀ p hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · show Generated kb.facts ((q.2.subst σm).subst σ')
        rw [hval₁ q hq]; exact hg q (hmem q hq)
      · show Generated kb.facts (((q.2.subst (Term.ren π₂)).subst σm).subst σ')
        rw [hval₂ q hq]
        exact ⟨_, hgen₂ q hq⟩
    let ρ₀' : Nat → Term F := fun Z => if Z ≤ f.maxVar then ρ₀ Z else ρ₂ (π₂' Z)
    have hρ₂all := gen_all hρ₂ hgen₂
    have hρ₀' : ∀ Z, ∃ v, Gen kb.facts (ρ₀' Z) v := by
      intro Z
      by_cases hZ : Z ≤ f.maxVar
      · have e1 : ρ₀' Z = ρ₀ Z := ite_eq_left hZ
        rw [e1]; exact hρ₀ Z
      · have e1 : ρ₀' Z = ρ₂ (π₂' Z) := ite_eq_right hZ
        rw [e1]; exact hρ₂all _
    obtain ⟨W', ρ', hoff', hW', hgs', heq'⟩ :=
      ih f₀ hwf₀.1 hwf₀.2 hv₀ hfix₀ σ' ρ₀' hρ₀' hlt hg₀
    let K₀ : Nat → Prop := fun Z => ∃ p ∈ f₀.side, p.1 = Z
    let ρ'' : Nat → Term F := fun Z => if K₀ Z ∨ f₀.R.vars Z then ρ' Z else ρ₀' Z
    have hρ''gen : ∀ Z, ∃ v, Gen kb.facts (ρ'' Z) v := by
      intro Z
      by_cases hK : K₀ Z
      · have e1 : ρ'' Z = ρ' Z := ite_eq_left (Or.inl hK)
        obtain ⟨p, hp, hpZ⟩ := hK
        rw [e1, ← hpZ]; exact ⟨_, hgs' p hp⟩
      · by_cases hRZ : f₀.R.vars Z
        · have e1 : ρ'' Z = ρ' Z := ite_eq_left (Or.inr hRZ)
          rw [e1, hoff' Z hRZ (fun p hp e => hK ⟨p, hp, e⟩)]; exact hρ₀' Z
        · have e1 : ρ'' Z = ρ₀' Z := ite_eq_right (fun h => h.elim hK hRZ)
          rw [e1]; exact hρ₀' Z
    let ρ : Nat → Term F := fun W => if W = X then (f₂.rename π₂).R.subst ρ'' else ρ' W
    have hρX : ρ X = (f₂.rename π₂).R.subst ρ'' := ite_eq_left rfl
    have hρW : ∀ W, W ≠ X → ρ W = ρ' W := fun W h => ite_eq_right h
    refine ⟨W', ρ, fun Z hZ hnk => ?_, ?_, fun p hp => ?_, ?_⟩
    · -- the other variables of `R`
      have hZX : Z ≠ X := fun h => hnk _ hXu h.symm
      rw [hρW Z hZX]
      have hZf : Z ≤ f.maxVar := hfV Z (Or.inl hZ)
      have h₂ : f₀.R.vars Z := by rw [hR₀]; exact vars_subst_upd_of hZ hZX
      have hnk₀ : ∀ p ∈ f₀.side, p.1 ≠ Z := by
        intro p hp hpZ
        rcases hside₀ p hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
        · exact hnk q (hmem q hq) hpZ
        · have := hfar' q.1 (Or.inr (Or.inr ⟨q, hq, Or.inl rfl⟩))
          have : π₂ q.1 = Z := hpZ
          omega
      rw [hoff' Z h₂ hnk₀]
      exact ite_eq_left hZf
    · -- generation of `tσ`
      have e1 : f₀.t.subst σ' = f.t.subst σ := by
        rw [ht₀, hσθ]; exact hθf _ (fun y hy => Or.inr (Or.inl hy))
      rw [← e1]; exact hW'
    · -- side conditions
      rw [hside] at hp
      rcases mem_remove_or hp with rfl | hp'
      · show Gen kb.facts (ρ X) (u.subst σ)
        rw [hρX]
        show Gen kb.facts ((f₂.R.subst (Term.ren π₂)).subst ρ'') (u.subst σ)
        rw [subst_ren, huτ]
        refine Gen.fact f₂ hf₂ hs₂ τ (fun Y => ρ'' (π₂ Y))
          (fun Y => Classical.choose (hρ''gen (π₂ Y)))
          (fun Y _ => Classical.choose_spec (hρ''gen (π₂ Y))) (fun q hq => ?_)
        have hK : K₀ (π₂ q.1) := ⟨_, hkey₂ q hq, rfl⟩
        have e1 : ρ'' (π₂ q.1) = ρ' (π₂ q.1) := ite_eq_left (Or.inl hK)
        show Gen kb.facts (ρ'' (π₂ q.1)) (q.2.subst τ)
        rw [e1, ← hval₂ q hq]
        exact hgs' _ (hkey₂ q hq)
      · rw [hρW p.1 (hX p hp')]
        have := hgs' _ (hkey₁ p hp')
        have e1 : (p.1, p.2.subst σm).2.subst σ' = p.2.subst σ := hval₁ p hp'
        rw [e1] at this
        exact this
    · -- the equation
      have e1 : f₀.R.subst ρ' = f.R.subst ρ := by
        rw [hR₀, Term.subst_subst]
        apply Term.subst_congr
        intro W hW
        simp only [Term.comp]
        by_cases hWX : W = X
        · rw [hWX] at hW ⊢
          rw [Term.upd_same, hρX]
          apply Term.subst_congr
          intro Z hZ
          have hRZ : f₀.R.vars Z := by
            rw [hR₀]
            exact Term.occ_bind.2 ⟨.var X, hW, by
              simp only [Term.substAtom_var, Term.upd_same]; exact hZ⟩
          exact (ite_eq_left (Or.inr hRZ) : ρ'' Z = ρ' Z).symm
        · rw [Term.upd_other _ _ hWX, hρW W hWX]
          show (Term.var W).subst ρ' = _
          rw [Term.subst_var]
      rw [← e1]; exact heq'

/-! ### Proposition 2 -/

/-- **Proposition 2** (completeness, reduction), for well-formed saturated knowledge bases,
by induction on the size of `t`. -/
theorem prop2_core {opt : Option (GroundChoice F)} (hwf : kb.WF) (hvk : kb.VarsOK)
    (hsat : Closed R ch opt kb) (hgch : OptOK opt) (hch : ChoiceOK ch) (hnv : ∀ y, NormalForm R (.var y)) (n : Nat) :
    ∀ (M t : Term F), tsz t ≤ n → Gen kb.facts M t → ¬ NormalForm R t →
      ∃ M' t', Gen kb.facts M' t' ∧ Plus (Step R) t t' ∧ EqCons kb.eqs M M' := by
  induction n with
  | zero => intro M t hn; have := tsz_pos t; omega
  | succ n ih =>
    intro M t hn hM hred
    have ht : ∀ y, t ≠ .var y := by rintro y rfl; exact hred (hnv y)
    obtain ⟨f₀, hf₀, hs₀, σ, ρM, rfl, ht₀, ⟨guM, hρM⟩, hgenM⟩ := hM.inv ht
    have hc₀ := hwf.canon f₀ hf₀ hs₀
    have hd₀ := hwf.distinct f₀ hf₀
    have hsp₀ := hwf.sepD f₀ hf₀
    have hv₀ := hvk f₀ hf₀
    have hρMall := gen_all hρM hgenM
    by_cases hcase : ∃ p ∈ f₀.side, ¬ NormalForm R (p.2.subst σ)
    · -- Case 1: some `xⱼσ` is reducible
      obtain ⟨p, hp, hnf⟩ := hcase
      obtain ⟨x, hx, hxt⟩ := hc₀.2.1 p hp
      have hlt := side_small hc₀ ht₀ hp
      have hgenp := hgenM p hp
      rw [hx, Term.subst_var] at hlt hnf hgenp
      obtain ⟨M₁, u₁, hgen₁, hplus₁, heq₁⟩ := ih (ρM p.1) (σ x) (by omega) hgenp hnf
      refine ⟨f₀.R.subst (Term.upd ρM p.1 M₁), f₀.t.subst (Term.upd σ x u₁), ?_, ?_, ?_⟩
      · refine Gen.fact f₀ hf₀ hs₀ _ _ guM (fun Y hY => ?_) (fun q hq => ?_)
        · have hne : Y ≠ p.1 := fun e => hY p hp e.symm
          rw [Term.upd_other _ _ hne]; exact hρM Y hY
        · by_cases hqp : q.1 = p.1
          · rw [Side.eq_of_key hd₀ hq hp hqp, Term.upd_same, hx, Term.subst_var,
              Term.upd_same]
            exact hgen₁
          · obtain ⟨y, hy, _⟩ := hc₀.2.1 q hq
            have hyx : y ≠ x := by
              intro e; apply hqp
              exact hc₀.2.2 q hq p hp (by rw [hy, hx, e])
            rw [Term.upd_other _ _ hqp, hy, Term.subst_var, Term.upd_other _ _ hyx]
            have := hgenM q hq
            rw [hy, Term.subst_var] at this
            exact this
      · rw [ht₀]
        refine plus_subst f₀.t (fun y _ => ?_) hxt ?_
        · by_cases hyx : y = x
          · rw [hyx, Term.upd_same]; exact hplus₁.star
          · rw [Term.upd_other _ _ hyx]; exact .refl _
        · rw [Term.upd_same]; exact hplus₁
      · apply EqCons.subst_congr
        intro Z _
        by_cases hZ : Z = p.1
        · rw [hZ, Term.upd_same]; exact heq₁
        · rw [Term.upd_other _ _ hZ]; exact .refl _
    · -- Case 2: the redex is at a non-variable position of the term of `f₀`
      have hnfv : ∀ y, f₀.t.vars y → NormalForm R (σ y) := by
        intro y hy
        obtain ⟨p, hp, hpy⟩ := hv₀ y hy
        obtain ⟨x, hx⟩ := hs₀ p hp
        rw [hx] at hpy
        have hyx : y = x := by simpa [Term.vars] using hpy
        rw [hyx]
        refine Classical.byContradiction fun hn => hcase ⟨p, hp, ?_⟩
        rw [hx, Term.subst_var]; exact hn
      obtain ⟨t₁, hst⟩ : ∃ v, Step R t v :=
        Classical.byContradiction fun h => hred fun v hv => h ⟨v, hv⟩
      rw [ht₀] at hst
      obtain ⟨D, l, r, τ, hlr, hDe⟩ : ∃ (D : Ctx F) (l r : Term F) (τ : Nat → Term F), (l, r) ∈ R.rules ∧
          f₀.t.subst σ = D.fill (l.subst τ) := by
        have key : ∀ T, Step R T t₁ → T = f₀.t.subst σ → ∃ (D : Ctx F) (l r : Term F)
            (τ : Nat → Term F), (l, r) ∈ R.rules ∧ f₀.t.subst σ = D.fill (l.subst τ) := by
          intro T hT e
          cases hT with
          | mk D l r τ hlr => exact ⟨D, l, r, τ, hlr, e.symm⟩
        exact key _ hst rfl
      obtain ⟨C, u', hCu, hu'v, hu'l⟩ := redex_decomp hlr D f₀.t hDe hnfv
      obtain ⟨π, hπ, hfar⟩ := rename_apart f₀ l.maxVar
      have hπb := hπ
      obtain ⟨π', hl, hr⟩ := hπ
      have hfar' : ∀ y, f₀.Vars y → l.maxVar < π y :=
        fun y hy => hfar _ (DFact.vars_rename_of hy)
      have hft : (f₀.rename π).t = (C.subst (Term.ren π)).fill (u'.subst (Term.ren π)) := by
        show f₀.t.subst (Term.ren π) = _
        rw [hCu, Ctx.subst_fill]
      have htv : ∀ y, u'.subst (Term.ren π) ≠ .var y := subst_ren_not_var hu'v π
      let θ : Nat → Term F := fun y => if y ≤ l.maxVar then τ y else σ (π' y)
      have hθl : l.subst θ = l.subst τ :=
        Term.subst_congr fun y hy => ite_eq_left (Term.le_maxVar hy)
      have hθ₀ : ∀ v : Term F, (∀ y, v.vars y → f₀.Vars y) →
          (v.subst (Term.ren π)).subst θ = v.subst σ := by
        intro v hv'; rw [subst_ren]; apply Term.subst_congr; intro y hy
        have := hfar' y (hv' y hy)
        show (if π y ≤ l.maxVar then _ else _) = _
        rw [ite_eq_right (by omega), hl]
      have hu'f : ∀ y, u'.vars y → f₀.Vars y :=
        fun y hy => Or.inr (Or.inl (by rw [hCu]; exact Ctx.fill_occ hy))
      have hunif : l.subst θ = (u'.subst (Term.ren π)).subst θ := by
        rw [hθl, hθ₀ u' hu'f, hu'l]
      obtain ⟨ρm, hρm⟩ := exists_mgu ⟨θ, hunif⟩
      obtain ⟨σ', hσ'⟩ := hρm.2.1 θ hunif
      have hσθ : ∀ v : Term F, (v.subst ρm).subst σ' = v.subst θ := by
        intro v; rw [Term.subst_subst]; apply Term.subst_congr; intro x _; exact (hσ' x).symm
      have hdisj : ∀ x, (f₀.rename π).Vars x → ¬ l.vars x := fun x hx hx' => by
        have := Term.le_maxVar hx'; have := hfar x hx; omega
      -- the fact produced by Narrowing
      obtain ⟨f₁, hf₁⟩ : ∃ f₁ : DFact F, f₁ = ⟨(f₀.rename π).R,
          ((C.subst (Term.ren π)).fill r).subst ρm, (f₀.rename π).side.subst ρm⟩ := ⟨_, rfl⟩
      have hfix₁ : UpdateFixes ch kb f₁ := by
        intro kb' hu
        rw [hf₁] at hu
        exact hsat _ (OptStep.mkNarrowing R ch (opt := opt) (f₀.rename π) ⟨f₀, hf₀, π, hπb, rfl⟩
          (Side.solved_rename' hs₀ π) _ _ hft htv l r hlr ρm hρm hdisj hu)
      have hwf₁ := narrowing_fact_wf (Side.distinct_rename hπb hd₀) (DFact.sep_rename hsp₀ hπb)
        hft hlr hρm hdisj
      have hv₁ := narrowing_fact_varsOK (DFact.varsOK_rename hv₀ π) hft hlr hρm
      rw [← hf₁] at hwf₁ hv₁
      have hR₁ : f₁.R = (f₀.rename π).R := by rw [hf₁]
      have ht₁ : f₁.t = ((C.subst (Term.ren π)).fill r).subst ρm := by rw [hf₁]
      have hS₁ : f₁.side = (f₀.rename π).side.subst ρm := by rw [hf₁]
      have hcl : ∀ p ∈ f₁.side, ∃ q ∈ f₀.side,
          p = (π q.1, (q.2.subst (Term.ren π)).subst ρm) := by
        intro p hp
        rw [hS₁] at hp
        obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
        obtain ⟨q, hq, rfl⟩ := Side.mem_rename_iff.1 hp'
        exact ⟨q, hq, rfl⟩
      have hkey : ∀ q ∈ f₀.side, (π q.1, (q.2.subst (Term.ren π)).subst ρm) ∈ f₁.side :=
        fun q hq => by rw [hS₁]; exact Side.mem_subst_of (Side.mem_rename_iff.2 ⟨q, hq, rfl⟩)
      have hval : ∀ q ∈ f₀.side,
          ((q.2.subst (Term.ren π)).subst ρm).subst σ' = q.2.subst σ := fun q hq => by
        rw [hσθ]; exact hθ₀ _ (fun y hy => Or.inr (Or.inr ⟨q, hq, Or.inr hy⟩))
      have hg₁ : ∀ p ∈ f₁.side, Generated kb.facts (p.2.subst σ') := by
        intro p hp
        obtain ⟨q, hq, rfl⟩ := hcl p hp
        show Generated kb.facts (((q.2.subst (Term.ren π)).subst ρm).subst σ')
        rw [hval q hq]
        exact ⟨_, hgenM q hq⟩
      let ρ₀ : Nat → Term F := fun Z => ρM (π' Z)
      obtain ⟨W, ρ, hoff, hW, hside, heq⟩ := lemma4_core hwf hvk hsat hgch hch _ f₁ hwf₁.1 hwf₁.2
        hv₁ hfix₁ σ' ρ₀ (fun Z => hρMall (π' Z)) (Nat.le_refl _) hg₁
      refine ⟨W, f₁.t.subst σ', hW, ?_, ?_⟩
      · -- one rewriting step at the narrowed position
        have e1 : f₀.t.subst σ =
            ((C.subst (Term.ren π)).fill (u'.subst (Term.ren π))).subst θ := by
          rw [← hft]; exact (hθ₀ _ (fun y hy => Or.inr (Or.inl hy))).symm
        rw [ht₁, hσθ, ht₀, e1, Ctx.subst_fill, Ctx.subst_fill, ← hunif]
        exact .single (Step.mk _ l r θ hlr)
      · -- `E ⊨ M ∼ W` by Proposition 1 on the recipes of the side conditions
        have e2 : f₀.R.subst ρM = (f₀.rename π).R.subst ρ₀ := by
          show _ = (f₀.R.subst (Term.ren π)).subst _
          rw [subst_ren]; simp only [ρ₀, hl]
        rw [e2]
        refine EqCons.trans ?_ heq.symm
        rw [hR₁]
        apply EqCons.subst_congr
        intro Z hZ
        obtain ⟨Y, hY, rfl⟩ := vars_ren hZ
        show EqCons _ (ρM (π' (π Y))) _
        rw [hl]
        by_cases hk : ∃ q ∈ f₀.side, q.1 = Y
        · obtain ⟨q, hq, rfl⟩ := hk
          have h1 := hside _ (hkey q hq)
          change Gen kb.facts (ρ (π q.1)) (((q.2.subst (Term.ren π)).subst ρm).subst σ') at h1
          rw [hval q hq] at h1
          exact prop1_core hwf hsat hgch _ _ _ _ (Nat.le_refl _) (hgenM q hq) h1
        · have hnk : ∀ p ∈ f₁.side, p.1 ≠ π Y := by
            intro p hp hpY
            obtain ⟨q, hq, rfl⟩ := hcl p hp
            have h' : π q.1 = π Y := hpY
            have := congrArg π' h'
            rw [hl, hl] at this
            exact hk ⟨q, hq, this⟩
          rw [hoff (π Y) (by rw [hR₁]; exact hZ) hnk]
          show EqCons _ _ (ρM (π' (π Y)))
          rw [hl]; exact .refl _

end

end CK
