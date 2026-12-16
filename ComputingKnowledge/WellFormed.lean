import ComputingKnowledge.Unification
import ComputingKnowledge.Invariants

/-!
# Well-formedness invariants of reachable knowledge bases

Conditions of Definition 3 that the completeness proofs rely on:

* *separation*: recipe variables (those of `R`, resp. `U, V`, and the `Xᵢ`) are disjoint
  from term variables (those of `t` and the `tᵢ`) — in the paper these are different sorts;
* *canonical shape* of solved deduction facts: `t ∉ X`, every side variable occurs in `t`
  and different side conditions have different variables (consequences of `⊕` and of the
  canonical form);
* distinct recipe variables in equational facts.
-/

namespace CK

variable {F : Type}

open Classical

/-! ### Definitions -/

def DFact.RV (f : DFact F) (z : Nat) : Prop := f.R.vars z ∨ ∃ p ∈ f.side, p.1 = z
def DFact.TV (f : DFact F) (z : Nat) : Prop := f.t.vars z ∨ ∃ p ∈ f.side, p.2.vars z
def DFact.Sep (f : DFact F) : Prop := ∀ z, f.RV z → ¬ f.TV z

def EFact.RV (e : EFact F) (z : Nat) : Prop := e.U.vars z ∨ e.V.vars z ∨ ∃ p ∈ e.side, p.1 = z
def EFact.TV (e : EFact F) (z : Nat) : Prop := ∃ p ∈ e.side, p.2.vars z
def EFact.Sep (e : EFact F) : Prop := ∀ z, e.RV z → ¬ e.TV z

/-- Canonical shape of a solved deduction fact. -/
def DFact.Canon (f : DFact F) : Prop :=
  (∀ y, f.t ≠ .var y) ∧ (∀ p ∈ f.side, ∃ x, p.2 = .var x ∧ f.t.vars x) ∧
    (∀ p ∈ f.side, ∀ q ∈ f.side, p.2 = q.2 → p.1 = q.1)

structure KB.WF (kb : KB F) : Prop where
  distinct : kb.Distinct
  sepD : ∀ f ∈ kb.facts, f.Sep
  canon : ∀ f ∈ kb.facts, f.Solved → f.Canon
  distinctE : ∀ e ∈ kb.eqs, e.side.Distinct
  sepE : ∀ e ∈ kb.eqs, e.Sep

theorem DFact.vars_iff {f : DFact F} {z : Nat} : f.Vars z ↔ f.RV z ∨ f.TV z := by
  unfold DFact.Vars DFact.RV DFact.TV
  constructor
  · rintro (h | h | ⟨p, hp, h | h⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr ⟨p, hp, h⟩)
    · exact Or.inr (Or.inr ⟨p, hp, h⟩)
  · rintro ((h | ⟨p, hp, h⟩) | (h | ⟨p, hp, h⟩))
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨p, hp, Or.inl h⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨p, hp, Or.inr h⟩)

theorem EFact.vars_iff {e : EFact F} {z : Nat} : e.Vars z ↔ e.RV z ∨ e.TV z := by
  unfold EFact.Vars EFact.RV EFact.TV
  constructor
  · rintro (h | h | ⟨p, hp, h | h⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr ⟨p, hp, h⟩))
    · exact Or.inr ⟨p, hp, h⟩
  · rintro ((h | h | ⟨p, hp, h⟩) | ⟨p, hp, h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨p, hp, Or.inl h⟩)
    · exact Or.inr (Or.inr ⟨p, hp, Or.inr h⟩)

/-- Combining separation: if the new recipe (term) variables come from the recipe (term)
variables of two separated pieces with disjoint variables, the result is separated. -/
theorem sep_combine {RV₁ TV₁ RV₂ TV₂ RV TV : Nat → Prop}
    (h₁ : ∀ z, RV₁ z → ¬ TV₁ z) (h₂ : ∀ z, RV₂ z → ¬ TV₂ z)
    (hd : ∀ z, RV₁ z ∨ TV₁ z → ¬ (RV₂ z ∨ TV₂ z))
    (hR : ∀ z, RV z → RV₁ z ∨ RV₂ z) (hT : ∀ z, TV z → TV₁ z ∨ TV₂ z) :
    ∀ z, RV z → ¬ TV z := by
  intro z hr ht
  rcases hR z hr with hr | hr <;> rcases hT z ht with ht | ht
  · exact h₁ z hr ht
  · exact hd z (Or.inl hr) (Or.inr ht)
  · exact hd z (Or.inr ht) (Or.inl hr)
  · exact h₂ z hr ht

/-! ### Variables of substitution instances -/

theorem vars_subst_mgu {σ : Nat → Term F} {s t u : Term F} (hσ : IsMGU σ s t) {z : Nat}
    (h : (u.subst σ).vars z) : u.vars z ∨ s.vars z ∨ t.vars z := by
  obtain ⟨b, hb, hz⟩ := Term.occ_bind.1 h
  cases b with
  | name n => simp at hz
  | param w => simp at hz
  | var y =>
    simp only [Term.substAtom_var] at hz
    by_cases hy : s.vars y ∨ t.vars y
    · exact Or.inr (hσ.2.2.2.1 y hy z hz)
    · rw [hσ.2.2.1 y (fun h => hy (Or.inl h)) (fun h => hy (Or.inr h))] at hz
      simp [Term.vars] at hz; subst hz; exact Or.inl hb

theorem vars_subst_upd_idS {M N : Term F} {X z : Nat}
    (h : (M.subst (Term.upd Term.idS X N)).vars z) : M.vars z ∨ N.vars z := by
  obtain ⟨b, hb, hz⟩ := Term.occ_bind.1 h
  cases b with
  | name n => simp at hz
  | param w => simp at hz
  | var y =>
    simp only [Term.substAtom_var] at hz
    by_cases hy : y = X
    · subst hy; simp at hz; exact Or.inr hz
    · simp [Term.upd, hy, Term.idS] at hz; subst hz; exact Or.inl hb

theorem vars_fill {C : Ctx F} {u u' : Term F} {z : Nat} (h : (C.fill u).vars z) :
    (C.fill u').vars z ∨ u.vars z := by
  induction C with
  | hole => exact Or.inr h
  | app f pre C post ih =>
    simp only [Ctx.fill, Term.vars, Term.occ_app, List.mem_append, List.mem_cons] at h ⊢
    obtain ⟨v, hv, hz⟩ := h
    rcases hv with hv | rfl | hv
    · exact Or.inl ⟨v, Or.inl hv, hz⟩
    · rcases ih hz with h | h
      · exact Or.inl ⟨_, Or.inr (Or.inl rfl), h⟩
      · exact Or.inr h
    · exact Or.inl ⟨v, Or.inr (Or.inr hv), hz⟩

/-! ### Renaming -/

theorem DFact.sep_rename {f : DFact F} (hf : f.Sep) {π : Nat → Nat} (hπ : Bijective π) :
    (f.rename π).Sep := by
  intro z hr ht
  have hR : ∃ y, f.RV y ∧ z = π y := by
    rcases hr with h | ⟨p, hp, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := vars_ren h; exact ⟨y, Or.inl hy, rfl⟩
    · simp only [DFact.rename, Side.rename, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact ⟨q.1, Or.inr ⟨q, hq, rfl⟩, rfl⟩
  have hT : ∃ y, f.TV y ∧ z = π y := by
    rcases ht with h | ⟨p, hp, h⟩
    · obtain ⟨y, hy, rfl⟩ := vars_ren h; exact ⟨y, Or.inl hy, rfl⟩
    · simp only [DFact.rename, Side.rename, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨y, hy, rfl⟩ := vars_ren h
      exact ⟨y, Or.inr ⟨q, hq, hy⟩, rfl⟩
  obtain ⟨y₁, h₁, rfl⟩ := hR
  obtain ⟨y₂, h₂, e⟩ := hT
  rw [hπ.injective e] at h₁
  exact hf _ h₁ h₂

theorem DFact.canon_rename {f : DFact F} (hf : f.Canon) {π : Nat → Nat} (hπ : Bijective π) :
    (f.rename π).Canon := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨fun y hy => ?_, fun p hp => ?_, fun p hp q hq hpq => ?_⟩
  · obtain ⟨x, hx⟩ := (Term.ren_var_iff π f.t).1 ⟨y, hy⟩; exact h1 x hx
  · simp only [DFact.rename, Side.rename, List.mem_map] at hp
    obtain ⟨p', hp', rfl⟩ := hp
    obtain ⟨x, hx, hxt⟩ := h2 p' hp'
    refine ⟨π x, by simp [hx, Term.ren], ?_⟩
    simp only [DFact.rename]
    exact Term.occ_bind.2 ⟨_, hxt, by simp [Term.ren, Term.vars]⟩
  · simp only [DFact.rename, Side.rename, List.mem_map] at hp hq
    obtain ⟨p', hp', rfl⟩ := hp
    obtain ⟨q', hq', rfl⟩ := hq
    obtain ⟨x, hx, _⟩ := h2 p' hp'
    obtain ⟨y, hy, _⟩ := h2 q' hq'
    simp only [hx, hy, Term.subst_var, Term.ren, Term.atom.injEq, Atom.var.injEq] at hpq
    have := h3 p' hp' q' hq' (by rw [hx, hy, hπ.injective hpq])
    simp [this]

/-! ### Canonical forms -/

theorem mem_of_mem_remove {pre post : Side F} {p q : Nat × Term F} (h : q ∈ pre ++ post) :
    q ∈ pre ++ p :: post := by
  simp only [List.mem_append, List.mem_cons] at h ⊢; rcases h with h | h <;> simp [h]

theorem CanonStep.sep {f g : DFact F} (h : CanonStep f g) (hf : f.Sep) : g.Sep := by
  cases h with
  | merge R t pre post Xi Xj x hs hj hfresh =>
    intro z hr ht
    apply hf z
    · rcases hr with h | ⟨p, hp, rfl⟩
      · rcases vars_subst_upd_idS h with h | h
        · exact Or.inl h
        · simp [Term.vars] at h; subst h
          exact Or.inr ⟨_, mem_of_mem_remove hj, rfl⟩
      · exact Or.inr ⟨p, mem_of_mem_remove hp, rfl⟩
    · rcases ht with h | ⟨p, hp, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨p, mem_of_mem_remove hp, h⟩
  | drop R t pre post Xi x hs ht hother =>
    intro z hr ht'
    apply hf z
    · rcases hr with h | ⟨p, hp, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨p, mem_of_mem_remove hp, rfl⟩
    · rcases ht' with h | ⟨p, hp, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨p, mem_of_mem_remove hp, h⟩

theorem CanonStep.solved {f g : DFact F} (h : CanonStep f g) (hf : f.Solved) : g.Solved :=
  fun p hp => hf p (h.side_sub p hp)

/-- A solved fact in canonical form, with distinct recipe variables, has the canonical shape. -/
theorem canon_of_normal {f : DFact F} (hs : f.Solved) (hd : f.side.Distinct)
    (hn : ∀ g, ¬ CanonStep f g) (ht : ∀ y, f.t ≠ .var y) : f.Canon := by
  obtain ⟨R, t, side⟩ := f
  simp only [DFact.Solved] at hs
  simp only at hd ht ⊢
  -- two side conditions with the same variable have the same recipe variable
  have key : ∀ p ∈ side, ∀ q ∈ side, p.2 = q.2 → p.1 = q.1 := by
    intro p hp q hq hpq
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hp
    obtain ⟨x, hx⟩ := hs p hp
    obtain ⟨X, _⟩ := p
    simp only at hx; subst hx
    refine Classical.byContradiction fun hne => ?_
    have hfresh : ∀ r ∈ pre ++ post, r.1 ≠ X := by
      intro r hr e
      unfold Side.Distinct at hd
      simp only [List.map_append, List.map_cons] at hd
      have := (List.nodup_append.1 hd)
      simp only [List.mem_append] at hr
      rcases hr with hr | hr
      · exact this.2.2 _ (List.mem_map_of_mem hr) _ (List.mem_cons_self ..) e
      · exact (List.nodup_cons.1 this.2.1).1 (e ▸ List.mem_map_of_mem hr)
    have hq' : q ∈ pre ++ post := by
      simp only [List.mem_append, List.mem_cons] at hq ⊢
      rcases hq with hq | rfl | hq
      · exact Or.inl hq
      · exact absurd rfl hne
      · exact Or.inr hq
    obtain ⟨Y, u⟩ := q
    simp only at hpq; subst hpq
    exact hn _ (.merge R t pre post X Y x hs hq' hfresh)
  refine ⟨ht, fun p hp => ?_, key⟩
  obtain ⟨x, hx⟩ := hs p hp
  refine ⟨x, hx, ?_⟩
  refine Classical.byContradiction fun hxt => ?_
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hp
  obtain ⟨X, _⟩ := p
  simp only at hx; subst hx
  apply hn _ (.drop R t pre post X x hs hxt fun r hr hrx => ?_)
  have hr' : r ∈ pre ++ (X, .var x) :: post := by
    simp only [List.mem_append, List.mem_cons] at hr ⊢; rcases hr with hr | hr <;> simp [hr]
  obtain ⟨y, hy⟩ := hs r hr'
  rw [hy] at hrx; simp [Term.vars] at hrx; subst hrx
  have := key _ hr' _ (List.mem_append_right _ (List.mem_cons_self ..)) hy
  -- `r` has the same variable as `(X, x)`, hence the same recipe variable: it is a
  -- duplicate of `(X, x)` in `pre ++ post`, contradicting distinctness
  obtain ⟨Z, w⟩ := r
  simp only at this hy; subst this hy
  unfold Side.Distinct at hd
  simp only [List.map_append, List.map_cons] at hd
  have := List.nodup_append.1 hd
  simp only [List.mem_append] at hr
  rcases hr with hr | hr
  · exact this.2.2 _ (List.mem_map_of_mem hr) _ (List.mem_cons_self ..) rfl
  · exact (List.nodup_cons.1 this.2.1).1 (List.mem_map_of_mem (f := Prod.fst) hr)

/-! ### Distinctness helpers -/

theorem Side.distinct_remove {pre post : Side F} {p : Nat × Term F}
    (h : (pre ++ p :: post).Distinct) : (pre ++ post).Distinct := by
  unfold Side.Distinct at *
  simp only [List.map_append, List.map_cons] at h ⊢
  exact List.nodup_append.2 ⟨(List.nodup_append.1 h).1, (List.nodup_cons.1 (List.nodup_append.1 h).2.1).2,
    fun a ha b hb => (List.nodup_append.1 h).2.2 a ha b (List.mem_cons_of_mem _ hb)⟩

theorem Side.distinct_append {Δ₁ Δ₂ : Side F} (h₁ : Δ₁.Distinct) (h₂ : Δ₂.Distinct)
    (hd : ∀ p ∈ Δ₁, ∀ q ∈ Δ₂, p.1 ≠ q.1) : (Δ₁ ++ Δ₂).Distinct := by
  unfold Side.Distinct at *
  rw [List.map_append]
  refine List.nodup_append.2 ⟨h₁, h₂, fun a ha b hb => ?_⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
  exact hd p hp q hq


/-! ### Preservation -/

theorem Update.wf {ch : RecipeChoice F} {kb kb' : KB F} {f : DFact F} (hu : Update ch kb f kb')
    (hkb : kb.WF) (hd : f.side.Distinct) (hsep : f.Sep) : kb'.WF := by
  have hdist := hu.distinct hkb.distinct hd
  cases hu with
  | useful hs hng f' hc =>
    have hstar := hc.1
    have hsep' : f'.Sep := by
      clear hc hdist; induction hstar with
      | refl => exact hsep
      | tail _ h ih => exact h.sep ih
    have hsol : f'.Solved := by
      clear hc hdist hsep' hsep; induction hstar with
      | refl => exact hs
      | tail _ h ih => exact h.solved ih
    refine ⟨hdist, ?_, ?_, hkb.distinctE, hkb.sepE⟩
    · intro g hg; simp only [List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact hsep'
      · exact hkb.sepD g hg
    · intro g hg hgs; simp only [List.mem_cons] at hg
      rcases hg with rfl | hg
      · refine canon_of_normal hgs (hdist g (List.mem_cons_self ..)) hc.2 fun y hy => hng ?_
        rw [← hstar.canon_t, hy]; exact ⟨_, .var y⟩
      · exact hkb.canon g hg hgs
  | redundant hs _ hg =>
    refine ⟨hdist, hkb.sepD, hkb.canon, ?_, ?_⟩
    · intro e he; simp only [List.mem_cons] at he
      rcases he with rfl | he
      · simp [Side.Distinct]
      · exact hkb.distinctE e he
    · intro e he; simp only [List.mem_cons] at he
      rcases he with rfl | he
      · intro z _ ⟨p, hp, _⟩; simp at hp
      · exact hkb.sepE e he
  | unsolved hs =>
    refine ⟨hdist, ?_, ?_, hkb.distinctE, hkb.sepE⟩
    · intro g hg; simp only [List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact hsep
      · exact hkb.sepD g hg
    · intro g hg hgs; simp only [List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact absurd hgs hs
      · exact hkb.canon g hg hgs

theorem UpdateAll.wf {ch : RecipeChoice F} {kb kb' : KB F} {fs : List (DFact F)}
    (hu : UpdateAll ch kb fs kb') (hkb : kb.WF) (hfs : ∀ f ∈ fs, f.side.Distinct ∧ f.Sep) :
    kb'.WF := by
  induction hu with
  | nil => exact hkb
  | cons h _ ih =>
    exact ih (h.wf hkb (hfs _ (by simp)).1 (hfs _ (by simp)).2) (fun f hf => hfs f (by simp [hf]))

theorem MemRen.wf {kb : KB F} (hkb : kb.WF) {f : DFact F} (h : MemRen f kb.facts) :
    f.side.Distinct ∧ f.Sep := by
  obtain ⟨g, hg, π, hπ, rfl⟩ := h
  exact ⟨Side.distinct_rename hπ (hkb.distinct g hg), DFact.sep_rename (hkb.sepD g hg) hπ⟩

theorem EFact.sep_rename {e : EFact F} (he : e.Sep) {π : Nat → Nat} (hπ : Bijective π) :
    (e.rename π).Sep := by
  intro z hr ht
  have hR : ∃ y, e.RV y ∧ z = π y := by
    rcases hr with h | h | ⟨p, hp, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := vars_ren h; exact ⟨y, Or.inl hy, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := vars_ren h; exact ⟨y, Or.inr (Or.inl hy), rfl⟩
    · simp only [EFact.rename, Side.rename, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact ⟨q.1, Or.inr (Or.inr ⟨q, hq, rfl⟩), rfl⟩
  have hT : ∃ y, e.TV y ∧ z = π y := by
    obtain ⟨p, hp, h⟩ := ht
    simp only [EFact.rename, Side.rename, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨y, hy, rfl⟩ := vars_ren h
    exact ⟨y, ⟨q, hq, hy⟩, rfl⟩
  obtain ⟨y₁, h₁, rfl⟩ := hR
  obtain ⟨y₂, h₂, e'⟩ := hT
  rw [hπ.injective e'] at h₁
  exact he _ h₁ h₂

theorem EMemRen.wf {kb : KB F} (hkb : kb.WF) {e : EFact F} (h : EMemRen e kb.eqs) :
    e.side.Distinct ∧ e.Sep := by
  obtain ⟨g, hg, π, hπ, rfl⟩ := h
  exact ⟨Side.distinct_rename hπ (hkb.distinctE g hg), EFact.sep_rename (hkb.sepE g hg) hπ⟩

theorem side_mem_app {A B : Side F} {σ : Nat → Term F} {p : Nat × Term F}
    (hp : p ∈ A.subst σ ++ B.subst σ) :
    (∃ q ∈ A, p = (q.1, q.2.subst σ)) ∨ (∃ q ∈ B, p = (q.1, q.2.subst σ)) := by
  rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  · exact Or.inl ⟨q, hq, rfl⟩
  · exact Or.inr ⟨q, hq, rfl⟩

theorem side_subst_vars {Δ : Side F} {σ : Nat → Term F} {z : Nat}
    (h : ∃ p ∈ Δ.subst σ, p.2.vars z) : ∃ p ∈ Δ, (p.2.subst σ).vars z := by
  obtain ⟨p, hp, h⟩ := h
  simp only [Side.subst, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact ⟨q, hq, h⟩

theorem side_subst_keys {Δ : Side F} {σ : Nat → Term F} {z : Nat}
    (h : ∃ p ∈ Δ.subst σ, p.1 = z) : ∃ p ∈ Δ, p.1 = z := by
  obtain ⟨p, hp, h⟩ := h
  simp only [Side.subst, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact ⟨q, hq, h⟩

/-- The fact produced by Narrowing has distinct recipe variables and is separated. -/
theorem narrowing_fact_wf {R : RewriteSystem F} {f : DFact F} (hfd : f.side.Distinct)
    (hfs : f.Sep) {C : Ctx F} {t l r : Term F} (hft : f.t = C.fill t) (hlr : (l, r) ∈ R.rules)
    {σ : Nat → Term F} (hσ : IsMGU σ l t) (hdisj : ∀ x, f.Vars x → ¬ l.vars x) :
    (⟨f.R, (C.fill r).subst σ, f.side.subst σ⟩ : DFact F).side.Distinct ∧
      (⟨f.R, (C.fill r).subst σ, f.side.subst σ⟩ : DFact F).Sep := by
  refine ⟨Side.distinct_subst _ hfd, ?_⟩
  -- term variables come from those of `f` and of `l`
  unfold DFact.Sep
  apply sep_combine (RV₁ := f.RV) (TV₁ := f.TV) (RV₂ := fun _ => False) (TV₂ := l.vars)
    hfs (fun _ h => h.elim) ?_ (fun z h => Or.inl (by
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (side_subst_keys h))) ?_
  · intro z h1 h2
    rcases h2 with h2 | h2
    · exact h2
    · exact hdisj z (DFact.vars_iff.2 h1) h2
  · intro z hz
    have tvars : ∀ u : Term F, (u.subst σ).vars z → u.vars z ∨ l.vars z ∨ t.vars z :=
      fun u h => vars_subst_mgu hσ h
    have ht_in : t.vars z → f.TV z := fun h => Or.inl (by rw [hft]; exact Ctx.fill_occ h)
    rcases hz with h | h
    · rcases tvars _ h with h | h | h
      · rcases vars_fill (u' := t) h with h | h
        · exact Or.inl (Or.inl (by rw [hft]; exact h))
        · exact Or.inr ((R.varsRhs _ hlr) z h)
      · exact Or.inr h
      · exact Or.inl (ht_in h)
    · obtain ⟨p, hp, h⟩ := side_subst_vars h
      rcases tvars _ h with h | h | h
      · exact Or.inl (Or.inr ⟨p, hp, h⟩)
      · exact Or.inr h
      · exact Or.inl (ht_in h)

/-- The fact produced by F-Solving has distinct recipe variables and is separated. -/
theorem fSolving_fact_wf {f₁ f₂ : DFact F} (hd₁ : f₁.side.Distinct) (hs₁ : f₁.Sep)
    (hd₂ : f₂.side.Distinct) (hsp₂ : f₂.Sep) {pre post : Side F} {X : Nat} {u : Term F}
    (hside : f₁.side = pre ++ (X, u) :: post) {σ : Nat → Term F} (hσ : IsMGU σ f₂.t u)
    (hdisj : ∀ x, f₁.Vars x → ¬ f₂.Vars x) :
    (⟨f₁.R.subst (Term.upd Term.idS X f₂.R), f₁.t.subst σ,
        Side.subst σ (pre ++ post) ++ f₂.side.subst σ⟩ : DFact F).side.Distinct ∧
      (⟨f₁.R.subst (Term.upd Term.idS X f₂.R), f₁.t.subst σ,
        Side.subst σ (pre ++ post) ++ f₂.side.subst σ⟩ : DFact F).Sep := by
  have hmem : ∀ p ∈ pre ++ post, p ∈ f₁.side := fun p hp => hside ▸ mem_of_mem_remove hp
  refine ⟨?_, ?_⟩
  · rw [hside] at hd₁
    refine Side.distinct_append (Side.distinct_subst _ (Side.distinct_remove hd₁))
      (Side.distinct_subst _ hd₂) fun p hp q hq e => ?_
    obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact hdisj p'.1 (Or.inr (Or.inr ⟨p', hmem p' hp', Or.inl rfl⟩))
      (Or.inr (Or.inr ⟨q', hq', Or.inl e.symm⟩))
  · unfold DFact.Sep
    apply sep_combine (RV₁ := f₁.RV) (TV₁ := f₁.TV) (RV₂ := f₂.RV) (TV₂ := f₂.TV) hs₁ hsp₂
      (fun z h1 h2 => hdisj z (DFact.vars_iff.2 h1) (DFact.vars_iff.2 h2))
    · intro z hz
      rcases hz with h | h
      · rcases vars_subst_upd_idS h with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
      · obtain ⟨p, hp, rfl⟩ := h
        rcases side_mem_app hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
        · exact Or.inl (Or.inr ⟨q, hmem q hq, rfl⟩)
        · exact Or.inr (Or.inr ⟨q, hq, rfl⟩)
    · intro z hz
      have hu_in : u.vars z → f₁.TV z := fun h => Or.inr ⟨(X, u), by rw [hside]; simp, h⟩
      have tv : ∀ v : Term F, (v.subst σ).vars z → v.vars z ∨ f₁.TV z ∨ f₂.TV z := by
        intro v h
        rcases vars_subst_mgu hσ h with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inl (hu_in h))
      rcases hz with h | h
      · rcases tv _ h with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl h
        · exact Or.inr h
      · obtain ⟨p, hp, h⟩ := h
        replace hp := side_mem_app hp
        rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
        · rcases tv _ h with h | h | h
          · exact Or.inl (Or.inr ⟨q, hmem q hq, h⟩)
          · exact Or.inl h
          · exact Or.inr h
        · rcases tv _ h with h | h | h
          · exact Or.inr (Or.inr ⟨q, hq, h⟩)
          · exact Or.inl h
          · exact Or.inr h

theorem SatStep.wf {R : RewriteSystem F} {ch : RecipeChoice F} {kb kb' : KB F}
    (hstep : SatStep R ch kb kb') (hkb : kb.WF) : kb'.WF := by
  cases hstep with
  | narrowing f hf hs C t hft htv l r hlr σ hσ hdisj hu =>
    obtain ⟨hfd, hfs⟩ := MemRen.wf hkb hf
    obtain ⟨h1, h2⟩ := narrowing_fact_wf hfd hfs hft hlr hσ hdisj
    exact hu.wf hkb h1 h2
  | fSolving f₁ f₂ h₁ h₂ hs₂ pre post X u hside hX huv σ hσ hdisj hu =>
    obtain ⟨hd₁, hs₁⟩ := MemRen.wf hkb h₁
    obtain ⟨hd₂, hsp₂⟩ := MemRen.wf hkb h₂
    obtain ⟨h1, h2⟩ := fSolving_fact_wf hd₁ hs₁ hd₂ hsp₂ hside hσ hdisj
    exact hu.wf hkb h1 h2
  | unifying f₁ f₂ h₁ h₂ hs₁ hs₂ σ hσ hdisj =>
    obtain ⟨hd₁, hsp₁⟩ := MemRen.wf hkb h₁
    obtain ⟨hd₂, hsp₂⟩ := MemRen.wf hkb h₂
    refine ⟨hkb.distinct, hkb.sepD, hkb.canon, ?_, ?_⟩
    · intro e he; simp only [List.mem_cons] at he
      rcases he with rfl | he
      · refine Side.distinct_append (Side.distinct_subst _ hd₁) (Side.distinct_subst _ hd₂)
          fun p hp q hq e => ?_
        obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
        obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
        exact hdisj p'.1 (Or.inr (Or.inr ⟨p', hp', Or.inl rfl⟩))
          (Or.inr (Or.inr ⟨q', hq', Or.inl e.symm⟩))
      · exact hkb.distinctE e he
    · intro e he; simp only [List.mem_cons] at he
      rcases he with rfl | he
      · unfold EFact.Sep
        apply sep_combine (RV₁ := f₁.RV) (TV₁ := f₁.TV) (RV₂ := f₂.RV) (TV₂ := f₂.TV) hsp₁ hsp₂
          (fun z h1 h2 => hdisj z (DFact.vars_iff.2 h1) (DFact.vars_iff.2 h2))
        · intro z hz
          rcases hz with h | h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl h)
          · obtain ⟨p, hp, rfl⟩ := h
            replace hp := side_mem_app hp
            rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
            · exact Or.inl (Or.inr ⟨q, hq, rfl⟩)
            · exact Or.inr (Or.inr ⟨q, hq, rfl⟩)
        · intro z ⟨p, hp, h⟩
          replace hp := side_mem_app hp
          have tv : ∀ v : Term F, (v.subst σ).vars z → v.vars z ∨ f₁.TV z ∨ f₂.TV z := by
            intro v h
            rcases vars_subst_mgu hσ h with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inl (Or.inl h))
          rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
          · rcases tv _ h with h | h | h
            · exact Or.inl (Or.inr ⟨q, hq, h⟩)
            · exact Or.inl h
            · exact Or.inr h
          · rcases tv _ h with h | h | h
            · exact Or.inr (Or.inr ⟨q, hq, h⟩)
            · exact Or.inl h
            · exact Or.inr h
      · exact hkb.sepE e he
  | eSolving e f he hf hs pre post Y s hside hY hsv σ hσ hdisj =>
    obtain ⟨hde, hspe⟩ := EMemRen.wf hkb he
    obtain ⟨hdf, hspf⟩ := MemRen.wf hkb hf
    have hmem : ∀ p ∈ pre ++ post, p ∈ e.side := fun p hp => hside ▸ mem_of_mem_remove hp
    refine ⟨hkb.distinct, hkb.sepD, hkb.canon, ?_, ?_⟩
    · intro e' he'; simp only [List.mem_cons] at he'
      rcases he' with rfl | he'
      · rw [hside] at hde
        refine Side.distinct_append (Side.distinct_subst _ (Side.distinct_remove hde))
          (Side.distinct_subst _ hdf) fun p hp q hq e' => ?_
        obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
        obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
        exact hdisj p'.1 (Or.inr (Or.inr ⟨p', hmem p' hp', Or.inl rfl⟩))
          (Or.inr (Or.inr ⟨q', hq', Or.inl e'.symm⟩))
      · exact hkb.distinctE e' he'
    · intro e' he'; simp only [List.mem_cons] at he'
      rcases he' with rfl | he'
      · unfold EFact.Sep
        apply sep_combine (RV₁ := e.RV) (TV₁ := e.TV) (RV₂ := f.RV) (TV₂ := f.TV) hspe hspf
          (fun z h1 h2 => hdisj z (EFact.vars_iff.2 h1) (DFact.vars_iff.2 h2))
        · intro z hz
          rcases hz with h | h | h
          · rcases vars_subst_upd_idS h with h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inr (Or.inl h)
          · rcases vars_subst_upd_idS h with h | h
            · exact Or.inl (Or.inr (Or.inl h))
            · exact Or.inr (Or.inl h)
          · obtain ⟨p, hp, rfl⟩ := h
            replace hp := side_mem_app hp
            rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
            · exact Or.inl (Or.inr (Or.inr ⟨q, hmem q hq, rfl⟩))
            · exact Or.inr (Or.inr ⟨q, hq, rfl⟩)
        · intro z ⟨p, hp, h⟩
          have hs_in : s.vars z → e.TV z := fun h => ⟨(Y, s), by rw [hside]; simp, h⟩
          have tv : ∀ v : Term F, (v.subst σ).vars z → v.vars z ∨ e.TV z ∨ f.TV z := by
            intro v h
            rcases vars_subst_mgu hσ h with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl (hs_in h))
            · exact Or.inr (Or.inr (Or.inl h))
          replace hp := side_mem_app hp
          rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
          · rcases tv _ h with h | h | h
            · exact Or.inl ⟨q, hmem q hq, h⟩
            · exact Or.inl h
            · exact Or.inr h
          · rcases tv _ h with h | h | h
            · exact Or.inr (Or.inr ⟨q, hq, h⟩)
            · exact Or.inl h
            · exact Or.inr h
      · exact hkb.sepE e' he'

theorem symFact_sep (f : F) (k : Nat) : (symFact f k).Sep := by
  intro z hr ht
  have even : ∃ i, z = 2 * i := by
    rcases hr with h | ⟨p, hp, rfl⟩
    · simp only [symFact, Term.vars, Term.occ_app, List.mem_map] at h
      obtain ⟨_, ⟨i, _, rfl⟩, h⟩ := h; simp at h; exact ⟨i, h⟩
    · simp only [symFact, List.mem_map] at hp
      obtain ⟨i, _, rfl⟩ := hp; exact ⟨i, rfl⟩
  have odd : ∃ i, z = 2 * i + 1 := by
    rcases ht with h | ⟨p, hp, h⟩
    · simp only [symFact, Term.vars, Term.occ_app, List.mem_map] at h
      obtain ⟨_, ⟨i, _, rfl⟩, h⟩ := h; simp at h; exact ⟨i, h⟩
    · simp only [symFact, List.mem_map] at hp
      obtain ⟨i, _, rfl⟩ := hp; simp [Term.vars] at h; exact ⟨i, h⟩
  obtain ⟨i, rfl⟩ := even
  obtain ⟨j, hj⟩ := odd
  omega

/-- Reachable knowledge bases are well formed. -/
theorem reachable_wf {R : RewriteSystem F} {ch : RecipeChoice F} {sig : Signature F}
    {ϕ : Frame F} {kb₀ kb : KB F} (hinit : Init ch sig ϕ kb₀) (hsat : SatStar R ch kb₀ kb) :
    kb.WF := by
  have h0 : kb₀.WF := hinit.wf ⟨by simp [KB.Distinct], by simp, by simp, by simp, by simp⟩ (by
    intro f hf
    simp only [initFacts, List.mem_append, List.mem_map] at hf
    rcases hf with (⟨w, _, rfl⟩ | ⟨n, _, rfl⟩) | ⟨g, _, rfl⟩
    · refine ⟨by simp [Side.Distinct], fun z hr ht => ?_⟩
      rcases ht with h | ⟨p, hp, _⟩
      · obtain ⟨n, hn⟩ := ϕ.ground w _ h; cases hn
      · simp at hp
    · refine ⟨by simp [Side.Distinct], fun z hr ht => ?_⟩
      rcases ht with h | ⟨p, hp, _⟩
      · simp [Term.vars] at h
      · simp at hp
    · exact ⟨symFact_distinct g _, symFact_sep g _⟩)
  induction hsat with
  | refl => exact h0
  | tail _ hs ih => exact hs.wf ih

/-! ### Solving a ground side condition (rules F-Solving′ and E-Solving′) -/

theorem isMGU_idS (u : Term F) : IsMGU Term.idS u u :=
  ⟨rfl, fun θ _ => ⟨θ, fun x => by rw [Term.idS, Term.subst_var]⟩, fun _ _ _ => rfl,
    fun x hx y hy => by
      have : y = x := by simpa [Term.idS, Term.vars] using hy
      subst this; exact hx, fun x => by rw [Term.idS, Term.subst_var]⟩

theorem Side.subst_idS (Δ : Side F) : Side.subst Term.idS Δ = Δ := by
  simp [Side.subst, Term.subst_id]

/-- The fact produced by F-Solving′ is well formed (`N` is a recipe whose variables do not
occur in `f₁`). -/
theorem gSolving_fact_wf {f₁ : DFact F} (hd₁ : f₁.side.Distinct) (hs₁ : f₁.Sep)
    {pre post : Side F} {X : Nat} {u N : Term F} (hside : f₁.side = pre ++ (X, u) :: post)
    (hug : u.Ground) (hdisj : ∀ x, f₁.Vars x → ¬ N.vars x) :
    (⟨f₁.R.subst (Term.upd Term.idS X N), f₁.t, pre ++ post⟩ : DFact F).side.Distinct ∧
      (⟨f₁.R.subst (Term.upd Term.idS X N), f₁.t, pre ++ post⟩ : DFact F).Sep := by
  have h := fSolving_fact_wf (f₂ := ⟨N, u, []⟩) hd₁ hs₁ (by simp [Side.Distinct])
    (fun z _ h => by
      rcases h with h | ⟨p, hp, _⟩
      · exact Term.ground_noVars hug z h
      · simp at hp) hside (isMGU_idS u)
    (fun x hx h => by
      rcases h with h | h | ⟨p, hp, _⟩
      · exact hdisj x hx h
      · exact Term.ground_noVars hug x h
      · simp at hp)
  simpa [Side.subst_idS, Term.subst_id, Side.subst] using h

end CK
