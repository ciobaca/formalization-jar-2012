import ComputingKnowledge.Reduction

/-!
# Appendix A.3 — auxiliary results for Theorem 1 (`⇒`)

* recipes of reachable knowledge bases are terms over the signature;
* knowledge bases only grow during saturation, and the facts of `Init(ϕ)` stay generated;
* every recipe `M` over the signature has a recipe `N` generating `Mϕ` with `E ⊨ M ∼ N`,
  provided its names are free names of `ϕ`;
* names that do not occur in `ϕ` are handled by replacing them by fresh variables, which
  Propositions 1 and 2 support (they hold for non-ground terms).
-/

namespace CK

variable {F : Type}

open Classical

/-! ### Recipes are terms over the signature -/

section OverSig

variable {sig : Signature F}

def KB.OverSig (sig : Signature F) (kb : KB F) : Prop :=
  (∀ f ∈ kb.facts, sig.Over f.R) ∧ (∀ e ∈ kb.eqs, sig.Over e.U ∧ sig.Over e.V)

theorem Gen.over {Fs : List (DFact F)} {N u : Term F} (h : Gen Fs N u)
    (hF : ∀ f ∈ Fs, sig.Over f.R) : sig.Over N := by
  induction h with
  | var x => exact .atom _
  | fact f hf hs σ ρ gu hρ hgen ih1 ih2 =>
    apply (hF f hf).subst
    intro X _
    by_cases hk : ∃ p ∈ f.side, p.1 = X
    · obtain ⟨p, hp, rfl⟩ := hk; exact ih2 p hp
    · exact ih1 X fun p hp e => hk ⟨p, hp, e⟩

theorem over_ren {t : Term F} (h : sig.Over t) (π : Nat → Nat) : sig.Over (t.subst (Term.ren π)) :=
  h.subst fun _ _ => .atom _

theorem over_upd {t u : Term F} (h : sig.Over t) (hu : sig.Over u) (X : Nat) :
    sig.Over (t.subst (Term.upd Term.idS X u)) := by
  apply h.subst
  intro Y _
  by_cases hY : Y = X
  · rw [hY, Term.upd_same]; exact hu
  · rw [Term.upd_other _ _ hY]; exact .atom _

theorem toSubst_solved_var {Δ : Side F} (hs : Δ.Solved) (X : Nat) : ∃ y, Δ.toSubst X = .var y := by
  unfold Side.toSubst
  cases h : Δ.lookup X with
  | none => exact ⟨X, rfl⟩
  | some u =>
    obtain ⟨p, hp, hpX⟩ : ∃ p ∈ Δ, p.2 = u := by
      clear hs
      induction Δ with
      | nil => simp at h
      | cons q Δ ih =>
        obtain ⟨Y, v⟩ := q
        by_cases hXY : X = Y
        · subst hXY; simp at h; exact ⟨_, List.mem_cons_self .., h⟩
        · have : (X == Y) = false := by simpa using hXY
          simp only [List.lookup, this] at h
          obtain ⟨p, hp, e⟩ := ih h
          exact ⟨p, List.mem_cons_of_mem _ hp, e⟩
    obtain ⟨y, hy⟩ := hs p hp
    exact ⟨y, by rw [← hpX, hy]⟩

theorem CanonStep.over {f g : DFact F} (h : CanonStep f g) (hf : sig.Over f.R) : sig.Over g.R := by
  cases h with
  | merge R t pre post Xi Xj x hs hj hfresh => exact over_upd hf (.atom _) Xi
  | drop => exact hf

theorem Update.overSig {ch : RecipeChoice F} {kb kb' : KB F} {f : DFact F}
    (hu : Update ch kb f kb') (hkb : kb.OverSig sig) (hf : sig.Over f.R) : kb'.OverSig sig := by
  cases hu with
  | useful hs hng f' hc =>
    have hf' : sig.Over f'.R := by
      have hstar := hc.1
      clear hc
      induction hstar with
      | refl => exact hf
      | tail _ h ih => exact h.over ih
    refine ⟨fun g hg => ?_, hkb.2⟩
    rcases List.mem_cons.1 hg with rfl | hg
    · exact hf'
    · exact hkb.1 g hg
  | redundant hs hd hg =>
    refine ⟨hkb.1, fun e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · refine ⟨hg.over hkb.1, hf.subst fun X _ => ?_⟩
      obtain ⟨y, hy⟩ := toSubst_solved_var hs X
      rw [hy]; exact .atom _
    · exact hkb.2 e he
  | unsolved hs =>
    refine ⟨fun g hg => ?_, hkb.2⟩
    rcases List.mem_cons.1 hg with rfl | hg
    · exact hf
    · exact hkb.1 g hg

theorem UpdateAll.overSig {ch : RecipeChoice F} {kb kb' : KB F} {fs : List (DFact F)}
    (hu : UpdateAll ch kb fs kb') (hkb : kb.OverSig sig) (hfs : ∀ f ∈ fs, sig.Over f.R) :
    kb'.OverSig sig := by
  induction hu with
  | nil => exact hkb
  | cons h _ ih =>
    exact ih (h.overSig hkb (hfs _ (by simp))) (fun f hf => hfs f (by simp [hf]))

theorem MemRen.over {Fs : List (DFact F)} (hF : ∀ f ∈ Fs, sig.Over f.R) {f : DFact F}
    (h : MemRen f Fs) : sig.Over f.R := by
  obtain ⟨g, hg, π, _, rfl⟩ := h
  exact over_ren (hF g hg) π

theorem SatStep.overSig {R : RewriteSystem F} {ch : RecipeChoice F} {kb kb' : KB F}
    (hstep : SatStep R ch kb kb') (hkb : kb.OverSig sig) : kb'.OverSig sig := by
  cases hstep with
  | narrowing f hf hs C t hft htv l r hlr σ hσ hdisj hu =>
    exact hu.overSig hkb (MemRen.over (f := f) hkb.1 hf)
  | fSolving f₁ f₂ h₁ h₂ hs₂ pre post X u hside hX huv σ hσ hdisj hu =>
    exact hu.overSig hkb (over_upd (MemRen.over hkb.1 h₁) (MemRen.over hkb.1 h₂) X)
  | unifying f₁ f₂ h₁ h₂ hs₁ hs₂ σ hσ hdisj =>
    refine ⟨hkb.1, fun e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨MemRen.over hkb.1 h₁, MemRen.over hkb.1 h₂⟩
    · exact hkb.2 e he
  | eSolving e f he hf hs pre post Y s hside hY hsv σ hσ hdisj =>
    refine ⟨hkb.1, fun e' he' => ?_⟩
    rcases List.mem_cons.1 he' with rfl | he'
    · obtain ⟨g, hg, π, _, rfl⟩ := he
      have := hkb.2 g hg
      exact ⟨over_upd (over_ren this.1 π) (MemRen.over hkb.1 hf) Y,
        over_upd (over_ren this.2 π) (MemRen.over hkb.1 hf) Y⟩
    · exact hkb.2 e' he'

theorem symFact_over {f : F} (hf : f ∈ sig.syms) : sig.Over (symFact f (sig.ar f)).R :=
  .app f _ hf (by simp) (fun t ht => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 ht; exact .atom _)

theorem initFacts_over (ϕ : Frame F) : ∀ f ∈ initFacts sig ϕ, sig.Over f.R := by
  intro f hf
  simp only [initFacts, List.mem_append, List.mem_map] at hf
  rcases hf with (⟨w, _, rfl⟩ | ⟨n, _, rfl⟩) | ⟨g, hg, rfl⟩
  · exact .atom _
  · exact .atom _
  · exact symFact_over hg

/-- The recipes of a reachable knowledge base are terms over the signature. -/
theorem reachable_overSig {R : RewriteSystem F} {ch : RecipeChoice F} {ϕ : Frame F}
    {kb₀ kb : KB F} (hinit : Init ch sig ϕ kb₀) (hsat : SatStar R ch kb₀ kb) : kb.OverSig sig := by
  have h0 : kb₀.OverSig sig :=
    UpdateAll.overSig hinit ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
      (initFacts_over ϕ)
  induction hsat with
  | refl => exact h0
  | tail _ hs ih => exact hs.overSig ih

end OverSig

/-! ### Knowledge bases only grow -/

/-- `kb ≤ kb'`: every fact and equation of `kb` is in `kb'`. -/
def KB.Le (kb kb' : KB F) : Prop :=
  (∀ f ∈ kb.facts, f ∈ kb'.facts) ∧ (∀ e ∈ kb.eqs, e ∈ kb'.eqs)

theorem KB.Le.refl (kb : KB F) : kb.Le kb := ⟨fun _ h => h, fun _ h => h⟩

theorem KB.Le.trans {a b c : KB F} (h1 : a.Le b) (h2 : b.Le c) : a.Le c :=
  ⟨fun f h => h2.1 f (h1.1 f h), fun e h => h2.2 e (h1.2 e h)⟩

theorem Update.le {ch : RecipeChoice F} {kb kb' : KB F} {f : DFact F} (hu : Update ch kb f kb') :
    kb.Le kb' := by
  cases hu with
  | useful => exact ⟨fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩
  | redundant => exact ⟨fun _ h => h, fun _ h => List.mem_cons_of_mem _ h⟩
  | unsolved => exact ⟨fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩

theorem SatStep.le {R : RewriteSystem F} {ch : RecipeChoice F} {kb kb' : KB F}
    (h : SatStep R ch kb kb') : kb.Le kb' := by
  cases h with
  | narrowing f hf hs C t hft htv l r hlr σ hσ hdisj hu => exact hu.le
  | fSolving f₁ f₂ h₁ h₂ hs₂ pre post X u hside hX huv σ hσ hdisj hu => exact hu.le
  | unifying => exact ⟨fun _ h => h, fun _ h => List.mem_cons_of_mem _ h⟩
  | eSolving => exact ⟨fun _ h => h, fun _ h => List.mem_cons_of_mem _ h⟩

theorem SatStar.le {R : RewriteSystem F} {ch : RecipeChoice F} {kb kb' : KB F}
    (h : SatStar R ch kb kb') : kb.Le kb' := by
  induction h with
  | refl => exact KB.Le.refl _
  | tail _ h ih => exact ih.trans h.le

theorem Gen.mono {Fs Fs' : List (DFact F)} (hsub : ∀ f ∈ Fs, f ∈ Fs') {N u : Term F}
    (h : Gen Fs N u) : Gen Fs' N u := by
  induction h with
  | var x => exact .var x
  | fact f hf hs σ ρ gu hρ hgen ih1 ih2 =>
    exact .fact f (hsub f hf) hs σ ρ gu ih1 ih2

theorem EqCons.mono {E E' : List (EFact F)} (hsub : ∀ e ∈ E, e ∈ E') {M N : Term F}
    (h : EqCons E M N) : EqCons E' M N := by
  induction h with
  | inst e he hs hd θ => exact .inst e (hsub e he) hs hd θ
  | refl M => exact .refl M
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cong C _ ih => exact .cong C ih

/-! ### The facts of `Init(ϕ)` stay generated -/

/-- `f` is covered by `kb`: some recipe generating its term is equal in `E` to its recipe. -/
def Covered (kb : KB F) (f : DFact F) : Prop :=
  ∃ W, Gen kb.facts W f.t ∧ EqCons kb.eqs W (f.R.subst f.side.toSubst)

theorem Covered.mono {kb kb' : KB F} (h : kb.Le kb') {f : DFact F} (hf : Covered kb f) :
    Covered kb' f := by
  obtain ⟨W, hW, hE⟩ := hf
  exact ⟨W, hW.mono h.1, hE.mono h.2⟩

theorem star_canon_self {f g : DFact F} (hf : ∀ g, ¬ CanonStep f g) (h : Star CanonStep f g) :
    g = f := by
  induction h with
  | refl => rfl
  | tail _ hs ih => subst ih; exact absurd hs (hf _)

/-- A solved fact in canonical form is covered after it is added. -/
theorem Update.covered {ch : RecipeChoice F} {kb kb' : KB F} {f : DFact F}
    (hu : Update ch kb f kb') (hs : f.Solved) (hd : f.side.Distinct)
    (hcan : ∀ g, ¬ CanonStep f g) : Covered kb' f := by
  cases hu with
  | useful _ hng f' hc =>
    rw [star_canon_self hcan hc.1]
    refine ⟨_, ?_, .refl _⟩
    have := Gen.fact (Fs := f :: kb.facts) f (List.mem_cons_self ..) hs Term.idS f.side.toSubst
      Term.idS (fun X hX => ?_) (fun p hp => ?_)
    · rwa [Term.subst_id] at this
    · rw [toSubst_of_not_key hX]; exact .var X
    · obtain ⟨x, hx⟩ := hs p hp
      obtain ⟨X, u⟩ := p
      simp only at hx; subst hx
      rw [lookup_of_mem hd hp, Term.subst_var]; exact .var x
  | redundant _ _ hg =>
    refine ⟨_, hg, ?_⟩
    have := EqCons.inst (E := ⟨ch kb.facts f, f.R.subst f.side.toSubst, []⟩ :: kb.eqs) _
      (List.mem_cons_self ..) (by simp [EFact.Solved, Side.Solved]) (by simp [Side.Distinct])
      Term.idS
    have htoS : Side.toSubst ([] : Side F) = Term.idS := by funext X; simp [Side.toSubst, Term.idS]
    simp only [htoS, Term.subst_id] at this
    exact this
  | unsolved hns => exact absurd hs hns

theorem symFact_solved (f : F) (k : Nat) : (symFact f k).Solved := by
  intro p hp
  simp only [symFact, List.mem_map] at hp
  obtain ⟨i, _, rfl⟩ := hp
  exact ⟨_, rfl⟩

theorem symFact_canon (f : F) (k : Nat) : ∀ g, ¬ CanonStep (symFact f k) g := by
  intro g h
  generalize hS : symFact f k = S at h
  cases h with
  | merge R t pre post Xi Xj x hs hj hfresh =>
    have e := congrArg DFact.side hS
    simp only [symFact] at e
    have h1 : (Xi, Term.var x) ∈ (List.range k).map fun i => ((2 * i, .var (2 * i + 1)) :
        Nat × Term F) := by rw [e]; simp
    have h2 : (Xj, Term.var x) ∈ (List.range k).map fun i => ((2 * i, .var (2 * i + 1)) :
        Nat × Term F) := by rw [e]; rcases List.mem_append.1 hj with h | h <;> simp [h]
    simp only [List.mem_map, Prod.mk.injEq, Term.atom.injEq, Atom.var.injEq] at h1 h2
    obtain ⟨i, _, rfl, hi⟩ := h1
    obtain ⟨j, _, rfl, hj'⟩ := h2
    have : j = i := by omega
    subst this
    exact hfresh _ hj rfl
  | drop R t pre post Xi x hs ht hother =>
    have e := congrArg DFact.side hS
    have et := congrArg DFact.t hS
    simp only [symFact] at e et
    have h1 : (Xi, Term.var x) ∈ (List.range k).map fun i => ((2 * i, .var (2 * i + 1)) :
        Nat × Term F) := by rw [e]; simp
    simp only [List.mem_map, Prod.mk.injEq, Term.atom.injEq, Atom.var.injEq] at h1
    obtain ⟨i, hi, rfl, rfl⟩ := h1
    apply ht
    rw [← et]
    exact Term.occ_app.2 ⟨_, List.mem_map.2 ⟨i, hi, rfl⟩, .here⟩

theorem initFact_covered {ch : RecipeChoice F} {sig : Signature F} {ϕ : Frame F}
    {kb₀ : KB F} (hinit : Init ch sig ϕ kb₀) : ∀ f ∈ initFacts sig ϕ, Covered kb₀ f := by
  have key : ∀ {kb kb' : KB F} {fs : List (DFact F)}, UpdateAll ch kb fs kb' →
      (∀ f ∈ fs, f.Solved ∧ f.side.Distinct ∧ ∀ g, ¬ CanonStep f g) →
      kb.Le kb' ∧ ∀ f ∈ fs, Covered kb' f := by
    intro kb kb' fs hu hfs
    induction hu with
    | nil kb => exact ⟨KB.Le.refl _, fun _ h => by simp at h⟩
    | cons h _ ih =>
      obtain ⟨hle, hcov⟩ := ih (fun f hf => hfs f (by simp [hf]))
      obtain ⟨h1, h2, h3⟩ := hfs _ (List.mem_cons_self ..)
      refine ⟨h.le.trans hle, fun f hf => ?_⟩
      rcases List.mem_cons.1 hf with rfl | hf
      · exact (h.covered h1 h2 h3).mono hle
      · exact hcov f hf
  refine (key hinit fun f hf => ?_).2
  have hnil : ∀ (R t : Term F), ∀ g, ¬ CanonStep ⟨R, t, []⟩ g := by
    intro R t g h
    generalize hS : (⟨R, t, []⟩ : DFact F) = S at h
    cases h <;> (have := congrArg DFact.side hS; simp at this)
  simp only [initFacts, List.mem_append, List.mem_map] at hf
  rcases hf with (⟨w, _, rfl⟩ | ⟨n, _, rfl⟩) | ⟨g, _, rfl⟩
  · exact ⟨fun _ h => by simp at h, by simp [Side.Distinct], hnil _ _⟩
  · exact ⟨fun _ h => by simp at h, by simp [Side.Distinct], hnil _ _⟩
  · exact ⟨symFact_solved _ _, symFact_distinct _ _, symFact_canon _ _⟩

theorem reachable_covered {R : RewriteSystem F} {ch : RecipeChoice F} {sig : Signature F}
    {ϕ : Frame F} {kb₀ kb : KB F} (hinit : Init ch sig ϕ kb₀) (hsat : SatStar R ch kb₀ kb) :
    ∀ f ∈ initFacts sig ϕ, Covered kb f :=
  fun f hf => (initFact_covered hinit f hf).mono hsat.le

/-! ### Generating `Mϕ` -/

theorem mem_nameList {t : Term F} {n : Nat} : n ∈ t.nameList ↔ t.names n := by
  induction t using Term.ind with
  | ha a =>
    cases a with
    | var x => simp [Term.nameList, Term.names]
    | name m => simp [Term.nameList, Term.names, eq_comm]
    | param w => simp [Term.nameList, Term.names]
  | happ f ts ih =>
    simp only [Term.nameList, List.mem_flatten, List.mem_map, Term.names, Term.occ_app]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, h⟩; exact ⟨u, hu, (ih u hu).1 h⟩
    · rintro ⟨u, hu, h⟩; exact ⟨_, ⟨u, hu, rfl⟩, (ih u hu).2 h⟩

theorem range_getD_map {α β : Type} (ts : List α) (d : α) (g : α → β) :
    (List.range ts.length).map (fun i => g (ts.getD i d)) = ts.map g := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp at h1
    simp [List.getD_eq_getElem?_getD, h1]

theorem getD_mem_or {α : Type} (ts : List α) (i : Nat) (d : α) : ts.getD i d ∈ ts ∨ ts.getD i d = d := by
  by_cases h : i < ts.length
  · left; rw [List.getD_eq_getElem?_getD]; simp [h]
  · right; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

theorem symFact_toSubst (f : F) (k : Nat) (i : Nat) (hi : i < k) :
    Side.toSubst ((List.range k).map fun i => ((2 * i, .var (2 * i + 1)) : Nat × Term F))
      (2 * i) = .var (2 * i + 1) :=
  lookup_of_mem (symFact_distinct f k)
    (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)

/-- Every recipe over the signature whose names are free names of `ϕ` (and whose
parameters are in `dom(ϕ)`) has a recipe `N` generating `Mϕ` with `E ⊨ M ∼ N`. -/
theorem gen_recipe {sig : Signature F} {ϕ : Frame F} {kb : KB F}
    (hcov : ∀ f ∈ initFacts sig ϕ, Covered kb f) {M : Term F} (hMs : sig.Over M) :
    (∀ w, M.params w → w ∈ ϕ.dom) → (∀ n, M.names n → n ∈ ϕ.freeNames) →
      ∃ N, Gen kb.facts N (ϕ.apply M) ∧ EqCons kb.eqs M N := by
  induction hMs with
  | atom a =>
    intro hp hn
    cases a with
    | var y => exact ⟨.var y, by simpa using Gen.var y, .refl _⟩
    | name m =>
      obtain ⟨W, hW, hE⟩ := hcov ⟨.name m, .name m, []⟩ (by
        simp only [initFacts, List.mem_append, List.mem_map]
        exact Or.inl (Or.inr ⟨m, hn m .here, rfl⟩))
      refine ⟨W, by simpa using hW, ?_⟩
      simpa using hE.symm
    | param w =>
      obtain ⟨W, hW, hE⟩ := hcov ⟨.param w, ϕ.sub w, []⟩ (by
        simp only [initFacts, List.mem_append, List.mem_map]
        exact Or.inl (Or.inl ⟨w, hp w .here, rfl⟩))
      refine ⟨W, by simpa using hW, ?_⟩
      simpa using hE.symm
  | app f ts hf hl hts ih =>
    intro hp hn
    have ih' : ∀ t ∈ ts, ∃ N, Gen kb.facts N (ϕ.apply t) ∧ EqCons kb.eqs t N :=
      fun t ht => ih t ht (fun w hw => hp w (.arg ht hw)) (fun n hn' => hn n (.arg ht hn'))
    let NF : Term F → Term F := fun t => if h : t ∈ ts then Classical.choose (ih' t h) else t
    have hNF : ∀ t, t ∈ ts ∨ t = .var 0 → Gen kb.facts (NF t) (ϕ.apply t) := by
      intro t ht
      by_cases h : t ∈ ts
      · simp only [NF, h, dite_true]; exact (Classical.choose_spec (ih' t h)).1
      · have : t = .var 0 := ht.resolve_left h
        subst this
        simp only [NF, h, dite_false]; simpa using Gen.var 0
    have hNFe : ∀ t ∈ ts, EqCons kb.eqs t (NF t) := by
      intro t h
      simp only [NF, h, dite_true]; exact (Classical.choose_spec (ih' t h)).2
    obtain ⟨W, hW, hE⟩ := hcov (symFact f (sig.ar f)) (by
      simp only [initFacts, List.mem_append, List.mem_map]
      exact Or.inr ⟨f, hf, rfl⟩)
    let θ : Nat → Term F := fun y => if y % 2 = 1 then NF (ts.getD (y / 2) (.var 0)) else .var y
    let σ' : Nat → Term F :=
      fun y => if y % 2 = 1 then ϕ.apply (ts.getD (y / 2) (.var 0)) else .var y
    have hθσ : ∀ y, Gen kb.facts (θ y) (σ' y) := by
      intro y
      by_cases hy : y % 2 = 1
      · simp only [θ, σ', hy, ite_true]; exact hNF _ (getD_mem_or _ _ _)
      · simp only [θ, σ', hy, ite_false]; exact .var y
    have h2i : ∀ i, (2 * i + 1) % 2 = 1 ∧ (2 * i + 1) / 2 = i := fun i => ⟨by omega, by omega⟩
    have eT : (symFact f (sig.ar f)).t.subst σ' = ϕ.apply (.app f ts) := by
      simp only [symFact, Term.subst_app, List.map_map, Frame.apply_app, ← hl]
      congr 1
      rw [← range_getD_map ts (.var 0) ϕ.apply]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp, Term.subst_var, σ', (h2i i).1, (h2i i).2, ite_true]
    have eR : ((symFact f (sig.ar f)).R.subst (symFact f (sig.ar f)).side.toSubst).subst θ =
        .app f (ts.map NF) := by
      simp only [symFact, Term.subst_app, List.map_map]
      congr 1
      rw [← hl, ← range_getD_map ts (.var 0) NF]
      apply List.map_congr_left
      intro i hi
      have hi' : i < sig.ar f := by rw [← hl]; simpa using hi
      simp only [Function.comp, Term.subst_var]
      rw [symFact_toSubst f _ i (by rw [hl]; exact hi'), Term.subst_var]
      simp only [θ, (h2i i).1, (h2i i).2, ite_true]
    have hgen := hW.subst hθσ
    rw [eT] at hgen
    refine ⟨W.subst θ, hgen, ?_⟩
    have h1 : EqCons kb.eqs (.app f ts) (.app f (ts.map NF)) := by
      have := EqCons.app_args (E := kb.eqs) f id NF ts [] hNFe
      simpa using this
    have h2 := hE.subst θ
    rw [eR] at h2
    exact h1.trans h2.symm

/-! ### Rewriting does not create atoms -/

theorem occ_fill {C : Ctx F} {u u' : Term F} {a : Atom} (h : Term.Occ a (C.fill u)) :
    Term.Occ a (C.fill u') ∨ Term.Occ a u := by
  induction C with
  | hole => exact Or.inr h
  | app f pre C post ih =>
    simp only [Ctx.fill, Term.occ_app, List.mem_append, List.mem_cons] at h ⊢
    obtain ⟨v, hv, hz⟩ := h
    rcases hv with hv | rfl | hv
    · exact Or.inl ⟨v, Or.inl hv, hz⟩
    · rcases ih hz with h | h
      · exact Or.inl ⟨_, Or.inr (Or.inl rfl), h⟩
      · exact Or.inr h
    · exact Or.inl ⟨v, Or.inr (Or.inr hv), hz⟩

theorem Step.occ {R : RewriteSystem F} {u v : Term F} (h : Step R u v) {a : Atom}
    (ha : Term.Occ a v) : Term.Occ a u := by
  cases h with
  | mk C l r σ hlr =>
    rcases occ_fill (u' := l.subst σ) ha with h | h
    · exact h
    · obtain ⟨b, hb, hab⟩ := Term.occ_bind.1 h
      obtain ⟨x, rfl⟩ := (R.onlyVars _ hlr).2 b hb
      have hl : l.vars x := R.varsRhs _ hlr x hb
      exact Ctx.fill_occ (Term.occ_bind.2 ⟨.var x, hl, hab⟩)

theorem Star.occ {R : RewriteSystem F} {u v : Term F} (h : Star (Step R) u v) {a : Atom}
    (ha : Term.Occ a v) : Term.Occ a u := by
  induction h with
  | refl => exact ha
  | tail _ h ih => exact ih (h.occ ha)

theorem star_nf {R : RewriteSystem F} {u v : Term F} (h : Star (Step R) u v)
    (hu : NormalForm R u) : v = u := by
  induction h with
  | refl => rfl
  | tail _ h ih => subst ih; exact absurd h (hu _)

theorem Star.bind {R : RewriteSystem F} (β : Atom → Term F) {u v : Term F}
    (h : Star (Step R) u v) : Star (Step R) (u.bind β) (v.bind β) := by
  induction h with
  | refl => exact .refl _
  | tail _ h ih => exact .tail ih (h.bind β)

theorem Plus.transGen {α : Type} {r : α → α → Prop} {a b : α} (h : Plus r a b) :
    Relation.TransGen (fun y x => r x y) b a := by
  induction h with
  | single h => exact .single h
  | tail _ h ih => exact Relation.TransGen.trans (r := fun y x => r x y) (.single h) ih

theorem exists_nf {R : RewriteSystem F} (hterm : Terminating R) (t : Term F) :
    ∃ u, Star (Step R) t u ∧ NormalForm R u := by
  induction t using hterm.induction with
  | _ t ih =>
    by_cases hn : NormalForm R t
    · exact ⟨t, .refl _, hn⟩
    · obtain ⟨v, hv⟩ : ∃ v, Step R t v :=
        Classical.byContradiction fun h => hn fun v hv => h ⟨v, hv⟩
      obtain ⟨u, hu, hnu⟩ := ih v hv
      exact ⟨u, Plus.star (plus_of_star_step (.refl _) hv) |>.trans hu, hnu⟩

/-- With a convergent system, every term `E`-equal to a normal form rewrites to it. -/
theorem star_of_eqE {R : RewriteSystem F} (hconv : Convergent R) {u v : Term F}
    (h : EqE R u v) (hv : NormalForm R v) : Star (Step R) u v := by
  obtain ⟨w, h1, h2⟩ := hconv.2 u v h
  rw [star_nf h2 hv] at h1; exact h1

/-! ### Hiding the names that do not occur in `ϕ` -/

/-- `n` occurs in a term of `ϕ`. -/
def InFrame (ϕ : Frame F) (n : Nat) : Prop := ∃ w ∈ ϕ.dom, (ϕ.sub w).names n

/-- Replace the names that do not occur in `ϕ` by variables: `n ↦ n + 1`. -/
noncomputable def hideAtom (ϕ : Frame F) : Atom → Term F
  | .name n => if InFrame ϕ n then .name n else .var (n + 1)
  | a => .atom a

/-- The converse substitution: `y + 1 ↦ y`. -/
def showS : Nat → Term F := fun y => if 1 ≤ y then .name (y - 1) else .var y

theorem show_hide (ϕ : Frame F) {u : Term F} (hu : ∀ x, ¬ u.vars x) :
    (u.bind (hideAtom ϕ)).subst showS = u := by
  unfold Term.subst
  rw [Term.bind_bind]
  conv => rhs; rw [← Term.bind_id u]
  apply Term.bind_congr
  intro a ha
  cases a with
  | var x => exact absurd ha (hu x)
  | name n =>
    by_cases h : InFrame ϕ n
    · simp [hideAtom, h]
    · simp [hideAtom, h, showS]
  | param w => simp [hideAtom]

theorem apply_hide (ϕ : Frame F) {M : Term F} (hp : ∀ w, M.params w → w ∈ ϕ.dom) :
    ϕ.apply (M.bind (hideAtom ϕ)) = (ϕ.apply M).bind (hideAtom ϕ) := by
  unfold Frame.apply
  rw [Term.bind_bind, Term.bind_bind]
  apply Term.bind_congr
  intro a ha
  cases a with
  | var x => simp [hideAtom]
  | name n =>
    by_cases h : InFrame ϕ n
    · simp [hideAtom, h]
    · simp [hideAtom, h]
  | param w =>
    simp only [hideAtom, Term.bind_atom, Term.paramAtom_param]
    conv => lhs; rw [← Term.bind_id (ϕ.sub w)]
    apply Term.bind_congr
    intro b hb
    obtain ⟨n, rfl⟩ := ϕ.ground w b hb
    have : InFrame ϕ n := ⟨w, hp w ha, hb⟩
    simp [hideAtom, this]

theorem names_apply {ϕ : Frame F} {M : Term F} (hp : ∀ w, M.params w → w ∈ ϕ.dom) {n : Nat}
    (h : (ϕ.apply M).names n) : M.names n ∨ InFrame ϕ n := by
  obtain ⟨b, hb, hn⟩ := Term.occ_bind.1 h
  cases b with
  | var x => simp at hn
  | name m => simp at hn; subst hn; exact Or.inl hb
  | param w => simp at hn; exact Or.inr ⟨w, hp w hb, hn⟩

theorem apply_noVars {ϕ : Frame F} {M : Term F} (hM : ∀ x, ¬ M.vars x) (x : Nat) :
    ¬ (ϕ.apply M).vars x := by
  intro h
  obtain ⟨b, hb, hx⟩ := Term.occ_bind.1 h
  cases b with
  | var y => simp at hx; subst hx; exact hM _ hb
  | name m => simp at hx
  | param w => exact ϕ.sub_noVars w x hx

theorem nf_hide {R : RewriteSystem F} (ϕ : Frame F) {u : Term F} (hu : ∀ x, ¬ u.vars x)
    (hnf : NormalForm R u) : NormalForm R (u.bind (hideAtom ϕ)) := by
  intro v hv
  have := hv.bind (Term.substAtom showS)
  change Step R ((u.bind (hideAtom ϕ)).subst showS) (v.subst showS) at this
  rw [show_hide ϕ hu] at this
  exact hnf _ this

theorem vars_hide {ϕ : Frame F} {u : Term F} (hu : ∀ x, ¬ u.vars x) {y : Nat}
    (h : (u.bind (hideAtom ϕ)).vars y) : ∃ n, y = n + 1 ∧ u.names n ∧ ¬ InFrame ϕ n := by
  obtain ⟨b, hb, hy⟩ := Term.occ_bind.1 h
  cases b with
  | var x => exact absurd hb (hu x)
  | name n =>
    by_cases hn : InFrame ϕ n
    · simp [hideAtom, hn] at hy
    · simp [hideAtom, hn, Term.vars] at hy; exact ⟨n, hy, hb, hn⟩
  | param w => simp [hideAtom, Term.vars] at hy

theorem hide_over {sig : Signature F} (ϕ : Frame F) {M : Term F} (h : sig.Over M) :
    sig.Over (M.bind (hideAtom ϕ)) := by
  apply h.bind
  intro a _
  cases a with
  | var x => exact .atom _
  | name n => by_cases hn : InFrame ϕ n <;> simp [hideAtom, hn] <;> exact .atom _
  | param w => exact .atom _

/-! ### The core of Theorem 1 (`⇒`) -/

section Core

variable {R : RewriteSystem F} {ch : RecipeChoice F} {sig : Signature F} {ϕ : Frame F}
  {kb : KB F}

/-- Iterating Proposition 2: a generated term that rewrites to the normal form `u'`
yields a recipe generating `u'`, equal in `E` to the first one. -/
theorem reach_nf {opt : Option (GroundChoice F)} (hconv : Convergent R) (hwf : kb.WF)
    (hvk : kb.VarsOK) (hsat : Closed R ch opt kb) (hgch : OptOK opt) (hch : ChoiceOK ch) {u' : Term F} (hu' : NormalForm R u') :
    ∀ v, Star (Step R) v u' → ∀ N, Gen kb.facts N v →
      ∃ A, Gen kb.facts A u' ∧ EqCons kb.eqs N A := by
  intro v
  induction v using (WellFounded.transGen hconv.1).induction with
  | _ v ih =>
    intro hv N hN
    by_cases hnf : NormalForm R v
    · rw [star_nf hv hnf]; exact ⟨N, hN, .refl _⟩
    · obtain ⟨N', v', hN', hplus, hE⟩ :=
        prop2_core hwf hvk hsat hgch hch (nf_var hconv.1) _ N v (Nat.le_refl _) hN hnf
      have hv' : Star (Step R) v' u' :=
        star_of_eqE hconv ((hplus.star.conv.symm).trans hv.conv) hu'
      obtain ⟨A, hA, hE'⟩ := ih v' hplus.transGen hv' N' hN'
      exact ⟨A, hA, hE.trans hE'⟩

theorem complete_core {opt : Option (GroundChoice F)} (hconv : Convergent R) (hwf : kb.WF)
    (hvk : kb.VarsOK) (hsat : Closed R ch opt kb) (hgch : OptOK opt) (hch : ChoiceOK ch)
    (hcov : ∀ f ∈ initFacts sig ϕ, Covered kb f) {M : Term F} (hM : IsRecipe ϕ M)
    (hMs : sig.Over M) {u : Term F} (hu : Star (Step R) (ϕ.apply M) u) (hnf : NormalForm R u) :
    ∃ A, Gen kb.facts A (u.bind (hideAtom ϕ)) ∧ EqCons kb.eqs (M.bind (hideAtom ϕ)) A := by
  obtain ⟨⟨hbn, hdom⟩, hvars⟩ := hM
  have hp' : ∀ w, (M.bind (hideAtom ϕ)).params w → w ∈ ϕ.dom := by
    intro w hw
    obtain ⟨b, hb, hw⟩ := Term.occ_bind.1 hw
    cases b with
    | var x => simp [hideAtom, Term.params] at hw
    | name n => by_cases hn : InFrame ϕ n <;> simp [hideAtom, hn] at hw
    | param v => simp [hideAtom] at hw; subst hw; exact hdom _ hb
  have hn' : ∀ n, (M.bind (hideAtom ϕ)).names n → n ∈ ϕ.freeNames := by
    intro n hn
    obtain ⟨b, hb, hn⟩ := Term.occ_bind.1 hn
    cases b with
    | var x => simp [hideAtom] at hn
    | name m =>
      by_cases hm : InFrame ϕ m
      · simp [hideAtom, hm] at hn
        subst hn
        obtain ⟨w, hw, hmw⟩ := hm
        simp only [Frame.freeNames, List.mem_filter, List.mem_flatten, List.mem_map]
        exact ⟨⟨_, ⟨w, hw, rfl⟩, mem_nameList.2 hmw⟩, by simpa using hbn _ hb⟩
      · simp [hideAtom, hm] at hn
    | param v => simp [hideAtom] at hn
  obtain ⟨N₀, hN₀, hE₀⟩ := gen_recipe hcov (hide_over ϕ hMs) hp' hn'
  rw [apply_hide ϕ hdom] at hN₀
  have hu0 : ∀ x, ¬ u.vars x := fun x hx => apply_noVars hvars x (hu.occ hx)
  obtain ⟨A, hA, hE⟩ := reach_nf hconv hwf hvk hsat hgch hch (nf_hide ϕ hu0 hnf) _
    (hu.bind (hideAtom ϕ)) N₀ hN₀
  exact ⟨A, hA, hE₀.trans hE⟩

end Core

end CK
