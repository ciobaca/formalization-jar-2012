import ComputingKnowledge.Validity

/-!
# Auxiliary results for completeness

* Lemma 8 (in a general form): generation is stable under instantiation;
* `E ⊨` is closed under substitution and under renaming of its facts;
* canonical forms exist;
* the deduction facts of a reachable knowledge base have distinct recipe variables
  (part of Definition 3).
-/

namespace CK

variable {F : Type}

theorem Star.head {r : α → α → Prop} {a b c} (h1 : r a b) (h2 : Star r b c) : Star r a c :=
  Star.trans (.tail (.refl _) h1) h2

/-! ### Lemma 8 -/

/-- **Lemma 8**, general form: if `Fs ⊢^W t` and `Fs ⊢^{ρ y} σ y` for every variable `y`,
then `Fs ⊢^{Wρ} tσ`.  (For the variables that are not to be instantiated, take
`ρ y = σ y = y`.) -/
theorem Gen.subst {Fs : List (DFact F)} {W t : Term F} (h : Gen Fs W t) {ρ σ : Nat → Term F}
    (hρσ : ∀ y, Gen Fs (ρ y) (σ y)) : Gen Fs (W.subst ρ) (t.subst σ) := by
  induction h with
  | var x => simpa using hρσ x
  | fact f hf hs σ₀ ρ₀ gu hρ₀ hgen ihρ ih =>
    rw [Term.subst_subst, Term.subst_subst]
    refine .fact f hf hs _ _ (fun X => (gu X).subst σ) (fun X hX => ?_) (fun p hp => ?_)
    · simpa [Term.comp] using ihρ X hX
    · simpa [Term.comp, Term.subst_subst] using ih p hp

/-! ### `E ⊨` is closed under substitution -/

theorem EqCons.subst {E : List (EFact F)} {M N : Term F} (h : EqCons E M N) (θ : Nat → Term F) :
    EqCons E (M.subst θ) (N.subst θ) := by
  induction h with
  | inst e he hs hd θ' =>
    have := EqCons.inst e he hs hd (Term.comp θ' θ)
    rwa [← Term.subst_subst θ' θ (e.U.subst _), ← Term.subst_subst θ' θ (e.V.subst _)] at this
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | cong C _ ih => rw [Ctx.subst_fill, Ctx.subst_fill]; exact .cong _ ih

/-- `E ⊨ M ∼ M'` and `E ⊨ N ∼ N'`... in particular, `E ⊨` is a congruence on argument lists. -/
theorem EqCons.symm' {E : List (EFact F)} {M N : Term F} (h : EqCons E M N) : EqCons E N M := .symm h

/-! ### Canonical forms -/

theorem CanonStep.length_lt {f g : DFact F} (h : CanonStep f g) : g.side.length < f.side.length := by
  cases h <;> simp

theorem CanonStep.t_eq {f g : DFact F} (h : CanonStep f g) : g.t = f.t := by cases h <;> rfl

theorem CanonStep.side_sub {f g : DFact F} (h : CanonStep f g) : ∀ p ∈ g.side, p ∈ f.side := by
  cases h <;> intro p hp <;> simp only [List.mem_append, List.mem_cons] at hp ⊢ <;>
    rcases hp with hp | hp <;> simp [hp]

theorem Star.canon_t {f g : DFact F} (h : Star CanonStep f g) : g.t = f.t := by
  induction h with
  | refl => rfl
  | tail _ h ih => rw [h.t_eq, ih]

theorem Star.canon_side {f g : DFact F} (h : Star CanonStep f g) : ∀ p ∈ g.side, p ∈ f.side := by
  induction h with
  | refl => exact fun _ h => h
  | tail _ h ih => exact fun p hp => ih p (h.side_sub p hp)

/-- Every fact has a canonical form. -/
theorem exists_canonical (f : DFact F) : ∃ f', IsCanonical f f' := by
  by_cases h : ∃ g, CanonStep f g
  · obtain ⟨g, hg⟩ := h
    have := hg.length_lt
    obtain ⟨f', h1, h2⟩ := exists_canonical g
    exact ⟨f', Star.head hg h1, h2⟩
  · exact ⟨f, .refl _, fun g hg => h ⟨g, hg⟩⟩
termination_by f.side.length

/-! ### Renaming -/

theorem Term.ren_var_iff (π : Nat → Nat) (t : Term F) :
    (∃ x, t.subst (Term.ren π) = .var x) ↔ ∃ x, t = .var x := by
  constructor
  · rintro ⟨x, hx⟩
    cases t with
    | atom a => cases a <;> simp [Term.ren] at hx ⊢
    | app f ts => simp at hx
  · rintro ⟨x, rfl⟩; exact ⟨π x, by simp [Term.ren]⟩

theorem Side.solved_rename {Δ : Side F} {π : Nat → Nat} (h : (Δ.rename π).Solved) : Δ.Solved := by
  intro p hp
  exact (Term.ren_var_iff π p.2).1 (h _ (List.mem_map_of_mem hp))

theorem Bijective.injective {π : Nat → Nat} (h : Bijective π) {x y : Nat} (hxy : π x = π y) :
    x = y := by
  obtain ⟨π', h1, _⟩ := h
  rw [← h1 x, ← h1 y, hxy]

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hf : ∀ x y, f x = f y → x = y) {l : List α}
    (h : l.Nodup) : (l.map f).Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_map]
  exact h.imp fun hne heq => hne (hf _ _ heq)

theorem Side.distinct_rename {Δ : Side F} {π : Nat → Nat} (hπ : Bijective π) (h : Δ.Distinct) :
    (Δ.rename π).Distinct := by
  unfold Side.Distinct Side.rename at *
  rw [List.map_map]
  have : (Prod.fst ∘ fun p : Nat × Term F => (π p.1, p.2.subst (Term.ren π))) = π ∘ Prod.fst := rfl
  rw [this, ← List.map_map]
  exact nodup_map_of_inj (fun _ _ hxy => hπ.injective hxy) h

/-! ### Distinct recipe variables in reachable knowledge bases -/

/-- The recipe variables of the deduction facts are distinct. -/
def KB.Distinct (kb : KB F) : Prop := ∀ f ∈ kb.facts, f.side.Distinct

theorem Side.distinct_subst {Δ : Side F} (σ : Nat → Term F) (h : Δ.Distinct) :
    (Δ.subst σ).Distinct := by
  unfold Side.Distinct Side.subst at *; rw [List.map_map]; exact h

theorem CanonStep.distinct {f g : DFact F} (h : CanonStep f g) (hf : f.side.Distinct) :
    g.side.Distinct := by
  cases h <;>
  · unfold Side.Distinct at *
    simp only [List.map_append, List.map_cons] at hf ⊢
    exact (List.nodup_append.2 ⟨(List.nodup_append.1 hf).1,
      (List.nodup_cons.1 (List.nodup_append.1 hf).2.1).2,
      fun a ha b hb => (List.nodup_append.1 hf).2.2 a ha b (List.mem_cons_of_mem _ hb)⟩)

theorem Update.distinct {ch : RecipeChoice F} {kb kb' : KB F} {f : DFact F}
    (hu : Update ch kb f kb') (hkb : kb.Distinct) (hf : f.side.Distinct) : kb'.Distinct := by
  cases hu with
  | useful hs hng f' hc =>
    intro g hg
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · have hstar := hc.1
      clear hc
      induction hstar with
      | refl => exact hf
      | tail _ hs ih => exact hs.distinct ih
    · exact hkb g hg
  | redundant => exact hkb
  | unsolved hs =>
    intro g hg
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact hf
    · exact hkb g hg

theorem UpdateAll.distinct {ch : RecipeChoice F} {kb kb' : KB F} {fs : List (DFact F)}
    (hu : UpdateAll ch kb fs kb') (hkb : kb.Distinct) (hfs : ∀ f ∈ fs, f.side.Distinct) :
    kb'.Distinct := by
  induction hu with
  | nil => exact hkb
  | cons h _ ih => exact ih (h.distinct hkb (hfs _ (by simp))) (fun f hf => hfs f (by simp [hf]))

theorem symFact_distinct (f : F) (k : Nat) : (symFact f k).side.Distinct := by
  unfold Side.Distinct symFact
  simp only [List.map_map]
  have : (Prod.fst ∘ fun i => ((2 * i, Term.var (2 * i + 1)) : Nat × Term F)) = fun i => 2 * i :=
    rfl
  rw [this]
  exact nodup_map_of_inj (fun x y h => by omega) List.nodup_range

theorem MemRen.distinct {kb : KB F} (hkb : kb.Distinct) {f : DFact F} (h : MemRen f kb.facts) :
    f.side.Distinct := by
  obtain ⟨g, hg, π, hπ, rfl⟩ := h
  exact Side.distinct_rename hπ (hkb g hg)

theorem SatStep.distinct {R : RewriteSystem F} {ch : RecipeChoice F} {kb kb' : KB F}
    (hstep : SatStep R ch kb kb') (hkb : kb.Distinct) : kb'.Distinct := by
  cases hstep with
  | narrowing f hf _ _ _ _ _ _ _ _ _ _ _ hu =>
    exact hu.distinct hkb (Side.distinct_subst _ (MemRen.distinct hkb hf))
  | fSolving f₁ f₂ h₁ h₂ _ pre post X u hside hX _ σ _ hdisj hu =>
    apply hu.distinct hkb
    have d1 := MemRen.distinct hkb h₁
    have d2 := MemRen.distinct hkb h₂
    rw [hside] at d1
    unfold Side.Distinct Side.subst at *
    simp only [List.map_append, List.map_map, List.map_cons] at d1 ⊢
    have e : ∀ l : Side F, List.map (Prod.fst ∘ fun p : Nat × Term F => (p.1, p.2.subst σ)) l =
        l.map Prod.fst := fun l => by simp [Function.comp_def]
    rw [e, e, e]
    refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨(List.nodup_append.1 d1).1,
      (List.nodup_cons.1 (List.nodup_append.1 d1).2.1).2,
      fun a ha b hb => (List.nodup_append.1 d1).2.2 a ha b (List.mem_cons_of_mem _ hb)⟩, d2, ?_⟩
    intro a ha b hb hab
    subst hab
    have ha' : ∃ q, (q ∈ pre ∨ q ∈ post) ∧ q.1 = a := by
      simpa [List.mem_map, List.append_eq, or_and_right, exists_or] using ha
    obtain ⟨⟨Y, t₁⟩, hp1, rfl⟩ := List.mem_map.1 hb
    apply hdisj Y
    · obtain ⟨q, hq, hq1⟩ := ha'
      refine Or.inr (Or.inr ⟨q, ?_, Or.inl hq1⟩)
      rw [hside]
      simp only [List.mem_append, List.mem_cons]
      rcases hq with hq | hq <;> simp [hq]
    · exact Or.inr (Or.inr ⟨(Y, t₁), hp1, Or.inl rfl⟩)
  | unifying => exact hkb
  | eSolving => exact hkb

/-- All deduction facts of a knowledge base reachable from `Init(ϕ)` have distinct recipe
variables. -/
theorem reachable_distinct {R : RewriteSystem F} {ch : RecipeChoice F} {sig : Signature F}
    {ϕ : Frame F} {kb₀ kb : KB F} (hinit : Init ch sig ϕ kb₀) (hsat : SatStar R ch kb₀ kb) :
    kb.Distinct := by
  have h0 : kb₀.Distinct := hinit.distinct (by simp [KB.Distinct]) (by
    intro f hf
    simp only [initFacts, List.mem_append, List.mem_map] at hf
    rcases hf with (⟨w, _, rfl⟩ | ⟨n, _, rfl⟩) | ⟨g, _, rfl⟩
    · simp [Side.Distinct]
    · simp [Side.Distinct]
    · exact symFact_distinct g _)
  induction hsat with
  | refl => exact h0
  | tail _ hs ih => exact hs.distinct ih

end CK
