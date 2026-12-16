import ComputingKnowledge.Termination

/-!
# Section 5.3 — Fair saturation strategies

"A saturation strategy is fair if whenever a rule instance is enabled it will eventually be
taken."  A strategy only matters for infinite runs (a finite run that cannot be extended
ends in a saturated knowledge base), so fairness is a property of the infinite runs `Run`
of `Termination.lean`, in which every step adds something new.

An instance of Narrowing or F-Solving with conclusion `f₀` enabled at step `i` is *taken*
at some later step `j` if `f₀` is then present: up to renaming if it is unsolved, and, if it
is solved, its term is generated (adding it again by `⊕` would only add a redundant
equation, or nothing).  An instance of Unifying or E-Solving is taken if its conclusion is
present up to renaming.  This notion of fairness is weaker than "the instance is applied",
so termination of the fair runs (`FairTerminates`) is a stronger statement.

The generic criterion `proposition3_fair` is Proposition 3 with its first hypothesis
(finitely many projections of solved facts) replaced by: every fair run adds finitely many
solved deduction facts, which is what the paper proves for `E_hom` (Lemmas 15 and 16).
-/

namespace CK

variable {F : Type}

/-! ### Rule instances -/

/-- `f₀` is the conclusion of an instance of Narrowing in `kb`. -/
def NarrowingInstance (R : RewriteSystem F) (kb : KB F) (f₀ : DFact F) : Prop :=
  ∃ (f : DFact F) (C : Ctx F) (t l r : Term F) (σ : Nat → Term F),
    MemRen f kb.facts ∧ f.Solved ∧ f.t = C.fill t ∧ (∀ x, t ≠ .var x) ∧ (l, r) ∈ R.rules ∧
    IsMGU σ l t ∧ (∀ x, f.Vars x → ¬ l.vars x) ∧
    f₀ = ⟨f.R, (C.fill r).subst σ, f.side.subst σ⟩

/-- `e₀` is the conclusion of an instance of Unifying in `kb`. -/
def UnifyingInstance (kb : KB F) (e₀ : EFact F) : Prop :=
  ∃ (f₁ f₂ : DFact F) (σ : Nat → Term F), MemRen f₁ kb.facts ∧ MemRen f₂ kb.facts ∧
    f₁.Solved ∧ f₂.Solved ∧ IsMGU σ f₂.t f₁.t ∧ (∀ x, f₁.Vars x → ¬ f₂.Vars x) ∧
    e₀ = ⟨f₁.R, f₂.R, f₁.side.subst σ ++ f₂.side.subst σ⟩

/-- The deduction fact `f` is present in `kb` (as far as `⊕` is concerned). -/
def DPresent (kb : KB F) (f : DFact F) : Prop :=
  (f.Solved ∧ Generated kb.facts f.t) ∨ (¬ f.Solved ∧ MemRen f kb.facts)

/-- The equational fact `e` is present in `kb`, up to renaming. -/
def EPresent (kb : KB F) (e : EFact F) : Prop := EMemRen e kb.eqs

theorem DPresent.mono {kb kb' : KB F} (h : kb.Le kb') {f : DFact F} (hf : DPresent kb f) :
    DPresent kb' f := by
  rcases hf with ⟨hs, N, hN⟩ | ⟨hs, g, hg, π, hπ, rfl⟩
  · exact Or.inl ⟨hs, N, hN.mono h.1⟩
  · exact Or.inr ⟨hs, g, h.1 g hg, π, hπ, rfl⟩

theorem EPresent.mono {kb kb' : KB F} (h : kb.Le kb') {e : EFact F} (he : EPresent kb e) :
    EPresent kb' e := by
  obtain ⟨g, hg, π, hπ, rfl⟩ := he
  exact ⟨g, h.2 g hg, π, hπ, rfl⟩

/-! ### Fair runs -/

namespace Run

variable {R : RewriteSystem F} {ch : RecipeChoice F} {sig : Signature F} (ρ : Run R ch sig)

/-- A run is **fair** if every rule instance enabled at some step is taken at a later step. -/
structure Fair : Prop where
  narrowing : ∀ i f₀, NarrowingInstance R (ρ.s i) f₀ → ∃ j, i ≤ j ∧ DPresent (ρ.s j) f₀
  fSolving : ∀ i f₁ f₀, FSolvingInstance (ρ.s i) f₁ f₀ → ∃ j, i ≤ j ∧ DPresent (ρ.s j) f₀
  unifying : ∀ i e₀, UnifyingInstance (ρ.s i) e₀ → ∃ j, i ≤ j ∧ EPresent (ρ.s j) e₀
  eSolving : ∀ i e₁ e₀, ESolvingInstance (ρ.s i) e₁ e₀ → ∃ j, i ≤ j ∧ EPresent (ρ.s j) e₀

theorem le_of_le {i j : Nat} (h : i ≤ j) : (ρ.s i).Le (ρ.s j) :=
  ⟨fun _ hg => ρ.facts_mono h hg, fun _ hg => ρ.eqs_mono h hg⟩

/-- Once taken, an instance stays taken. -/
theorem DPresent.later {i j : Nat} (h : i ≤ j) {f : DFact F} (hf : DPresent (ρ.s i) f) :
    DPresent (ρ.s j) f := hf.mono (ρ.le_of_le h)

theorem EPresent.later {i j : Nat} (h : i ≤ j) {e : EFact F} (he : EPresent (ρ.s i) e) :
    EPresent (ρ.s j) e := he.mono (ρ.le_of_le h)

end Run

/-- Every fair run of the saturation is finite: there is no infinite fair run in which every
step adds something new, from `Init(ϕ)`, for any `ϕ`. -/
def FairTerminates (R : RewriteSystem F) (ch : RecipeChoice F) (sig : Signature F) : Prop :=
  ∀ ρ : Run R ch sig, ¬ ρ.Fair

/-- An infinite run gives a counterexample to termination. -/
theorem Run.not_terminates {R : RewriteSystem F} {ch : RecipeChoice F} {sig : Signature F}
    (ρ : Run R ch sig) : ¬ SatTerminates R ch sig :=
  fun h => h ρ.ϕ (ρ.s 0) ρ.init ⟨ρ.s, rfl, fun i => ⟨ρ.step i, ρ.new i⟩⟩

/-- If the saturation terminates, so do its fair runs. -/
theorem SatTerminates.fair {R : RewriteSystem F} {ch : RecipeChoice F} {sig : Signature F}
    (h : SatTerminates R ch sig) : FairTerminates R ch sig :=
  fun ρ _ => ρ.not_terminates h

/-- **Proposition 3 for fair strategies**.  Every fair run of the saturation is finite if
`⊕` is uniform, every fair run adds only finitely many solved deduction facts, and there are
measures `m_f`, `m_e` as in Proposition 3 (items 2 and 3). -/
theorem proposition3_fair (R : RewriteSystem F) (ch : RecipeChoice F) (sig : Signature F)
    (huni : Uniform ch)
    {α β : Type} (mf : DFact F → α) (me : EFact F → β)
    (ltf : α → α → Prop) (lte : β → β → Prop) (hwf : WellFounded ltf) (hwe : WellFounded lte)
    (hmf : ∀ f π, Bijective π → mf (f.rename π) = mf f)
    (hme : ∀ e π, Bijective π → me (e.rename π) = me e)
    (h1 : ∀ ρ : Run R ch sig, ρ.Fair → ∃ N, ∀ j d, ρ.AddD j d → d.Solved → j < N)
    (h2 : ∀ ϕ kb₀ kb, Init ch sig ϕ kb₀ → SatStar R ch kb₀ kb →
      ∀ f₁ f₀, FSolvingInstance kb f₁ f₀ → ltf (mf f₀) (mf f₁))
    (h3 : ∀ ϕ kb₀ kb, Init ch sig ϕ kb₀ → SatStar R ch kb₀ kb →
      ∀ e₁ e₀, ESolvingInstance kb e₁ e₀ → lte (me e₀) (me e₁)) :
    FairTerminates R ch sig := by
  intro ρ hfair
  obtain ⟨N, hN⟩ := h1 ρ hfair
  obtain ⟨N2, hN2⟩ := ρ.ded_bound mf hwf hmf h2 hN
  obtain ⟨N3, hN3⟩ := ρ.eq_bound huni me hwe hme h3 hN2
  rcases ρ.add (N2 + N3) with ⟨d, h⟩ | ⟨e, h⟩
  · have := hN2 _ _ h; omega
  · have := hN3 _ _ h; omega

end CK
