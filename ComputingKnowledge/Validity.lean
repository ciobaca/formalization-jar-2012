import ComputingKnowledge.Soundness

/-!
# An auxiliary invariant: all recipes of the knowledge base are valid

The recipes `R` of deduction facts and `U, V` of equational facts never contain bound
names and only use parameters of `dom(ϕ)`.  The paper uses this implicitly (e.g. in the
proof of the procedure for static equivalence).
-/

namespace CK

variable {F : Type} {R : RewriteSystem F} {ϕ : Frame F} {ch : RecipeChoice F}

def KB.Valid (ϕ : Frame F) (kb : KB F) : Prop :=
  (∀ f ∈ kb.facts, ValidRecipe ϕ f.R) ∧ ∀ e ∈ kb.eqs, ValidRecipe ϕ e.U ∧ ValidRecipe ϕ e.V

theorem ValidRecipe.subst_upd_idS {M N : Term F} (hM : ValidRecipe ϕ M) (hN : ValidRecipe ϕ N)
    (X : Nat) : ValidRecipe ϕ (M.subst (Term.upd Term.idS X N)) := by
  apply hM.subst
  intro Y _
  by_cases h : Y = X
  · subst h; simpa using hN
  · rw [Term.upd_other _ _ h]; exact ValidRecipe.var ϕ Y

theorem ValidRecipe.rename {M : Term F} (hM : ValidRecipe ϕ M) (π : Nat → Nat) :
    ValidRecipe ϕ (M.subst (Term.ren π)) :=
  hM.subst fun x _ => ValidRecipe.var ϕ (π x)

theorem CanonStep.valid {f g : DFact F} (h : CanonStep f g) (hf : ValidRecipe ϕ f.R) :
    ValidRecipe ϕ g.R := by
  cases h with
  | merge => exact ValidRecipe.subst_upd_idS hf (ValidRecipe.var ϕ _) _
  | drop => exact hf

theorem Update.valid {kb kb' : KB F} {f : DFact F} (hu : Update ch kb f kb') (hkb : kb.Valid ϕ)
    (hkbh : kb.Holds R ϕ) (hf : ValidRecipe ϕ f.R) : kb'.Valid ϕ := by
  cases hu with
  | useful hs hng f' hc =>
    refine ⟨?_, hkb.2⟩
    intro g hg
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · have hstar := hc.1
      clear hc
      induction hstar with
      | refl => exact hf
      | tail _ hs ih => exact hs.valid ih
    · exact hkb.1 g hg
  | redundant hs hd hg =>
    refine ⟨hkb.1, ?_⟩
    intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨(gen_sound hkbh.1 hg).1, validSubst_valid (toSubst_valid hs) hf⟩
    · exact hkb.2 e he
  | unsolved hs =>
    refine ⟨?_, hkb.2⟩
    intro g hg
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact hf
    · exact hkb.1 g hg

theorem UpdateAll.valid {kb kb' : KB F} {fs : List (DFact F)} (hu : UpdateAll ch kb fs kb')
    (hkb : kb.Valid ϕ) (hkbh : kb.Holds R ϕ) (hfs : ∀ f ∈ fs, ValidRecipe ϕ f.R)
    (hfsh : ∀ f ∈ fs, f.Holds R ϕ) : kb'.Valid ϕ := by
  induction hu with
  | nil => exact hkb
  | cons h _ ih =>
    exact ih (h.valid hkb hkbh (hfs _ (by simp))) (h.holds hkbh (hfsh _ (by simp)))
      (fun f hf => hfs f (by simp [hf])) (fun f hf => hfsh f (by simp [hf]))

theorem initFacts_valid (sig : Signature F) : ∀ f ∈ initFacts sig ϕ, ValidRecipe ϕ f.R := by
  intro f hf
  simp only [initFacts, List.mem_append, List.mem_map] at hf
  rcases hf with (⟨w, hw, rfl⟩ | ⟨n, hn, rfl⟩) | ⟨g, _, rfl⟩
  · constructor
    · intro n h; simp [Term.names] at h
    · intro v h; simp [Term.params] at h; subst h; exact hw
  · constructor
    · intro m h; simp [Term.names] at h; subst h
      simp only [Frame.freeNames, List.mem_filter] at hn
      simpa using hn.2
    · intro v h; simp [Term.params] at h
  · constructor
    · intro n h
      simp only [symFact, Term.names, Term.occ_app, List.mem_map] at h
      obtain ⟨_, ⟨a, _, rfl⟩, h⟩ := h; simp at h
    · intro w h
      simp only [symFact, Term.params, Term.occ_app, List.mem_map] at h
      obtain ⟨_, ⟨a, _, rfl⟩, h⟩ := h; simp at h

theorem MemRen.valid {kb : KB F} (hkb : kb.Valid ϕ) {f : DFact F} (h : MemRen f kb.facts) :
    ValidRecipe ϕ f.R := by
  obtain ⟨g, hg, π, _, rfl⟩ := h
  exact (hkb.1 g hg).rename π

theorem EMemRen.valid {kb : KB F} (hkb : kb.Valid ϕ) {e : EFact F} (h : EMemRen e kb.eqs) :
    ValidRecipe ϕ e.U ∧ ValidRecipe ϕ e.V := by
  obtain ⟨g, hg, π, _, rfl⟩ := h
  exact ⟨(hkb.2 g hg).1.rename π, (hkb.2 g hg).2.rename π⟩

theorem SatStep.valid {kb kb' : KB F} (hstep : SatStep R ch kb kb') (hkb : kb.Valid ϕ)
    (hkbh : kb.Holds R ϕ) : kb'.Valid ϕ := by
  cases hstep with
  | narrowing f hf _ _ _ _ _ _ _ _ _ _ _ hu => exact hu.valid hkb hkbh (MemRen.valid (f := f) hkb hf)
  | fSolving f₁ f₂ h₁ h₂ _ _ _ _ _ _ _ _ _ _ _ hu =>
    exact hu.valid hkb hkbh (ValidRecipe.subst_upd_idS (MemRen.valid hkb h₁) (MemRen.valid hkb h₂) _)
  | unifying f₁ f₂ h₁ h₂ =>
    refine ⟨hkb.1, ?_⟩
    intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨MemRen.valid hkb h₁, MemRen.valid hkb h₂⟩
    · exact hkb.2 e he
  | eSolving e f he hf =>
    refine ⟨hkb.1, ?_⟩
    intro e' he'
    simp only [List.mem_cons] at he'
    rcases he' with rfl | he'
    · exact ⟨ValidRecipe.subst_upd_idS (EMemRen.valid hkb he).1 (MemRen.valid hkb hf) _,
        ValidRecipe.subst_upd_idS (EMemRen.valid hkb he).2 (MemRen.valid hkb hf) _⟩
    · exact hkb.2 e' he'

/-- All recipes of a knowledge base reachable from `Init(ϕ)` are valid. -/
theorem reachable_valid {sig : Signature F} {kb₀ kb : KB F} (hinit : Init ch sig ϕ kb₀)
    (hsat : SatStar R ch kb₀ kb) : kb.Valid ϕ := by
  have h0 : kb₀.Valid ϕ :=
    UpdateAll.valid (R := R) hinit ⟨by simp, by simp⟩ ⟨by simp, by simp⟩ (initFacts_valid sig)
      (initFacts_hold sig)
  induction hsat with
  | refl => exact h0
  | tail hs1 hs ih => exact hs.valid ih (lemma1 hinit hs1)

end CK
