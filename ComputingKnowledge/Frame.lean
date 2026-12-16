import ComputingKnowledge.Rewriting

/-!
# Section 2.3 — Deducibility and static equivalence
-/

namespace CK

variable {F : Type}

/-- A frame `ϕ = ν ñ. {w₁ ↦ u₁, …, wₙ ↦ uₙ}`.

* `bn` are the bound (restricted) names `ñ`;
* `dom` are the parameters `w₁, …, wₙ`;
* `sub w` is the message `u` with `w ↦ u`.  The messages are ground
  (`uᵢ ∈ T(F, N)`); for convenience `sub` is total, its values outside `dom`
  are irrelevant but are also required to be ground. -/
structure Frame (F : Type) where
  bn : List Nat
  dom : List Nat
  sub : Nat → Term F
  ground : ∀ w, (sub w).Ground

namespace Frame

/-- `Mϕ`: replace the parameters of `M` by the corresponding messages. -/
def apply (ϕ : Frame F) (M : Term F) : Term F := M.bind (Term.paramAtom ϕ.sub)

theorem sub_noVars (ϕ : Frame F) (w x : Nat) : ¬ (ϕ.sub w).vars x := by
  intro h
  obtain ⟨n, hn⟩ := ϕ.ground w _ h
  cases hn

/-- `(Mσ)ϕ = (Mϕ)(σϕ)`. -/
theorem apply_subst (ϕ : Frame F) (σ : Nat → Term F) (M : Term F) :
    ϕ.apply (M.subst σ) = (ϕ.apply M).subst (fun x => ϕ.apply (σ x)) :=
  Term.bind_subst_comm σ ϕ.sub ϕ.sub_noVars M

theorem apply_fill (ϕ : Frame F) (C : Ctx F) (M : Term F) :
    ϕ.apply (C.fill M) = (C.bind (Term.paramAtom ϕ.sub)).fill (ϕ.apply M) :=
  Ctx.bind_fill _ _ _

@[simp] theorem apply_var (ϕ : Frame F) x : ϕ.apply (Term.var x) = .var x := by simp [apply]
@[simp] theorem apply_name (ϕ : Frame F) n : ϕ.apply (Term.name n) = .name n := by simp [apply]
@[simp] theorem apply_param (ϕ : Frame F) w : ϕ.apply (Term.param w) = ϕ.sub w := by simp [apply]
@[simp] theorem apply_app (ϕ : Frame F) f ts :
    ϕ.apply (Term.app f ts) = .app f (ts.map ϕ.apply) := by simp [apply]

/-- The free names `fn(ϕ)` of the frame, i.e. the names of its messages that are not bound. -/
def freeNames (ϕ : Frame F) : List Nat :=
  ((ϕ.dom.map fun w => (ϕ.sub w).nameList).flatten).filter (fun n => n ∉ ϕ.bn)

end Frame

/-- A finite signature: its function symbols and their arities. -/
structure Signature (F : Type) where
  syms : List F
  ar : F → Nat

/-- `t` is a term over the signature: its function symbols are those of `sig`, applied to
the right number of arguments. -/
inductive Signature.Over (sig : Signature F) : Term F → Prop
  | atom (a : Atom) : Signature.Over sig (.atom a)
  | app (f : F) (ts : List (Term F)) (hf : f ∈ sig.syms) (hl : ts.length = sig.ar f)
      (hts : ∀ t ∈ ts, Signature.Over sig t) : Signature.Over sig (.app f ts)

theorem Signature.Over.bind {sig : Signature F} {t : Term F} (h : sig.Over t)
    {β : Atom → Term F} (hβ : ∀ a, Term.Occ a t → sig.Over (β a)) : sig.Over (t.bind β) := by
  induction h with
  | atom a => simpa using hβ a .here
  | app f ts hf hl hts ih =>
    rw [Term.bind_app]
    exact .app f _ hf (by simp [hl]) (fun u hu => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
      exact ih v hv fun a ha => hβ a (.arg hv ha))

theorem Signature.Over.subst {sig : Signature F} {t : Term F} (h : sig.Over t)
    {σ : Nat → Term F} (hσ : ∀ x, t.vars x → sig.Over (σ x)) : sig.Over (t.subst σ) := by
  apply h.bind
  intro a ha
  cases a with
  | var x => exact hσ x ha
  | name n => exact .atom _
  | param w => exact .atom _

/-- `M` is a *valid recipe* for `ϕ`: it does not use bound names and only uses parameters
of `dom(ϕ)`.  Unlike the recipes of Definition 1, valid recipes may contain variables;
this is needed for the recipes occurring in (open) facts. -/
def ValidRecipe (ϕ : Frame F) (M : Term F) : Prop :=
  (∀ n, M.names n → n ∉ ϕ.bn) ∧ (∀ w, M.params w → w ∈ ϕ.dom)

/-- `M ∈ T(F, N ∪ dom(ϕ))` and `fn(M) ∩ bn(ϕ) = ∅`: a recipe in the sense of Definition 1. -/
def IsRecipe (ϕ : Frame F) (M : Term F) : Prop :=
  ValidRecipe ϕ M ∧ ∀ x, ¬ M.vars x

variable (R : RewriteSystem F)

/-- `M` is a recipe for `t` in `ϕ` (`Mϕ =_E t`), recipes being allowed to contain variables. -/
def RecipeFor (ϕ : Frame F) (M t : Term F) : Prop := ValidRecipe ϕ M ∧ EqE R (ϕ.apply M) t

/-- **Definition 1** (deducibility) `ϕ ⊢_E t`: recipes are terms over the signature `sig`. -/
def Deducible (sig : Signature F) (ϕ : Frame F) (t : Term F) : Prop :=
  ∃ M, IsRecipe ϕ M ∧ sig.Over M ∧ EqE R (ϕ.apply M) t

/-- `(M =_E N)ϕ`. -/
def EqIn (ϕ : Frame F) (M N : Term F) : Prop := EqE R (ϕ.apply M) (ϕ.apply N)

/-- **Definition 2** (static equivalence) `ϕ₁ ≈_E ϕ₂`. -/
def StaticEquiv (sig : Signature F) (ϕ₁ ϕ₂ : Frame F) : Prop :=
  ϕ₁.bn = ϕ₂.bn ∧ ϕ₁.dom = ϕ₂.dom ∧
    ∀ M N, IsRecipe ϕ₁ M → IsRecipe ϕ₁ N → sig.Over M → sig.Over N →
      (EqIn R ϕ₁ M N ↔ EqIn R ϕ₂ M N)

variable {R}

theorem RecipeFor.trans {ϕ : Frame F} {M t u : Term F} (h : RecipeFor R ϕ M t)
    (htu : EqE R t u) : RecipeFor R ϕ M u := ⟨h.1, h.2.trans htu⟩

theorem ValidRecipe.var (ϕ : Frame F) (x : Nat) : ValidRecipe ϕ (.var x) := by
  constructor <;> intro _ h <;> simp [Term.names, Term.params] at h

theorem RecipeFor.var (ϕ : Frame F) (x : Nat) : RecipeFor R ϕ (.var x) (.var x) :=
  ⟨ValidRecipe.var ϕ x, by simpa using EqE.refl R _⟩

/-- Instantiating the variables of a valid recipe by valid recipes yields a valid recipe. -/
theorem ValidRecipe.subst {ϕ : Frame F} {M : Term F} (hM : ValidRecipe ϕ M)
    {ρ : Nat → Term F} (hρ : ∀ x, M.vars x → ValidRecipe ϕ (ρ x)) : ValidRecipe ϕ (M.subst ρ) := by
  constructor
  · intro n hn
    obtain ⟨b, hb, hn⟩ := Term.occ_bind.1 hn
    cases b with
    | var x => exact (hρ x hb).1 n hn
    | name m => simp at hn; subst hn; exact hM.1 _ hb
    | param w => simp at hn
  · intro w hw
    obtain ⟨b, hb, hw⟩ := Term.occ_bind.1 hw
    cases b with
    | var x => exact (hρ x hb).2 w hw
    | name m => simp at hw
    | param v => simp at hw; subst hw; exact hM.2 _ hb

theorem le_foldr_max : ∀ (l : List Nat), ∀ m ∈ l, m ≤ l.foldr max 0
  | [], m, h => by simp at h
  | a :: l, m, h => by
    simp only [List.mem_cons] at h
    simp only [List.foldr_cons]
    rcases h with rfl | h
    · omega
    · have := le_foldr_max l m h; omega

/-- A valid recipe with variables can always be grounded by a fresh public name: so the
open recipes produced by the procedure witness deducibility in the sense of Definition 1. -/
theorem deducible_of_recipeFor {sig : Signature F} {ϕ : Frame F} {M t : Term F}
    (h : RecipeFor R ϕ M t) (hs : sig.Over M) (ht : t.Ground) : Deducible R sig ϕ t := by
  let n := ϕ.bn.foldr max 0 + 1
  have hn : n ∉ ϕ.bn := by
    intro hmem
    have := le_foldr_max _ _ hmem; omega
  let θ : Nat → Term F := fun _ => .name n
  refine ⟨M.subst θ, ⟨h.1.subst fun x _ => ?_, ?_⟩, ?_, ?_⟩
  · constructor
    · intro m hm; simp [θ, Term.names] at hm; subst hm; exact hn
    · intro w hw; simp [θ, Term.params] at hw
  · intro x hx
    obtain ⟨b, hb, hx⟩ := Term.occ_bind.1 hx
    cases b <;> simp [θ] at hx
  · exact hs.subst fun _ _ => .atom _
  · rw [ϕ.apply_subst]
    have := EqE.subst (fun x => ϕ.apply (θ x)) h.2
    rwa [Term.subst_ground ht] at this

end CK
