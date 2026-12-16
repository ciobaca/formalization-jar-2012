import ComputingKnowledge.Term

/-!
# Section 2.2 — Equational theories and rewriting systems

An equational theory `E` is represented by a convergent rewriting system `R_E`
(a list of rules `l → r` with `l, r ∈ T(F, X)`).  Equality modulo `E` is the
reflexive, symmetric, transitive closure `=_R` of the rewrite relation; the paper
only considers theories for which `=_E` and `=_{R_E}` coincide, so we *define*
`=_E` as `=_{R_E}`.
-/

namespace CK

variable {F : Type}

/-- A rewrite rule `l → r`. -/
abbrev Rule (F : Type) := Term F × Term F

/-- A rewriting system.  Well-formedness: `l, r ∈ T(F, X)` and `var(r) ⊆ var(l)`. -/
structure RewriteSystem (F : Type) where
  rules : List (Rule F)
  onlyVars : ∀ lr ∈ rules, lr.1.OnlyVars ∧ lr.2.OnlyVars
  varsRhs : ∀ lr ∈ rules, ∀ x, lr.2.vars x → lr.1.vars x

/-- One rewriting step `t →_R t'`: `t = C[lσ]` and `t' = C[rσ]`. -/
inductive Step (R : RewriteSystem F) : Term F → Term F → Prop
  | mk (C : Ctx F) (l r : Term F) (σ : Nat → Term F) :
      (l, r) ∈ R.rules → Step R (C.fill (l.subst σ)) (C.fill (r.subst σ))

/-- Reflexive-transitive closure. -/
inductive Star (r : α → α → Prop) : α → α → Prop
  | refl a : Star r a a
  | tail {a b c} : Star r a b → r b c → Star r a c

/-- Transitive closure. -/
inductive Plus (r : α → α → Prop) : α → α → Prop
  | single {a b} : r a b → Plus r a b
  | tail {a b c} : Plus r a b → r b c → Plus r a c

/-- Equivalence closure. -/
inductive Conv (r : α → α → Prop) : α → α → Prop
  | base {a b} : r a b → Conv r a b
  | refl a : Conv r a a
  | symm {a b} : Conv r a b → Conv r b a
  | trans {a b c} : Conv r a b → Conv r b c → Conv r a c

theorem Star.trans {r : α → α → Prop} {a b c} (h1 : Star r a b) (h2 : Star r b c) : Star r a c := by
  induction h2 with
  | refl => exact h1
  | tail _ h ih => exact .tail ih h

theorem Star.conv {r : α → α → Prop} {a b} (h : Star r a b) : Conv r a b := by
  induction h with
  | refl => exact .refl _
  | tail _ h ih => exact .trans ih (.base h)

theorem Plus.star {r : α → α → Prop} {a b} (h : Plus r a b) : Star r a b := by
  induction h with
  | single h => exact .tail (.refl _) h
  | tail _ h ih => exact .tail ih h

theorem Conv.map {r : α → α → Prop} {s : β → β → Prop} (f : α → β)
    (hf : ∀ a b, r a b → s (f a) (f b)) {a b} (h : Conv r a b) : Conv s (f a) (f b) := by
  induction h with
  | base h => exact .base (hf _ _ h)
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- `M =_E N`. -/
def EqE (R : RewriteSystem F) : Term F → Term F → Prop := Conv (Step R)

/-- `u` is in `R`-normal form. -/
def NormalForm (R : RewriteSystem F) (u : Term F) : Prop := ∀ v, ¬ Step R u v

/-- `u` is an `R`-normal form of `t`, i.e. `t →* u` and `u` is in normal form.
For convergent systems it is unique and written `t↓`. -/
def IsNF (R : RewriteSystem F) (t u : Term F) : Prop := Star (Step R) t u ∧ NormalForm R u

/-- `R` is terminating: there is no infinite chain `u₁ → u₂ → …`. -/
def Terminating (R : RewriteSystem F) : Prop := WellFounded fun b a => Step R a b

/-- `R` is confluent (Church–Rosser formulation, as in the paper). -/
def Confluent (R : RewriteSystem F) : Prop :=
  ∀ u₁ u₂, EqE R u₁ u₂ → ∃ u, Star (Step R) u₁ u ∧ Star (Step R) u₂ u

def Convergent (R : RewriteSystem F) : Prop := Terminating R ∧ Confluent R

/-! ### Closure properties of `=_E` -/

/-- Rewriting is closed under any replacement of atoms (the rules only contain variables). -/
theorem Step.bind {R : RewriteSystem F} (ρ : Atom → Term F) {t u : Term F} (h : Step R t u) :
    Step R (t.bind ρ) (u.bind ρ) := by
  cases h with
  | mk C l r σ hlr =>
    have hl := (R.onlyVars _ hlr).1
    have hr := (R.onlyVars _ hlr).2
    have key : ∀ s : Term F, s.OnlyVars →
        (s.subst σ).bind ρ = s.subst (fun x => (σ x).bind ρ) := by
      intro s hs
      unfold Term.subst; rw [Term.bind_bind]
      apply Term.bind_congr
      intro a ha
      obtain ⟨x, rfl⟩ := hs a ha
      simp
    rw [Ctx.bind_fill, Ctx.bind_fill, key l hl, key r hr]
    exact .mk _ _ _ _ hlr

theorem EqE.bind {R : RewriteSystem F} (ρ : Atom → Term F) {t u : Term F} (h : EqE R t u) :
    EqE R (t.bind ρ) (u.bind ρ) :=
  Conv.map (Term.bind ρ) (fun _ _ h => Step.bind ρ h) h

theorem EqE.subst {R : RewriteSystem F} (σ : Nat → Term F) {t u : Term F} (h : EqE R t u) :
    EqE R (t.subst σ) (u.subst σ) := EqE.bind _ h

theorem Step.fill {R : RewriteSystem F} (C : Ctx F) {t u : Term F} (h : Step R t u) :
    Step R (C.fill t) (C.fill u) := by
  cases h with
  | mk D l r σ hlr =>
    have : ∀ s, C.fill (D.fill s) = (C.comp D).fill s := fun s => (Ctx.comp_fill C D s).symm
    rw [this, this]; exact .mk _ _ _ _ hlr

theorem EqE.fill {R : RewriteSystem F} (C : Ctx F) {t u : Term F} (h : EqE R t u) :
    EqE R (C.fill t) (C.fill u) :=
  Conv.map C.fill (fun _ _ h => Step.fill C h) h

theorem EqE.refl (R : RewriteSystem F) (t : Term F) : EqE R t t := Conv.refl t
theorem EqE.symm {R : RewriteSystem F} {t u : Term F} (h : EqE R t u) : EqE R u t := Conv.symm h
theorem EqE.trans {R : RewriteSystem F} {t u v : Term F} (h1 : EqE R t u) (h2 : EqE R u v) :
    EqE R t v := Conv.trans h1 h2

/-- `=_E` is a congruence: pointwise equal argument lists give equal applications. -/
theorem EqE.app_aux {ι : Type} {R : RewriteSystem F} (f : F) (g h : ι → Term F) :
    ∀ (pre : List (Term F)) (ts : List ι), (∀ t ∈ ts, EqE R (g t) (h t)) →
      EqE R (.app f (pre ++ ts.map g)) (.app f (pre ++ ts.map h))
  | _, [], _ => .refl _ _
  | pre, t :: ts, hts => by
    have h1 : EqE R (.app f (pre ++ g t :: ts.map g)) (.app f (pre ++ h t :: ts.map g)) :=
      EqE.fill (.app f pre .hole (ts.map g)) (hts t (by simp))
    have h2 := EqE.app_aux f g h (pre ++ [h t]) ts (fun u hu => hts u (by simp [hu]))
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h2
    simpa using h1.trans h2

theorem EqE.app {ι : Type} {R : RewriteSystem F} (f : F) (g h : ι → Term F) {ts : List ι}
    (hts : ∀ t ∈ ts, EqE R (g t) (h t)) : EqE R (.app f (ts.map g)) (.app f (ts.map h)) := by
  simpa using EqE.app_aux f g h [] ts hts

/-- `=_E` is compatible with replacing atoms by `=_E`-equal terms. -/
theorem EqE.bind_congr {R : RewriteSystem F} {σ τ : Atom → Term F} (t : Term F)
    (h : ∀ a, Term.Occ a t → EqE R (σ a) (τ a)) : EqE R (t.bind σ) (t.bind τ) := by
  induction t using Term.ind with
  | ha a => simpa using h a .here
  | happ f ts ih =>
    simp only [Term.bind_app]
    exact EqE.app f _ _ fun u hu => ih u hu fun a ha => h a (.arg hu ha)

end CK
