import ComputingKnowledge.Rewriting

/-!
# Interpreting terms in a model

A small auxiliary development, not in the paper: if an algebra satisfies every rule of
`R`, then `=_E`-equal terms have the same interpretation.  We use it to prove
*dis*equalities modulo `E` (e.g. in Example 2).
-/

namespace CK

variable {F D : Type}

def Term.eval (I : F → List D → D) (v : Atom → D) : Term F → D
  | .atom a => v a
  | .app f ts => I f (ts.map fun t => eval I v t)

@[simp] theorem Term.eval_atom (I : F → List D → D) (v : Atom → D) a :
    Term.eval I v (.atom a) = v a := by simp [Term.eval]
@[simp] theorem Term.eval_app (I : F → List D → D) (v : Atom → D) f ts :
    Term.eval I v (.app f ts) = I f (ts.map (Term.eval I v)) := by simp [Term.eval]

theorem Term.eval_bind (I : F → List D → D) (v : Atom → D) (σ : Atom → Term F) (t : Term F) :
    (t.bind σ).eval I v = t.eval I (fun a => (σ a).eval I v) := by
  induction t using Term.ind with
  | ha a => simp
  | happ f ts ih =>
    simp only [Term.bind_app, Term.eval_app, List.map_map]
    congr 1
    exact List.map_congr_left fun t ht => by simpa using ih t ht

theorem Ctx.eval_fill (I : F → List D → D) (v : Atom → D) (C : Ctx F) {t u : Term F}
    (h : t.eval I v = u.eval I v) : (C.fill t).eval I v = (C.fill u).eval I v := by
  induction C with
  | hole => exact h
  | app f pre C post ih => simp [Ctx.fill, ih]

/-- The algebra `(D, I)` is a model of the rules of `R`. -/
def IsModel (R : RewriteSystem F) (I : F → List D → D) : Prop :=
  ∀ lr ∈ R.rules, ∀ v : Atom → D, lr.1.eval I v = lr.2.eval I v

theorem EqE.eval {R : RewriteSystem F} {I : F → List D → D} (hI : IsModel R I) (v : Atom → D)
    {t u : Term F} (h : EqE R t u) : t.eval I v = u.eval I v := by
  induction h with
  | base hs =>
    cases hs with
    | mk C l r σ hlr =>
      apply Ctx.eval_fill
      unfold Term.subst
      rw [Term.eval_bind, Term.eval_bind]
      exact hI _ hlr _
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

end CK
