import ComputingKnowledge.ExamplesSaturation
import ComputingKnowledge.MalTermination

set_option linter.unusedSimpArgs false

/-!
# Confluence of `R_{E_mal}`

`R_{E_mal} = { dec(enc(x, y), y) → x,  mal(enc(x, y), z) → enc(z, y) }` is confluent.

The proof does not go through critical pairs. It defines the normal form `nf u` by recursion
on `u` (normalize the arguments, then apply a rule at the root if one applies, which yields a
normal form), and shows that `u →* nf u` and that every step preserves `nf`. Hence
`u₁ =_E u₂` implies `nf u₁ = nf u₂`, a common reduct. With `Rmal_terminating` this gives
`Convergent Rmal`, and Example 9 holds for arbitrary saturated knowledge bases.
-/

namespace CK.Examples

open CK Term Classical

/-- Apply a rule of `R_{E_mal}` at the root, if one applies. -/
noncomputable def top : Mal → List (Term Mal) → Term Mal
  | .dec, [.app .enc [a, b], c] => if b = c then a else .app .dec [.app .enc [a, b], c]
  | .mal, [.app .enc [_, b], c] => .app .enc [c, b]
  | f, ts => .app f ts

/-- The `R_{E_mal}`-normal form. -/
noncomputable def nf : Term Mal → Term Mal
  | .atom a => .atom a
  | .app f ts => top f (ts.map fun t => nf t)

@[simp] theorem nf_atom (a : Atom) : nf (.atom a) = .atom a := by simp [nf]
@[simp] theorem nf_app (f : Mal) (ts : List (Term Mal)) : nf (.app f ts) = top f (ts.map nf) := by
  simp [nf]

theorem top_enc (ts : List (Term Mal)) : top .enc ts = .app .enc ts := by
  unfold top; split <;> simp_all

/-! ### `u →* nf u` -/

theorem star_app_aux (f : Mal) (g : Term Mal → Term Mal) :
    ∀ (pre ts : List (Term Mal)), (∀ t ∈ ts, Star (Step Rmal) t (g t)) →
      Star (Step Rmal) (.app f (pre ++ ts)) (.app f (pre ++ ts.map g))
  | _, [], _ => by simpa using Star.refl _
  | pre, t :: ts, hts => by
    have h1 : Star (Step Rmal) (.app f (pre ++ t :: ts)) (.app f (pre ++ g t :: ts)) :=
      Star.fill' (Ctx.app f pre .hole ts) (hts t (by simp))
    have h2 := star_app_aux f g (pre ++ [g t]) ts (fun u hu => hts u (by simp [hu]))
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h2
    simpa using h1.trans h2

theorem root_step {l r : Term Mal} (h : (l, r) ∈ Rmal.rules) (σ : Nat → Term Mal) {u v : Term Mal}
    (hu : l.subst σ = u) (hv : r.subst σ = v) : Step Rmal u v := by
  subst hu hv; simpa [Ctx.fill] using Step.mk (R := Rmal) .hole l r σ h

theorem top_star (f : Mal) (ts : List (Term Mal)) : Star (Step Rmal) (.app f ts) (top f ts) := by
  unfold top
  split
  · rename_i a b c
    split
    · rename_i h; subst h
      exact .tail (.refl _) (root_step rule_dec (fun i => if i = 0 then a else b)
        (by simp [dec, enc]) (by simp))
    · exact .refl _
  · rename_i a b c
    exact .tail (.refl _) (root_step rule_mal (fun i => if i = 0 then a else if i = 1 then b else c)
      (by simp [mal, enc]) (by simp [enc]))
  · exact .refl _

theorem nf_star (u : Term Mal) : Star (Step Rmal) u (nf u) := by
  induction u using Term.ind with
  | ha a => simpa using Star.refl _
  | happ f ts ih =>
    rw [nf_app]
    exact (by simpa using star_app_aux f nf [] ts ih : Star (Step Rmal) _ _).trans (top_star f _)

/-! ### Steps preserve `nf` -/

theorem nf_fill (C : Ctx Mal) {t t' : Term Mal} (h : nf t = nf t') : nf (C.fill t) = nf (C.fill t') := by
  induction C with
  | hole => simpa [Ctx.fill] using h
  | app f pre C post ih => simp [Ctx.fill, ih]

theorem nf_root {l r : Term Mal} (h : (l, r) ∈ Rmal.rules) (σ : Nat → Term Mal) :
    nf (l.subst σ) = nf (r.subst σ) := by
  simp only [Rmal, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [dec, enc, top_enc, top]
  · simp [mal, enc, top_enc, top]

theorem nf_step {u v : Term Mal} (h : Step Rmal u v) : nf u = nf v := by
  cases h with
  | mk C l r σ hlr => exact nf_fill C (nf_root hlr σ)

theorem nf_conv {u v : Term Mal} (h : EqE Rmal u v) : nf u = nf v := by
  induction h with
  | base h => exact nf_step h
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `R_{E_mal}` is confluent. -/
theorem Rmal_confluent : Confluent Rmal :=
  fun u₁ u₂ h => ⟨nf u₁, nf_star u₁, nf_conv h ▸ nf_star u₂⟩

/-- `R_{E_mal}` is convergent. -/
theorem Rmal_convergent : Convergent Rmal := ⟨Rmal_terminating, Rmal_confluent⟩

/-- **Example 9** for arbitrary saturated knowledge bases: the procedure for static
equivalence answers no on `ϕ₁` and `ϕ₂`. -/
theorem example9_sat {ch : RecipeChoice Mal} {kb₁ kb₂ : KB Mal}
    (h₁ : SatKB Rmal ch sigMal ϕ₁ kb₁) (h₂ : SatKB Rmal ch sigMal ϕ₂ kb₂) :
    ¬ staticAnswer Rmal ϕ₁ ϕ₂ kb₁ kb₂ :=
  example9_saturated Rmal_convergent h₁ h₂

end CK.Examples
