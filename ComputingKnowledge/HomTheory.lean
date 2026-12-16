import ComputingKnowledge.Fairness
import ComputingKnowledge.Theories

/-!
# Section 5.3 — Homomorphic encryption `E_hom`

The rewriting system `R_hom` (`Rhom`, in `Theories.lean`; Appendix B.6):

    R1  fst(pair(x, y)) → x
    R2  snd(pair(x, y)) → y
    R3  dec(enc(x, y), y) → x
    R4  enc(pair(x, y), z) → pair(enc(x, z), enc(y, z))
    R5  dec(pair(x, y), z) → pair(dec(x, z), dec(y, z))

terminates: with the weight `|enc(s, t)| = |dec(s, t)| = 3 + |s|·|t|` (product of the
arguments), `|g(t₁, …, tₖ)| = 3 + Σ|tᵢ|` otherwise and `|a| = 3` for atoms, every step
decreases the weight.
-/

namespace CK.HomT

open CK

abbrev Tm := Term Hom

/-! ### `R_hom` terminates -/

/-- `enc` and `dec` are interpreted multiplicatively. -/
def mulSym : Hom → Bool
  | .enc | .dec => true
  | _ => false

/-- The weight. -/
def wt : Tm → Nat
  | .atom _ => 3
  | .app g ts => 3 + (if mulSym g then (ts.map wt).prod else (ts.map wt).sum)

theorem wt_ge (t : Tm) : 3 ≤ wt t := by
  cases t <;> simp [wt]

theorem prod_pos : ∀ (l : List Tm), 0 < (l.map wt).prod
  | [] => by simp
  | t :: l => by
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_pos (by have := wt_ge t; omega) (prod_pos l)

theorem wt_fill {C : Ctx Hom} {u v : Tm} (h : wt v < wt u) : wt (C.fill v) < wt (C.fill u) := by
  induction C with
  | hole => exact h
  | app g pre C post ih =>
    simp only [Ctx.fill, wt, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
      List.prod_append, List.prod_cons]
    split
    · have h1 := prod_pos pre
      have h2 := prod_pos post
      apply Nat.add_lt_add_left
      apply Nat.mul_lt_mul_of_pos_left _ h1
      exact Nat.mul_lt_mul_of_pos_right ih h2
    · omega

theorem step_wt {u v : Tm} (h : Step Rhom u v) : wt v < wt u := by
  cases h with
  | mk C l r σ hlr =>
    apply wt_fill
    simp only [Rhom, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlr
    have hx := wt_ge (σ 0)
    have hy := wt_ge (σ 1)
    have hz := wt_ge (σ 2)
    rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [Term.subst_app, Term.subst_var, List.map_cons,
        List.map_nil, wt, mulSym, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil,
        Nat.mul_one, Nat.add_zero, ite_true, ite_false, Bool.false_eq_true]
    · omega
    · omega
    · -- `x < 3 + (3 + x·y)·y`
      have : wt (σ 0) ≤ wt (σ 0) * wt (σ 1) := Nat.le_mul_of_pos_right _ (by omega)
      have : wt (σ 0) * wt (σ 1) ≤ (3 + wt (σ 0) * wt (σ 1)) * wt (σ 1) :=
        Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega))
          (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
      omega
    · -- `3 + x·z + 3 + y·z + 3 < 3 + (3 + x + y)·z`
      rw [Nat.add_mul, Nat.add_mul]
      omega
    · rw [Nat.add_mul, Nat.add_mul]
      omega

theorem Rhom_terminating : Terminating Rhom :=
  Subrelation.wf (fun h => step_wt h) (InvImage.wf wt Nat.lt_wfRel.wf)

/-- The signature `{fst/1, snd/1, pair/2, enc/2, dec/2}`. -/
def sigHom : Signature Hom where
  syms := [.fst, .snd, .pair, .enc, .dec]
  ar := fun g => match g with
    | .fst | .snd => 1
    | _ => 2

end CK.HomT
