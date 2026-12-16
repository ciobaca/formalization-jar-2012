import ComputingKnowledge.Decision
import ComputingKnowledge.Model
import ComputingKnowledge.Termination

set_option linter.unusedSimpArgs false

/-!
# The running example: malleable encryption (Examples 1–4 and 8)

`E_mal = { dec(enc(x, y), y) ∼ x,  mal(enc(x, y), z) ∼ enc(z, y) }`.

Names: `a = 0`, `k = 1`, `b = 2`, `c = 3`.  Parameter: `w₁ = 1`.
Variables: `x = 0`, `y = 1`, `z = 2`.
-/

namespace CK.Examples

open CK Term

inductive Mal where
  | enc | dec | mal
  deriving DecidableEq, Repr

def enc (u v : Term Mal) : Term Mal := .app .enc [u, v]
def dec (u v : Term Mal) : Term Mal := .app .dec [u, v]
def mal (u v : Term Mal) : Term Mal := .app .mal [u, v]

abbrev a : Term Mal := .name 0
abbrev k : Term Mal := .name 1
abbrev b : Term Mal := .name 2
abbrev c : Term Mal := .name 3
abbrev w₁ : Term Mal := .param 1

/-- **Example 1**: the rewriting system `R_{E_mal}`. -/
def Rmal : RewriteSystem Mal where
  rules := [(dec (enc (.var 0) (.var 1)) (.var 1), .var 0),
            (mal (enc (.var 0) (.var 1)) (.var 2), enc (.var 2) (.var 1))]
  onlyVars := by
    intro lr h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;>
      exact ⟨fun q hq => by cases q <;> simp_all [enc, dec, mal, Term.occ_app],
        fun q hq => by cases q <;> simp_all [enc, dec, mal, Term.occ_app]⟩
  varsRhs := by
    intro lr h x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp_all [enc, dec, mal, Term.vars, Term.occ_app] <;> omega

/-- One rewriting step at the root with a given substitution. -/
theorem step_root {l r : Term Mal} (h : (l, r) ∈ Rmal.rules) (σ : Nat → Term Mal) {u v : Term Mal}
    (hu : l.subst σ = u) (hv : r.subst σ = v) : EqE Rmal u v := by
  subst hu hv; exact .base (.mk .hole l r σ h)

theorem encGround (u v : Term Mal) (hu : u.Ground) (hv : v.Ground) : (enc u v).Ground := by
  intro q h
  simp only [enc, Term.occ_app, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨t, rfl | rfl, ht⟩ := h
  · exact hu _ ht
  · exact hv _ ht

theorem nameGround (n : Nat) : (Term.name n : Term Mal).Ground := by
  intro q h; simp at h; exact ⟨n, h⟩

/-- The signature `{enc/2, dec/2, mal/2}`. -/
def sigMal : Signature Mal where
  syms := [.enc, .dec, .mal]
  ar := fun _ => 2

theorem over_atom (a : Atom) : sigMal.Over (.atom a) := .atom a

theorem over_mal {M N : Term Mal} (hM : sigMal.Over M) (hN : sigMal.Over N) :
    sigMal.Over (mal M N) :=
  .app _ _ (by simp [sigMal]) rfl (fun t ht => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> assumption)

/-- `ϕ₁ = ν a, k. {w₁ ↦ enc(a, k)}` -/
def ϕ₁ : Frame Mal where
  bn := [0, 1]
  dom := [1]
  sub := fun _ => enc a k
  ground := fun _ => encGround _ _ (nameGround 0) (nameGround 1)

/-- `ϕ₂ = ν a, k. {w₁ ↦ enc(b, k)}` -/
def ϕ₂ : Frame Mal where
  bn := [0, 1]
  dom := [1]
  sub := fun _ => enc b k
  ground := fun _ => encGround _ _ (nameGround 2) (nameGround 1)

theorem isRecipe_w₁ (ϕ : Frame Mal) (hdom : ϕ.dom = [1]) : IsRecipe ϕ w₁ := by
  refine ⟨⟨fun n h => ?_, fun w h => ?_⟩, fun x h => ?_⟩ <;>
    simp [Term.names, Term.params, Term.vars] at h
  subst h; simp [hdom]

theorem isRecipe_name (ϕ : Frame Mal) (n : Nat) (hn : n ∉ ϕ.bn) : IsRecipe ϕ (.name n) := by
  refine ⟨⟨fun m h => ?_, fun w h => ?_⟩, fun x h => ?_⟩ <;>
    simp [Term.names, Term.params, Term.vars] at h
  subst h; exact hn

theorem isRecipe_mal (ϕ : Frame Mal) {M N : Term Mal} (hM : IsRecipe ϕ M) (hN : IsRecipe ϕ N) :
    IsRecipe ϕ (mal M N) := by
  refine ⟨⟨fun n h => ?_, fun w h => ?_⟩, fun x h => ?_⟩ <;>
    simp only [mal, Term.names, Term.params, Term.vars, Term.occ_app, List.mem_cons,
      List.not_mem_nil, or_false] at h <;> obtain ⟨t, rfl | rfl, ht⟩ := h
  · exact hM.1.1 n ht
  · exact hN.1.1 n ht
  · exact hM.1.2 w ht
  · exact hN.1.2 w ht
  · exact hM.2 x ht
  · exact hN.2 x ht

/-! ### Example 2 -/

/-- `b` is deducible from `ϕ₂` with recipe `b`. -/
example : Deducible Rmal sigMal ϕ₂ b :=
  ⟨b, isRecipe_name ϕ₂ 2 (by decide), over_atom _, by simpa using EqE.refl Rmal b⟩

/-- `enc(c, k)` is deducible from `ϕ₂` with recipe `mal(w₁, c)` (also **Example 8**). -/
theorem example2_enc_c_k : Deducible Rmal sigMal ϕ₂ (enc c k) := by
  refine ⟨mal w₁ c, isRecipe_mal ϕ₂ (isRecipe_w₁ ϕ₂ rfl) (isRecipe_name ϕ₂ 3 (by decide)),
    over_mal (over_atom _) (over_atom _), ?_⟩
  apply step_root (l := mal (enc (.var 0) (.var 1)) (.var 2)) (r := enc (.var 2) (.var 1))
    (σ := fun i => if i = 0 then b else if i = 1 then k else c) (by simp [Rmal])
  · simp [mal, enc, ϕ₂, Frame.apply]
  · simp [enc]

/-- `(w₁ =_E mal(w₁, b))ϕ₂`. -/
theorem example2_eq_ϕ₂ : EqIn Rmal ϕ₂ w₁ (mal w₁ b) := by
  apply EqE.symm
  apply step_root (l := mal (enc (.var 0) (.var 1)) (.var 2)) (r := enc (.var 2) (.var 1))
    (σ := fun i => if i = 0 then b else if i = 1 then k else b) (by simp [Rmal])
  · simp [mal, enc, ϕ₂, Frame.apply]
  · simp [enc, ϕ₂]

/-- A model of `E_mal` on `ℕ`: `enc(x, y) = x`, `dec(x, y) = x`, `mal(x, z) = z`. -/
def malModel : Mal → List Nat → Nat
  | .enc, x :: _ => x
  | .dec, x :: _ => x
  | .mal, [_, z] => z
  | _, _ => 0

theorem malModel_isModel : IsModel Rmal malModel := by
  intro lr h v
  simp only [Rmal, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> simp [enc, dec, mal, malModel]

/-- `(w₁ ≠_E mal(w₁, b))ϕ₁`. -/
theorem example2_neq_ϕ₁ : ¬ EqIn Rmal ϕ₁ w₁ (mal w₁ b) := by
  intro h
  have := EqE.eval malModel_isModel (fun | .name n => n | _ => 0) h
  simp [ϕ₁, Frame.apply, mal, enc, malModel] at this

/-- **Example 2**: `ϕ₁ ≉_{E_mal} ϕ₂`. -/
theorem example2 : ¬ StaticEquiv Rmal sigMal ϕ₁ ϕ₂ := by
  intro ⟨_, _, h⟩
  have hM := isRecipe_w₁ ϕ₁ rfl
  have hN := isRecipe_mal ϕ₁ hM (isRecipe_name ϕ₁ 2 (by decide))
  exact example2_neq_ϕ₁ ((h _ _ hM hN (over_atom _) (over_mal (over_atom _) (over_atom _))).2
    example2_eq_ϕ₂)

/-! ### Example 3 (generation) -/

theorem Gen.fact_eq {F : Type} {Fs : List (DFact F)} (f : DFact F) (hf : f ∈ Fs) (hs : f.Solved)
    (σ ρ : Nat → Term F) (hρ : ∀ X, (∀ p ∈ f.side, p.1 ≠ X) → ρ X = .var X)
    (hgen : ∀ p ∈ f.side, Gen Fs (ρ p.1) (p.2.subst σ)) {M t : Term F}
    (hM : f.R.subst ρ = M) (ht : f.t.subst σ = t) : Gen Fs M t := by
  subst hM ht
  exact .fact f hf hs σ ρ ρ (fun X hX => by rw [hρ X hX]; exact .var X) hgen

def f₁ : DFact Mal := ⟨w₁, enc b k, []⟩
def f₂ : DFact Mal := ⟨b, b, []⟩
/-- `f₃ = [enc(Y₁, Y₂) ▷ enc(y₁, y₂) | Y₁ ▷ y₁, Y₂ ▷ y₂]` with `Y₁ = 0, y₁ = 1, Y₂ = 2, y₂ = 3`. -/
def f₃ : DFact Mal := symFact .enc 2

theorem f₃_eq : f₃ = ⟨enc (.var 0) (.var 2), enc (.var 1) (.var 3),
    [(0, .var 1), (2, .var 3)]⟩ := by
  simp [f₃, symFact, enc, List.range_succ]

/-- **Example 3**: `enc(enc(b, k), b)` is generated by `{f₁, f₂, f₃}` with recipe `enc(w₁, b)`. -/
theorem example3 : Gen [f₁, f₂, f₃] (enc w₁ b) (enc (enc b k) b) := by
  have hg1 : Gen [f₁, f₂, f₃] w₁ (enc b k) :=
    Gen.fact_eq f₁ (by simp) (by simp [f₁, DFact.Solved, Side.Solved]) Term.idS Term.idS
      (fun _ _ => rfl) (by simp [f₁]) (by simp [f₁]) (Term.subst_ground (encGround _ _
        (nameGround 2) (nameGround 1)) _)
  have hg2 : Gen [f₁, f₂, f₃] b b :=
    Gen.fact_eq f₂ (by simp) (by simp [f₂, DFact.Solved, Side.Solved]) Term.idS Term.idS
      (fun _ _ => rfl) (by simp [f₂]) (by simp [f₂]) (by simp [f₂])
  let ρ : Nat → Term Mal := fun i => if i = 0 then w₁ else if i = 2 then b else .var i
  let σ : Nat → Term Mal := fun i => if i = 1 then enc b k else if i = 3 then b else .var i
  have hside : f₃.side = [(0, .var 1), (2, .var 3)] := by rw [f₃_eq]
  apply Gen.fact_eq f₃ (by simp) ?_ σ ρ ?_ ?_
  · simp [f₃_eq, enc, ρ]
  · simp [f₃_eq, enc, σ]
  · unfold DFact.Solved; rw [hside]; simp [Side.Solved]
  · intro X hX
    rw [hside] at hX
    have h0 := hX (0, .var 1) (by simp)
    have h2 := hX (2, .var 3) (by simp)
    simp at h0 h2
    simp [ρ, Ne.symm h0, Ne.symm h2]
  · rw [hside]
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simpa [ρ, σ] using hg1
    · simpa [ρ, σ] using hg2

/-! ### Example 4 (canonical form) -/

/-- `f = [dec(enc(X₁, X₂), X₃) ▷ x | X₁ ▷ x, X₂ ▷ y, X₃ ▷ y]` with
`X₁ = 0, X₂ = 2, X₃ = 4, x = 1, y = 3`. -/
def f4 : DFact Mal :=
  ⟨dec (enc (.var 0) (.var 2)) (.var 4), .var 1, [(0, .var 1), (2, .var 3), (4, .var 3)]⟩

/-- Its canonical form `[dec(enc(X₁, X₂), X₂) ▷ x | X₁ ▷ x]`. -/
def f4' : DFact Mal := ⟨dec (enc (.var 0) (.var 2)) (.var 2), .var 1, [(0, .var 1)]⟩

/-- **Example 4**. -/
theorem example4 : IsCanonical f4 f4' := by
  refine ⟨?_, ?_⟩
  · -- Rule (1), merging `X₃` into `X₂`, then rule (2), dropping `X₂ ▷ y`.
    have s1 := CanonStep.merge (dec (enc (.var 0) (.var 2)) (.var 4)) (.var 1)
      [(0, .var 1), (2, .var 3)] [] 4 2 3 (by simp [Side.Solved]) (by simp) (by simp)
    have s2 := CanonStep.drop (dec (enc (.var 0) (.var 2)) (.var 2) : Term Mal) (.var 1)
      [(0, .var 1)] [] 2 3 (by simp [Side.Solved]) (by simp [Term.vars])
      (by simp [Term.vars])
    simp only [List.cons_append, List.nil_append, List.append_nil] at s1 s2
    have e : (dec (enc (.var 0) (.var 2)) (.var 4)).subst (Term.upd Term.idS 4 (.var 2)) =
        dec (enc (.var 0) (.var 2)) (.var 2) := by
      simp [dec, enc, Term.upd, Term.idS]
    rw [e] at s1
    exact .tail (.tail (.refl _) s1) s2
  · intro g hg
    generalize hf : f4' = f at hg
    cases hg with
    | merge R t pre post Xi Xj x hs hj hfresh =>
      simp only [f4', DFact.mk.injEq] at hf
      obtain ⟨_, _, hside⟩ := hf
      rcases pre with _ | ⟨p, pre⟩ <;> simp at hside
      obtain ⟨_, rfl⟩ := hside
      simp at hj
    | drop R t pre post Xi x hs ht hother =>
      simp only [f4', DFact.mk.injEq] at hf
      obtain ⟨_, rfl, hside⟩ := hf
      rcases pre with _ | ⟨p, pre⟩ <;> simp at hside
      obtain ⟨⟨_, rfl⟩, _⟩ := hside
      exact ht .here

end CK.Examples
