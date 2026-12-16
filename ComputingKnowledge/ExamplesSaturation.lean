import ComputingKnowledge.Examples

set_option linter.unusedSimpArgs false

/-!
# The running example, continued: Examples 5–7, 9 and 10

Knowledge bases, `Init(ϕ₂)` and a run of the saturation for `E_mal`.

* **Example 5**: updating `{f₁, f₂, f₃}` with `[w₂ ▷ enc(enc(b, k), b)]` adds only the
  equational fact `[enc(w₁, b) ∼ w₂]` (the update is determined: no other outcome is possible).
* **Example 6**: `Init(ϕ₂)` consists exactly of `f₁, …, f₅`.
* **Example 7**: Narrowing, F-Solving, Unifying and E-Solving produce `f₆, …, f₁₁` from
  `Init(ϕ₂)`; `f₉` is solved and added as a deduction fact.
* **Example 9**: `[w₁ ∼ mal(w₁, b)]` fails the check of the static equivalence procedure in `ϕ₁`.
* **Example 10**: `f₉ = [mal(w₁, Y₂) ▷ enc(z, k) | Y₂ ▷ z]` holds in `ϕ₂`.

Variables: the rules use `x = 0`, `y = 1`, `z = 2`; the symbol facts use `Y₁ = 0`, `y₁ = 1`,
`Y₂ = 2`, `y₂ = 3`, renamed to `10, 11, 12, 13` before they are combined with a rule.
-/

namespace CK.Examples

open CK Term

/-! ### Auxiliary lemmas -/

/-- Inversion of generation. -/
theorem gen_inv {F : Type} {Fs : List (DFact F)} {R t : Term F} (h : Gen Fs R t) :
    (∃ x, t = .var x) ∨ ∃ f ∈ Fs, f.Solved ∧ ∃ σ, t = f.t.subst σ ∧
      ∀ p ∈ f.side, Generated Fs (p.2.subst σ) := by
  cases h with
  | var x => exact Or.inl ⟨x, rfl⟩
  | fact f hf hs σ ρ _ _ hgen => exact Or.inr ⟨f, hf, hs, σ, rfl, fun p hp => ⟨_, hgen p hp⟩⟩

/-- A fact whose side conditions are distinct variables of its term has no canonical step. -/
theorem no_canon {F : Type} {R t : Term F} {Δ : Side F}
    (hv : ∀ p ∈ Δ, ∃ x, p.2 = .var x ∧ t.vars x) (hnd : (Δ.map Prod.snd).Nodup) :
    ∀ g, ¬ CanonStep ⟨R, t, Δ⟩ g := by
  intro g hg
  generalize hf : (⟨R, t, Δ⟩ : DFact F) = f at hg
  cases hg with
  | merge R' t' pre post Xi Xj x hs hj hfresh =>
    simp only [DFact.mk.injEq] at hf
    obtain ⟨_, _, rfl⟩ := hf
    simp only [List.map_append, List.map_cons] at hnd
    have hnd' := (List.nodup_append.1 hnd).2.2
    have hnd2 := List.nodup_cons.1 (List.nodup_append.1 hnd).2.1
    rcases List.mem_append.1 hj with h | h
    · exact hnd' _ (List.mem_map_of_mem (f := Prod.snd) h) _ (by simp) rfl
    · exact hnd2.1 (List.mem_map.2 ⟨_, h, rfl⟩)
  | drop R' t' pre post Xi x hs ht hother =>
    simp only [DFact.mk.injEq] at hf
    obtain ⟨_, rfl, rfl⟩ := hf
    obtain ⟨y, hy, hty⟩ := hv (Xi, .var x) (by simp)
    cases hy; exact ht hty

/-- The update by a useful fact that is its own canonical form is determined. -/
theorem update_useful {F : Type} {ch : RecipeChoice F} {kb kb' : KB F} {f : DFact F}
    (hs : f.Solved) (hng : ¬ Generated kb.facts f.t) (hnc : ∀ g, ¬ CanonStep f g) :
    Update ch kb f kb' ↔ kb' = ⟨f :: kb.facts, kb.eqs⟩ := by
  constructor
  · intro h
    cases h with
    | useful _ _ f' hc =>
      have : f' = f := by
        have h := hc.1
        clear hc
        induction h with
        | refl => rfl
        | tail _ hst ih => subst ih; exact absurd hst (hnc _)
      rw [this]
    | redundant _ _ hg => exact absurd ⟨_, hg⟩ hng
    | unsolved hns => exact absurd hs hns
  · rintro rfl; exact .useful hs hng f ⟨.refl _, hnc⟩

/-- The update by an unsolved fact is determined. -/
theorem update_unsolved {F : Type} {ch : RecipeChoice F} {kb kb' : KB F} {f : DFact F}
    (hs : ¬ f.Solved) : Update ch kb f kb' ↔ kb' = ⟨f :: kb.facts, kb.eqs⟩ := by
  constructor
  · intro h; cases h with
    | useful h => exact absurd h hs
    | redundant h => exact absurd h hs
    | unsolved => rfl
  · rintro rfl; exact .unsolved hs

abbrev w₂ : Term Mal := .param 2

theorem f₁_t_subst (σ : Nat → Term Mal) : f₁.t.subst σ = enc b k :=
  Term.subst_ground (encGround _ _ (nameGround 2) (nameGround 1)) _

/-! ### Example 5 -/

/-- The fact `[w₂ ▷ enc(enc(b, k), b) | ∅]`. -/
def fw₂ : DFact Mal := ⟨w₂, enc (enc b k) b, []⟩

/-- **Example 5**: updating `({f₁, f₂, f₃}, ∅)` by `[w₂ ▷ enc(enc(b, k), b)]` leaves the deduction
facts unchanged and adds the equational fact `[R₀ ∼ w₂]`, where `R₀` is the recipe chosen by the
implementation for `enc(enc(b, k), b)`; with the recipe `enc(w₁, b)` of Example 3 this is
`[enc(w₁, b) ∼ w₂]`. -/
theorem example5 (ch : RecipeChoice Mal) (hch : ch [f₁, f₂, f₃] fw₂ = enc w₁ b) (kb' : KB Mal) :
    Update ch ⟨[f₁, f₂, f₃], []⟩ fw₂ kb' ↔ kb' = ⟨[f₁, f₂, f₃], [⟨enc w₁ b, w₂, []⟩]⟩ := by
  have hs : fw₂.Solved := by simp [fw₂, DFact.Solved, Side.Solved]
  constructor
  · intro h
    cases h with
    | useful _ hng => exact absurd ⟨_, example3⟩ hng
    | redundant _ _ _ => dsimp only; rw [hch]; simp [fw₂, Side.toSubst]
    | unsolved hns => exact absurd hs hns
  · rintro rfl
    have := Update.redundant (ch := ch) (kb := ⟨[f₁, f₂, f₃], []⟩) hs (by simp [fw₂, Side.Distinct])
      (by rw [hch]; exact example3)
    dsimp only at this; rw [hch] at this; simpa [fw₂, Side.toSubst] using this

/-! ### Example 6 -/

def f₄ : DFact Mal := symFact .dec 2
def f₅ : DFact Mal := symFact .mal 2

theorem f₄_eq : f₄ = ⟨dec (.var 0) (.var 2), dec (.var 1) (.var 3),
    [(0, .var 1), (2, .var 3)]⟩ := by
  simp [f₄, symFact, dec, List.range_succ]

theorem f₅_eq : f₅ = ⟨mal (.var 0) (.var 2), mal (.var 1) (.var 3),
    [(0, .var 1), (2, .var 3)]⟩ := by
  simp [f₅, symFact, mal, List.range_succ]

theorem initFacts_ϕ₂ : initFacts sigMal ϕ₂ = [f₁, f₂, f₃, f₄, f₅] := by
  simp [initFacts, ϕ₂, Frame.freeNames, sigMal, Term.nameList, f₁, f₂, f₃, f₄, f₅, enc]

/-- `Init(ϕ₂)`: the facts are added in the order `f₁, …, f₅`, hence listed in reverse. -/
def kbInit : KB Mal := ⟨[f₅, f₄, f₃, f₂, f₁], []⟩

theorem sym_solved : (⟨R, .app g [.var 1, .var 3], [(0, .var 1), (2, .var 3)]⟩ : DFact Mal).Solved := by
  simp [DFact.Solved, Side.Solved]

theorem sym_nc (R : Term Mal) (g : Mal) :
    ∀ h, ¬ CanonStep (⟨R, .app g [.var 1, .var 3], [(0, .var 1), (2, .var 3)]⟩ : DFact Mal) h :=
  no_canon (by simp [Term.vars]) (by simp)

theorem empty_nc (R t : Term Mal) : ∀ h, ¬ CanonStep (⟨R, t, []⟩ : DFact Mal) h :=
  no_canon (by simp) (by simp)

/-- **Example 6**: `Init(ϕ₂)` is made up of `f₁, …, f₅` (and the knowledge base is determined). -/
theorem example6 (ch : RecipeChoice Mal) (kb : KB Mal) : Init ch sigMal ϕ₂ kb ↔ kb = kbInit := by
  have u1 : ∀ kb', Update ch ⟨[], []⟩ f₁ kb' ↔ kb' = ⟨[f₁], []⟩ := fun _ =>
    update_useful (by simp [f₁, DFact.Solved, Side.Solved])
      (by rintro ⟨_, h⟩; rcases gen_inv h with ⟨x, hx⟩ | ⟨f, hf, _⟩
          · simp [f₁, enc] at hx
          · simp at hf) (empty_nc _ _)
  have u2 : ∀ kb', Update ch ⟨[f₁], []⟩ f₂ kb' ↔ kb' = ⟨[f₂, f₁], []⟩ := fun _ =>
    update_useful (by simp [f₂, DFact.Solved, Side.Solved])
      (by rintro ⟨_, h⟩; rcases gen_inv h with ⟨x, hx⟩ | ⟨f, hf, _, σ, he, _⟩
          · simp [f₂] at hx
          · simp at hf; subst hf; rw [f₁_t_subst] at he; simp [f₂, enc] at he) (empty_nc _ _)
  have u3 : ∀ kb', Update ch ⟨[f₂, f₁], []⟩ f₃ kb' ↔ kb' = ⟨[f₃, f₂, f₁], []⟩ := fun _ => by
    rw [f₃_eq]
    exact update_useful sym_solved
      (by rintro ⟨_, h⟩; rcases gen_inv h with ⟨x, hx⟩ | ⟨f, hf, _, σ, he, _⟩
          · simp [enc, dec, mal] at hx
          · simp at hf
            rcases hf with rfl | rfl
            · simp [f₃_eq, f₁_t_subst, f₂, enc, dec, mal] at he
            · simp [f₃_eq, f₁_t_subst, f₂, enc, dec, mal] at he) (sym_nc _ _)
  have u4 : ∀ kb', Update ch ⟨[f₃, f₂, f₁], []⟩ f₄ kb' ↔ kb' = ⟨[f₄, f₃, f₂, f₁], []⟩ := fun _ => by
    rw [f₄_eq]
    exact update_useful sym_solved
      (by rintro ⟨_, h⟩; rcases gen_inv h with ⟨x, hx⟩ | ⟨f, hf, _, σ, he, _⟩
          · simp [enc, dec, mal] at hx
          · simp at hf
            rcases hf with rfl | rfl | rfl
            · simp [f₃_eq, f₁_t_subst, f₂, enc, dec, mal] at he
            · simp [f₃_eq, f₁_t_subst, f₂, enc, dec, mal] at he
            · simp [f₃_eq, f₁_t_subst, f₂, enc, dec, mal] at he) (sym_nc _ _)
  have u5 : ∀ kb', Update ch ⟨[f₄, f₃, f₂, f₁], []⟩ f₅ kb' ↔ kb' = kbInit := fun _ => by
    rw [kbInit, f₅_eq, f₄_eq]
    exact update_useful sym_solved
      (by rintro ⟨_, h⟩; rcases gen_inv h with ⟨x, hx⟩ | ⟨f, hf, _, σ, he, _⟩
          · simp [enc, dec, mal] at hx
          · simp at hf
            rcases hf with rfl | rfl | rfl | rfl
            · simp [f₃_eq, f₁_t_subst, f₂, enc, dec, mal] at he
            · simp [f₃_eq, f₁_t_subst, f₂, enc, dec, mal] at he
            · simp [f₃_eq, f₁_t_subst, f₂, enc, dec, mal] at he
            · simp [f₃_eq, f₁_t_subst, f₂, enc, dec, mal] at he) (sym_nc _ _)
  rw [Init, initFacts_ϕ₂]
  constructor
  · intro h
    cases h with | cons h1 h =>
    rw [u1] at h1; subst h1
    cases h with | cons h2 h =>
    rw [u2] at h2; subst h2
    cases h with | cons h3 h =>
    rw [u3] at h3; subst h3
    cases h with | cons h4 h =>
    rw [u4] at h4; subst h4
    cases h with | cons h5 h =>
    rw [u5] at h5; subst h5
    cases h; rfl
  · rintro rfl
    exact .cons ((u1 _).2 rfl) (.cons ((u2 _).2 rfl) (.cons ((u3 _).2 rfl)
      (.cons ((u4 _).2 rfl) (.cons ((u5 _).2 rfl) (.nil _)))))


/-! ### Example 7 -/

/-- The renaming swapping `0, 1, 2, 3` with `10, 11, 12, 13`. -/
def sw (x : Nat) : Nat := if x < 4 then x + 10 else if 10 ≤ x ∧ x < 14 then x - 10 else x

theorem sw_sw (x : Nat) : sw (sw x) = x := by
  unfold sw
  repeat' split
  all_goals omega

theorem sw_bij : Bijective sw := ⟨sw, sw_sw, sw_sw⟩

/-- `f₄` and `f₅` renamed apart from the rules. -/
def f₄r : DFact Mal := ⟨dec (.var 10) (.var 12), dec (.var 11) (.var 13), [(10, .var 11), (12, .var 13)]⟩
def f₅r : DFact Mal := ⟨mal (.var 10) (.var 12), mal (.var 11) (.var 13), [(10, .var 11), (12, .var 13)]⟩

theorem f₄r_eq : f₄r = f₄.rename sw := by
  simp [f₄r, f₄_eq, DFact.rename, Side.rename, dec, Term.ren, sw]
theorem f₅r_eq : f₅r = f₅.rename sw := by
  simp [f₅r, f₅_eq, DFact.rename, Side.rename, mal, Term.ren, sw]

/-- `f₆ = [dec(Y₁, Y₂) ▷ x | Y₁ ▷ enc(x, y), Y₂ ▷ y]` -/
def f₆ : DFact Mal := ⟨dec (.var 10) (.var 12), .var 0, [(10, enc (.var 0) (.var 1)), (12, .var 1)]⟩
/-- `f₇ = [mal(Y₁, Y₂) ▷ enc(z, y) | Y₁ ▷ enc(x, y), Y₂ ▷ z]` -/
def f₇ : DFact Mal :=
  ⟨mal (.var 10) (.var 12), enc (.var 2) (.var 1), [(10, enc (.var 0) (.var 1)), (12, .var 2)]⟩
/-- `f₈ = [dec(w₁, Y₂) ▷ b | Y₂ ▷ k]` -/
def f₈ : DFact Mal := ⟨dec w₁ (.var 12), b, [(12, k)]⟩
/-- `f₉ = [mal(w₁, Y₂) ▷ enc(z, k) | Y₂ ▷ z]` -/
def f₉ : DFact Mal := ⟨mal w₁ (.var 12), enc (.var 2) k, [(12, .var 2)]⟩
/-- `f₁₀ = [w₁ ∼ mal(w₁, Y₂) | Y₂ ▷ b]` -/
def f₁₀ : EFact Mal := ⟨w₁, mal w₁ (.var 12), [(12, b)]⟩
/-- `f₁₁ = [w₁ ∼ mal(w₁, b)]` -/
def f₁₁ : EFact Mal := ⟨w₁, mal w₁ b, []⟩

def kb₁ : KB Mal := ⟨f₆ :: kbInit.facts, []⟩
def kb₂ : KB Mal := ⟨f₇ :: kb₁.facts, []⟩
def kb₃ : KB Mal := ⟨f₈ :: kb₂.facts, []⟩
def kb₄ : KB Mal := ⟨f₉ :: kb₃.facts, []⟩
def kb₅ : KB Mal := ⟨kb₄.facts, [f₁₀]⟩
def kb₆ : KB Mal := ⟨kb₄.facts, [f₁₁, f₁₀]⟩

theorem rule_dec : (dec (enc (.var 0) (.var 1)) (.var 1), (.var 0 : Term Mal)) ∈ Rmal.rules := by
  simp [Rmal]
theorem rule_mal : (mal (enc (.var 0) (.var 1)) (.var 2), enc (.var 2) (.var 1)) ∈ Rmal.rules := by
  simp [Rmal]

/-- The mgu of `dec(enc(x, y), y)` and `dec(y₁, y₂)`. -/
def σ₁ : Nat → Term Mal := fun x => if x = 11 then enc (.var 0) (.var 1) else if x = 13 then .var 1 else .var x
/-- The mgu of `mal(enc(x, y), z)` and `mal(y₁, y₂)`. -/
def σ₂ : Nat → Term Mal := fun x => if x = 11 then enc (.var 0) (.var 1) else if x = 13 then .var 2 else .var x
/-- The mgu of `enc(b, k)` and `enc(x, y)`. -/
def σ₃ : Nat → Term Mal := fun x => if x = 0 then b else if x = 1 then k else .var x
/-- The mgu of `enc(z, k)` and `enc(b, k)`. -/
def σ₄ : Nat → Term Mal := fun x => if x = 2 then b else .var x

theorem mgu₁ : IsMGU σ₁ (dec (enc (.var 0) (.var 1)) (.var 1)) (dec (.var 11) (.var 13)) := by
  refine ⟨by simp [σ₁, dec, enc], fun θ h => ⟨θ, fun x => ?_⟩, fun x h1 h2 => ?_, fun x _ y hy => ?_,
    fun x => ?_⟩
  · simp [dec, enc] at h
    by_cases h11 : x = 11
    · subst h11; simp [σ₁, enc, h.1]
    · by_cases h13 : x = 13
      · subst h13; simp [σ₁, h.2]
      · simp [σ₁, h11, h13]
  · simp [Term.vars, dec, enc] at h1 h2
    simp [σ₁, h2.1, h2.2]
  · by_cases h11 : x = 11
    · subst h11; simp [σ₁, Term.vars, enc] at hy; simp [Term.vars, dec, enc]; omega
    · by_cases h13 : x = 13
      · subst h13; simp [σ₁, Term.vars] at hy; simp [Term.vars, dec, enc]; omega
      · simp [σ₁, h11, h13, Term.vars] at hy; subst hy; assumption
  · by_cases h11 : x = 11
    · subst h11; simp [σ₁, enc]
    · by_cases h13 : x = 13
      · subst h13; simp [σ₁]
      · simp [σ₁, h11, h13]


theorem mgu₂ : IsMGU σ₂ (mal (enc (.var 0) (.var 1)) (.var 2)) (mal (.var 11) (.var 13)) := by
  refine ⟨by simp [σ₂, mal, enc], fun θ h => ⟨θ, fun x => ?_⟩, fun x h1 h2 => ?_, fun x _ y hy => ?_,
    fun x => ?_⟩
  · simp [mal, enc] at h
    by_cases h11 : x = 11
    · subst h11; simp [σ₂, enc, h.1]
    · by_cases h13 : x = 13
      · subst h13; simp [σ₂, h.2]
      · simp [σ₂, h11, h13]
  · simp [Term.vars, mal, enc] at h1 h2
    simp [σ₂, h2.1, h2.2]
  · by_cases h11 : x = 11
    · subst h11; simp [σ₂, Term.vars, enc] at hy; simp [Term.vars, mal, enc]; omega
    · by_cases h13 : x = 13
      · subst h13; simp [σ₂, Term.vars] at hy; simp [Term.vars, mal, enc]; omega
      · simp [σ₂, h11, h13, Term.vars] at hy; subst hy; assumption
  · by_cases h11 : x = 11
    · subst h11; simp [σ₂, enc]
    · by_cases h13 : x = 13
      · subst h13; simp [σ₂]
      · simp [σ₂, h11, h13]

theorem mgu₃ : IsMGU σ₃ (enc b k) (enc (.var 0) (.var 1)) := by
  refine ⟨by simp [σ₃, enc], fun θ h => ⟨θ, fun x => ?_⟩, fun x h1 h2 => ?_, fun x _ y hy => ?_,
    fun x => ?_⟩
  · simp [enc] at h
    by_cases h0 : x = 0
    · subst h0; rw [← h.1]; simp [σ₃]
    · by_cases h1 : x = 1
      · subst h1; rw [← h.2]; simp [σ₃]
      · simp [σ₃, h0, h1]
  · simp [Term.vars, enc] at h1 h2
    simp [σ₃, h2.1, h2.2]
  · by_cases h0 : x = 0
    · subst h0; simp [σ₃, Term.vars] at hy
    · by_cases h1 : x = 1
      · subst h1; simp [σ₃, Term.vars] at hy
      · simp [σ₃, h0, h1, Term.vars] at hy; subst hy; assumption
  · by_cases h0 : x = 0
    · subst h0; simp [σ₃]
    · by_cases h1 : x = 1
      · subst h1; simp [σ₃]
      · simp [σ₃, h0, h1]

theorem mgu₄ : IsMGU σ₄ (enc (.var 2) k) (enc b k) := by
  refine ⟨by simp [σ₄, enc], fun θ h => ⟨θ, fun x => ?_⟩, fun x h1 h2 => ?_, fun x _ y hy => ?_,
    fun x => ?_⟩
  · simp [enc] at h
    by_cases h2 : x = 2
    · subst h2; simp [σ₄, h]
    · simp [σ₄, h2]
  · simp [Term.vars, enc] at h1 h2
    simp [σ₄, h1]
  · by_cases h2 : x = 2
    · subst h2; simp [σ₄, Term.vars] at hy
    · simp [σ₄, h2, Term.vars] at hy; subst hy; assumption
  · by_cases h2 : x = 2
    · subst h2; simp [σ₄]
    · simp [σ₄, h2]

theorem mgu₅ : IsMGU Term.idS b b := by
  refine ⟨rfl, fun θ _ => ⟨θ, fun x => by simp [Term.idS]⟩, fun x _ _ => rfl, fun x h y hy => ?_,
    fun x => by simp [Term.idS]⟩
  simp [Term.idS, Term.vars] at hy; subst hy; exact h

/-! The six steps of Example 7. -/

theorem f₆_solved : ¬ f₆.Solved := by
  intro h; obtain ⟨x, hx⟩ := h (10, enc (.var 0) (.var 1)) (by simp [f₆]); simp [enc] at hx
theorem f₇_solved : ¬ f₇.Solved := by
  intro h; obtain ⟨x, hx⟩ := h (10, enc (.var 0) (.var 1)) (by simp [f₇]); simp [enc] at hx
theorem f₈_solved : ¬ f₈.Solved := by
  intro h; obtain ⟨x, hx⟩ := h (12, k) (by simp [f₈]); simp at hx
theorem f₉_solved : f₉.Solved := by simp [f₉, DFact.Solved, Side.Solved]

/-- Narrowing on `f₄` with `dec(enc(x, y), y) → x` adds `f₆`. -/
theorem step₁ (ch : RecipeChoice Mal) : SatStep Rmal ch kbInit kb₁ := by
  have e : (⟨f₄r.R, (Ctx.hole.fill (.var 0)).subst σ₁, f₄r.side.subst σ₁⟩ : DFact Mal) = f₆ := by
    simp [f₄r, f₆, σ₁, Ctx.fill, Side.subst, dec, enc]
  have h := SatStep.narrowing (R := Rmal) (ch := ch) (kb := kbInit) f₄r
    ⟨f₄, by simp [kbInit], sw, sw_bij, f₄r_eq⟩ (by simp [f₄r, DFact.Solved, Side.Solved]) .hole
    (dec (.var 11) (.var 13)) rfl (by simp [dec]) _ _ rule_dec σ₁ mgu₁
    (by intro x hx; simp [f₄r, DFact.Vars, Term.vars, dec] at hx; simp [Term.vars, dec, enc]; omega)
    ((update_unsolved (by rw [e]; exact f₆_solved)).2 rfl)
  rw [e] at h; exact h

/-- Narrowing on `f₅` with `mal(enc(x, y), z) → enc(z, y)` adds `f₇`. -/
theorem step₂ (ch : RecipeChoice Mal) : SatStep Rmal ch kb₁ kb₂ := by
  have e : (⟨f₅r.R, (Ctx.hole.fill (enc (.var 2) (.var 1))).subst σ₂, f₅r.side.subst σ₂⟩ :
      DFact Mal) = f₇ := by
    simp [f₅r, f₇, σ₂, Ctx.fill, Side.subst, mal, enc]
  have h := SatStep.narrowing (R := Rmal) (ch := ch) (kb := kb₁) f₅r
    ⟨f₅, by simp [kb₁, kbInit], sw, sw_bij, f₅r_eq⟩ (by simp [f₅r, DFact.Solved, Side.Solved]) .hole
    (mal (.var 11) (.var 13)) rfl (by simp [mal]) _ _ rule_mal σ₂ mgu₂
    (by intro x hx; simp [f₅r, DFact.Vars, Term.vars, mal] at hx; simp [Term.vars, mal, enc]; omega)
    ((update_unsolved (by rw [e]; exact f₇_solved)).2 rfl)
  rw [e] at h; exact h

theorem f₁_mem {Fs : List (DFact Mal)} (h : f₁ ∈ Fs) : MemRen f₁ Fs :=
  ⟨f₁, h, id, bijective_id, (DFact.rename_id _).symm⟩

theorem f₁_novars (x : Nat) : ¬ f₁.Vars x := by
  simp [f₁, DFact.Vars, Term.vars, enc]

/-- F-Solving `f₆` with `f₁` adds `f₈`. -/
theorem step₃ (ch : RecipeChoice Mal) : SatStep Rmal ch kb₂ kb₃ := by
  have e : (⟨f₆.R.subst (Term.upd Term.idS 10 f₁.R), f₆.t.subst σ₃,
      Side.subst σ₃ ([] ++ [(12, .var 1)]) ++ f₁.side.subst σ₃⟩ : DFact Mal) = f₈ := by
    simp [f₆, f₈, f₁, σ₃, Side.subst, dec, Term.upd, Term.idS]
  have h := SatStep.fSolving (R := Rmal) (ch := ch) (kb := kb₂) f₆ f₁
    ⟨f₆, by simp [kb₂, kb₁], id, bijective_id, (DFact.rename_id _).symm⟩
    (f₁_mem (by simp [kb₂, kb₁, kbInit])) (by simp [f₁, DFact.Solved, Side.Solved])
    [] [(12, .var 1)] 10 (enc (.var 0) (.var 1)) (by simp [f₆]) (by simp) (by simp [enc]) σ₃ mgu₃
    (fun x _ => f₁_novars x) ((update_unsolved (by rw [e]; exact f₈_solved)).2 rfl)
  rw [e] at h; exact h

/-- `k` is not generated by the facts of `kb₃`. -/
theorem not_gen_k : ¬ Generated kb₃.facts k := by
  rintro ⟨_, h⟩
  rcases gen_inv h with ⟨x, hx⟩ | ⟨f, hf, hs, σ, he, _⟩
  · simp at hx
  · simp [kb₃, kb₂, kb₁, kbInit] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact f₈_solved hs
    · exact f₇_solved hs
    · exact f₆_solved hs
    all_goals simp [f₅_eq, f₄_eq, f₃_eq, f₁_t_subst, f₂, enc, dec, mal] at he

theorem not_gen_enc_z_k : ¬ Generated kb₃.facts (enc (.var 2) k) := by
  rintro ⟨_, h⟩
  rcases gen_inv h with ⟨x, hx⟩ | ⟨f, hf, hs, σ, he, hside⟩
  · simp [enc] at hx
  · simp [kb₃, kb₂, kb₁, kbInit] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact f₈_solved hs
    · exact f₇_solved hs
    · exact f₆_solved hs
    · simp [f₅_eq, mal, enc] at he
    · simp [f₄_eq, dec, enc] at he
    · rw [f₃_eq] at he hside
      simp [enc] at he
      have := hside (2, .var 3) (by simp)
      simp only [Term.subst_var] at this
      rw [← he.2] at this
      exact not_gen_k this
    · simp [f₂, enc] at he
    · simp [f₁_t_subst, enc] at he

/-- F-Solving `f₇` with `f₁` adds the solved fact `f₉`. -/
theorem step₄ (ch : RecipeChoice Mal) : SatStep Rmal ch kb₃ kb₄ := by
  have e : (⟨f₇.R.subst (Term.upd Term.idS 10 f₁.R), f₇.t.subst σ₃,
      Side.subst σ₃ ([] ++ [(12, .var 2)]) ++ f₁.side.subst σ₃⟩ : DFact Mal) = f₉ := by
    simp [f₇, f₉, f₁, σ₃, Side.subst, mal, enc, Term.upd, Term.idS]
  have hu : Update ch kb₃ f₉ kb₄ :=
    (update_useful f₉_solved not_gen_enc_z_k
      (no_canon (by simp [f₉, Term.vars, enc]) (by simp [f₉]))).2 rfl
  have h := SatStep.fSolving (R := Rmal) (ch := ch) (kb := kb₃) f₇ f₁
    ⟨f₇, by simp [kb₃, kb₂], id, bijective_id, (DFact.rename_id _).symm⟩
    (f₁_mem (by simp [kb₃, kb₂, kb₁, kbInit])) (by simp [f₁, DFact.Solved, Side.Solved])
    [] [(12, .var 2)] 10 (enc (.var 0) (.var 1)) (by simp [f₇]) (by simp) (by simp [enc]) σ₃ mgu₃
    (fun x _ => f₁_novars x) (e ▸ hu)
  exact h

/-- Unifying `f₁` and `f₉` adds `f₁₀`. -/
theorem step₅ (ch : RecipeChoice Mal) : SatStep Rmal ch kb₄ kb₅ := by
  have e : (⟨f₁.R, f₉.R, f₁.side.subst σ₄ ++ f₉.side.subst σ₄⟩ : EFact Mal) = f₁₀ := by
    simp [f₁, f₉, f₁₀, σ₄, Side.subst]
  have h := SatStep.unifying (R := Rmal) (ch := ch) (kb := kb₄) f₁ f₉
    (f₁_mem (by simp [kb₄, kb₃, kb₂, kb₁, kbInit]))
    ⟨f₉, by simp [kb₄], id, bijective_id, (DFact.rename_id _).symm⟩
    (by simp [f₁, DFact.Solved, Side.Solved]) f₉_solved σ₄ mgu₄
    (fun x hx => absurd hx (f₁_novars x))
  rw [e] at h; exact h

/-- E-Solving `f₁₀` with `f₂` adds `f₁₁`. -/
theorem step₆ (ch : RecipeChoice Mal) : SatStep Rmal ch kb₅ kb₆ := by
  have e : (⟨f₁₀.U.subst (Term.upd Term.idS 12 f₂.R), f₁₀.V.subst (Term.upd Term.idS 12 f₂.R),
      Side.subst Term.idS ([] ++ []) ++ f₂.side.subst Term.idS⟩ : EFact Mal) = f₁₁ := by
    simp [f₁₀, f₁₁, f₂, Side.subst, mal, Term.upd, Term.idS]
  have h := SatStep.eSolving (R := Rmal) (ch := ch) (kb := kb₅) f₁₀ f₂
    ⟨f₁₀, by simp [kb₅], id, bijective_id, (EFact.rename_id _).symm⟩
    ⟨f₂, by simp [kb₅, kb₄, kb₃, kb₂, kb₁, kbInit], id, bijective_id, (DFact.rename_id _).symm⟩
    (by simp [f₂, DFact.Solved, Side.Solved]) [] [] 12 b (by simp [f₁₀]) (by simp) (by simp)
    Term.idS (by simpa [f₂] using mgu₅)
    (fun x _ => by simp [f₂, DFact.Vars, Term.vars])
  rw [e] at h; exact h

/-- **Example 7**: from `Init(ϕ₂)`, Narrowing (`f₆`, `f₇`), F-Solving (`f₈`, `f₉`), Unifying
(`f₁₀`) and E-Solving (`f₁₁`) produce the knowledge base `kb₆`, which contains the solved
deduction fact `f₉ = [mal(w₁, Y₂) ▷ enc(z, k) | Y₂ ▷ z]` and the solved equational fact
`f₁₁ = [w₁ ∼ mal(w₁, b)]`. This holds for any recipe choice `ch`. -/
theorem example7 (ch : RecipeChoice Mal) (kb₀ : KB Mal) (h₀ : Init ch sigMal ϕ₂ kb₀) :
    SatStar Rmal ch kb₀ kb₆ ∧ f₉ ∈ kb₆.facts ∧ f₉.Solved ∧ f₁₁ ∈ kb₆.eqs ∧ f₁₁.Solved := by
  rw [(example6 ch kb₀).1 h₀]
  refine ⟨?_, by simp [kb₆, kb₄], f₉_solved, by simp [kb₆], by simp [f₁₁, EFact.Solved, Side.Solved]⟩
  exact .tail (.tail (.tail (.tail (.tail (.tail (.refl _) (step₁ ch)) (step₂ ch)) (step₃ ch))
    (step₄ ch)) (step₅ ch)) (step₆ ch)


/-! ### Example 9 -/

/-- Saturation never removes equational facts. -/
theorem satStep_eqs {ch : RecipeChoice Mal} {kb kb' : KB Mal} (h : SatStep Rmal ch kb kb')
    {e : EFact Mal} (he : e ∈ kb.eqs) : e ∈ kb'.eqs := by
  have hu : ∀ {f kb'}, Update ch kb f kb' → e ∈ kb'.eqs := by
    intro f kb' hu; cases hu <;> simp [he]
  cases h with
  | narrowing _ _ _ _ _ _ _ _ _ _ _ _ _ h => exact hu h
  | fSolving _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => exact hu h
  | unifying => simp [he]
  | eSolving => simp [he]

theorem satStar_eqs {ch : RecipeChoice Mal} {kb kb' : KB Mal} (h : SatStar Rmal ch kb kb')
    {e : EFact Mal} (he : e ∈ kb.eqs) : e ∈ kb'.eqs := by
  induction h with
  | refl => exact he
  | tail _ hs ih => exact satStep_eqs hs ih

/-- **Example 9**: the procedure for static equivalence answers no on `ϕ₁` and `ϕ₂`: any
knowledge base `kb` obtained by continuing the saturation of Example 7 contains
`f₁₁ = [w₁ ∼ mal(w₁, b)]`, whereas `(w₁ ≠_{E_mal} mal(w₁, b))ϕ₁`, so the check of `kb` in `ϕ₁`
fails, whatever the knowledge base `kb'` computed for `ϕ₁`. -/
theorem example9 (ch : RecipeChoice Mal) (kb' kb : KB Mal) (h : SatStar Rmal ch kb₆ kb) :
    ¬ staticAnswer Rmal ϕ₁ ϕ₂ kb' kb := by
  intro ⟨_, _, _, hchk⟩
  have hmem : f₁₁ ∈ kb.eqs := satStar_eqs h (by simp [kb₆])
  have := hchk f₁₁ hmem (by simp [f₁₁, EFact.Solved, Side.Solved]) (by simp [f₁₁, Side.Distinct])
  simp only [f₁₁] at this
  rw [Term.subst_param, show (mal w₁ b).subst (Side.toSubst ([] : Side Mal)) = mal w₁ b by
    simp [mal, Side.toSubst]] at this
  exact example2_neq_ϕ₁ this

/-- The same answer for any saturated knowledge bases, from the correctness of the procedure
(Theorem 1) and Example 2; this needs the convergence of `R_{E_mal}` (its termination is
`Rmal_terminating`; its confluence is not formalized). -/
theorem example9_saturated (hconv : Convergent Rmal) {ch : RecipeChoice Mal} {kb₁ kb₂ : KB Mal}
    (h₁ : SatKB Rmal ch sigMal ϕ₁ kb₁) (h₂ : SatKB Rmal ch sigMal ϕ₂ kb₂) :
    ¬ staticAnswer Rmal ϕ₁ ϕ₂ kb₁ kb₂ :=
  fun h => example2 ((static_correct hconv h₁ h₂).1 h)

/-! ### Example 10 -/

/-- **Example 10**: `f₉ = [mal(w₁, Y₂) ▷ enc(z, k) | Y₂ ▷ z]` holds in `ϕ₂`: if `ϕ₂ ⊢ t₁` with
recipe `R₂`, then `ϕ₂ ⊢ enc(t₁, k)` with recipe `mal(w₁, R₂)`. -/
theorem example10 : f₉.Holds Rmal ϕ₂ := by
  intro τ ρ _ hside
  obtain ⟨⟨hn, hp⟩, heq⟩ := hside (12, .var 2) (by simp [f₉])
  simp only [Term.subst_var] at heq
  refine ⟨⟨fun n h => ?_, fun w h => ?_⟩, ?_⟩
  · simp [f₉, mal, Term.names] at h
    exact hn n h
  · simp [f₉, mal, Term.params] at h
    rcases h with rfl | h
    · simp [ϕ₂]
    · exact hp w h
  · have h1 : EqE Rmal (mal (enc b k) (ϕ₂.apply (ρ 12))) (enc (ϕ₂.apply (ρ 12)) k) :=
      step_root rule_mal (fun i => if i = 0 then b else if i = 1 then k else ϕ₂.apply (ρ 12))
        (by simp [mal, enc]) (by simp [enc])
    have h2 := EqE.fill (Ctx.app .enc [] .hole [k]) heq
    simp only [Ctx.fill, List.nil_append] at h2
    simpa [f₉, mal, enc, ϕ₂, Frame.apply] using h1.trans h2

end CK.Examples
