import ComputingKnowledge.HomTheory

/-!
# Section 5.3 — Without fairness, the saturation does not terminate for `E_hom`

For the frame `ϕ = ν a, b. {w ↦ pair(a, b)}`, an infinite run of the saturation (with any
choice of recipes for `⊕`) adds, after `[enc(X, Y) ▷ pair(enc(x, z), enc(y, z)) | X ▷ pair(x, y),
Y ▷ z]` (Narrowing of the fact of `enc` with R4), the solved facts

    [enc(…enc(w, X₁)…, Xₙ) ▷ pair(enc(…enc(a, z₁)…, zₙ), enc(…enc(b, z₁)…, zₙ)) | X₁ ▷ z₁, …, Xₙ ▷ zₙ]

one for each `n` (F-Solving).  This run is not fair: Narrowing of `[fst(X) ▷ fst(x) | X ▷ x]`
with R1 is enabled from the start but never taken (it would eventually make `a` and `b`
deducible, and the facts above redundant).
-/

namespace CK.HomT

open CK

/-! ### The facts of the run -/

/-- The recipe and term variables `Xₖ`, `zₖ`. -/
def Xv (k : Nat) : Nat := 1000 + 2 * k
def zv (k : Nat) : Nat := 1001 + 2 * k

abbrev na : Tm := .name 0
abbrev nb : Tm := .name 1

/-- `enc(…enc(c, z₁)…, zₖ)` -/
def ea (c : Tm) : Nat → Tm
  | 0 => c
  | k + 1 => .app .enc [ea c k, .var (zv (k + 1))]

/-- `enc(…enc(w, X₁)…, Xₖ)` -/
def MR : Nat → Tm
  | 0 => .param 0
  | k + 1 => .app .enc [MR k, .var (Xv (k + 1))]

/-- `Xₖ ▷ zₖ, …, X₁ ▷ z₁` -/
def SS : Nat → Side Hom
  | 0 => []
  | k + 1 => (Xv (k + 1), .var (zv (k + 1))) :: SS k

/-- The `k`-th solved fact; `P 0 = [w ▷ pair(a, b)]`. -/
def P (k : Nat) : DFact Hom := ⟨MR k, .app .pair [ea na k, ea nb k], SS k⟩

/-- The fact obtained by Narrowing the fact of `enc` with R4. -/
def U : DFact Hom :=
  ⟨.app .enc [.var 10, .var 12], .app .pair [.app .enc [.var 0, .var 13], .app .enc [.var 1, .var 13]],
    [(10, .app .pair [.var 0, .var 1]), (12, .var 13)]⟩

/-- The facts of `Init(ϕ)`, in the order of the knowledge base. -/
def F0 : List (DFact Hom) :=
  [symFact .dec 2, symFact .enc 2, symFact .pair 2, symFact .snd 1, symFact .fst 1, P 0]

/-- The facts after `j` steps. -/
def FL : Nat → List (DFact Hom)
  | 0 => F0
  | 1 => U :: F0
  | n + 2 => P (n + 1) :: FL (n + 1)

theorem symFact_fst : symFact Hom.fst 1 =
    ⟨.app .fst [.var 0], .app .fst [.var 1], [(0, .var 1)]⟩ := rfl
theorem symFact_snd : symFact Hom.snd 1 =
    ⟨.app .snd [.var 0], .app .snd [.var 1], [(0, .var 1)]⟩ := rfl
theorem symFact_pair : symFact Hom.pair 2 =
    ⟨.app .pair [.var 0, .var 2], .app .pair [.var 1, .var 3], [(0, .var 1), (2, .var 3)]⟩ := rfl
theorem symFact_enc : symFact Hom.enc 2 =
    ⟨.app .enc [.var 0, .var 2], .app .enc [.var 1, .var 3], [(0, .var 1), (2, .var 3)]⟩ := rfl
theorem symFact_dec : symFact Hom.dec 2 =
    ⟨.app .dec [.var 0, .var 2], .app .dec [.var 1, .var 3], [(0, .var 1), (2, .var 3)]⟩ := rfl

theorem mem_SS {k : Nat} {p : Nat × Tm} : p ∈ SS k ↔ ∃ i, 1 ≤ i ∧ i ≤ k ∧ p = (Xv i, .var (zv i)) := by
  induction k with
  | zero => simp [SS]; intro i h1 h2; omega
  | succ k ih =>
    simp only [SS, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, h1, h2, rfl⟩)
      · exact ⟨k + 1, by omega, by omega, rfl⟩
      · exact ⟨i, h1, by omega, rfl⟩
    · rintro ⟨i, h1, h2, rfl⟩
      by_cases h : i = k + 1
      · subst h; exact Or.inl rfl
      · exact Or.inr ⟨i, h1, by omega, rfl⟩

theorem vars_ea {c : Tm} (hc : c.Ground) {k x : Nat} :
    (ea c k).vars x ↔ ∃ i, 1 ≤ i ∧ i ≤ k ∧ x = zv i := by
  induction k with
  | zero =>
    simp only [ea]
    constructor
    · intro h; obtain ⟨n, hn⟩ := hc _ h; cases hn
    · rintro ⟨i, h1, h2, _⟩; omega
  | succ k ih =>
    simp only [ea, Term.vars, Term.occ_app, List.mem_cons, List.not_mem_nil, or_false] at ih ⊢
    constructor
    · rintro ⟨t, rfl | rfl, ht⟩
      · obtain ⟨i, h1, h2, rfl⟩ := ih.1 ht; exact ⟨i, h1, by omega, rfl⟩
      · simp at ht; exact ⟨k + 1, by omega, by omega, ht⟩
    · rintro ⟨i, h1, h2, rfl⟩
      by_cases h : i = k + 1
      · subst h; exact ⟨_, Or.inr rfl, by simp⟩
      · exact ⟨_, Or.inl rfl, ih.2 ⟨i, h1, by omega, rfl⟩⟩

theorem vars_MR {k x : Nat} : (MR k).vars x → ∃ i, 1 ≤ i ∧ i ≤ k ∧ x = Xv i := by
  induction k with
  | zero => simp [MR, Term.vars]
  | succ k ih =>
    simp only [MR, Term.vars, Term.occ_app, List.mem_cons, List.not_mem_nil, or_false] at ih ⊢
    rintro ⟨t, rfl | rfl, ht⟩
    · obtain ⟨i, h1, h2, rfl⟩ := ih ht; exact ⟨i, h1, by omega, rfl⟩
    · simp at ht; exact ⟨k + 1, by omega, by omega, ht⟩

theorem na_ground : na.Ground := fun q h => by simp at h; exact ⟨0, h⟩
theorem nb_ground : nb.Ground := fun q h => by simp at h; exact ⟨1, h⟩

theorem ea_subst {c : Tm} (hc : c.Ground) {k : Nat} {σ : Nat → Tm}
    (h : ∀ i, 1 ≤ i → i ≤ k → σ (zv i) = .var (zv i)) : (ea c k).subst σ = ea c k := by
  rw [← Term.subst_id (ea c k)]
  rw [Term.subst_id]
  exact (Term.subst_congr (σ := σ) (τ := Term.idS) fun x hx => by
    obtain ⟨i, h1, h2, rfl⟩ := (vars_ea hc).1 hx
    exact h i h1 h2).trans (Term.subst_id _)

/-- The variables of `P k` are among the `Xᵢ`, `zᵢ` for `i ≤ k`. -/
theorem vars_P {k x : Nat} (h : (P k).Vars x) : ∃ i, 1 ≤ i ∧ i ≤ k ∧ (x = Xv i ∨ x = zv i) := by
  rcases h with h | h | ⟨p, hp, h⟩
  · obtain ⟨i, h1, h2, rfl⟩ := vars_MR h; exact ⟨i, h1, h2, Or.inl rfl⟩
  · simp only [P, Term.vars, Term.occ_app, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with ⟨t, rfl | rfl, ht⟩
    · obtain ⟨i, h1, h2, rfl⟩ := (vars_ea na_ground).1 ht; exact ⟨i, h1, h2, Or.inr rfl⟩
    · obtain ⟨i, h1, h2, rfl⟩ := (vars_ea nb_ground).1 ht; exact ⟨i, h1, h2, Or.inr rfl⟩
  · obtain ⟨i, h1, h2, rfl⟩ := mem_SS.1 hp
    rcases h with rfl | h
    · exact ⟨i, h1, h2, Or.inl rfl⟩
    · simp [Term.vars] at h; exact ⟨i, h1, h2, Or.inr h⟩

/-! ### The depth of `a` -/

/-- `aD(enc(…enc(a, t₁)…, tₖ)) = k`. -/
def aD : Tm → Option Nat
  | .atom (.name 0) => some 0
  | .app .enc [t, _] => (aD t).map (· + 1)
  | _ => none

/-- `aD(u)` for the first argument of `pair`. -/
def firstA : Tm → Option Nat
  | .app .pair [u, _] => aD u
  | _ => none

theorem aD_ea_subst (σ : Nat → Tm) : ∀ k, aD ((ea na k).subst σ) = some k
  | 0 => by simp [ea, aD]
  | k + 1 => by simp [ea, aD, aD_ea_subst σ k]

theorem aD_var (x : Nat) : aD (.var x) = none := by simp [aD]


/-! ### What the knowledge bases generate -/

/-- The facts of the symbols. -/
def symL : List (DFact Hom) :=
  [symFact .dec 2, symFact .enc 2, symFact .pair 2, symFact .snd 1, symFact .fst 1]

/-- No generated term contains `a` at the end of a chain of `enc`: `a` is not deducible. -/
theorem noA {Fs : List (DFact Hom)} (hOK : ∀ f ∈ Fs, f.Solved → f ∈ symL ∨ ∃ m, f = P m)
    {N u : Tm} (h : Gen Fs N u) : ∀ k, aD u ≠ some k := by
  induction h with
  | var x => intro k; simp [aD]
  | fact f hf hs σ ρ gu _ _ _ ih =>
    intro k hk
    rcases hOK f hf hs with h | ⟨m, rfl⟩
    · simp only [symL, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · simp [symFact_dec, aD] at hk
      · rw [symFact_enc] at hk ih
        simp only [Term.subst_app, Term.subst_var, List.map_cons, List.map_nil, aD,
          Option.map_eq_some_iff] at hk
        obtain ⟨k', hk', -⟩ := hk
        exact ih (0, .var 1) (by simp) k' (by simpa using hk')
      · simp [symFact_pair, aD] at hk
      · simp [symFact_snd, aD] at hk
      · simp [symFact_fst, aD] at hk
    · simp [P, aD] at hk

/-- `pair(u₁, u₂)` is not generated if `a` is deeper in `u₁` than in the facts `P m`. -/
theorem noPair {n : Nat} {Fs : List (DFact Hom)}
    (hOK : ∀ f ∈ Fs, f.Solved → f ∈ symL ∨ ∃ m, m ≤ n ∧ f = P m) {u₁ u₂ : Tm} {k : Nat}
    (hk : aD u₁ = some k) (hn : n < k) : ¬ Generated Fs (.app .pair [u₁, u₂]) := by
  rintro ⟨N, h⟩
  have hOK' : ∀ f ∈ Fs, f.Solved → f ∈ symL ∨ ∃ m, f = P m := fun f hf hs =>
    (hOK f hf hs).imp id fun ⟨m, _, e⟩ => ⟨m, e⟩
  obtain ⟨f, hf, hs, σ, ρ, -, he, -, hgen⟩ := h.inv (by intro x; simp)
  rcases hOK f hf hs with h | ⟨m, hm, rfl⟩
  · simp only [symL, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · simp [symFact_dec] at he
    · simp [symFact_enc] at he
    · rw [symFact_pair] at he hgen
      simp only [Term.subst_app, Term.subst_var, List.map_cons, List.map_nil, Term.app.injEq,
        List.cons.injEq, true_and] at he
      obtain ⟨rfl, -⟩ := he
      exact noA hOK' (hgen (0, .var 1) (by simp)) k (by simpa using hk)
    · simp [symFact_snd] at he
    · simp [symFact_fst] at he
  · simp only [P, Term.subst_app, List.map_cons, List.map_nil, Term.app.injEq, List.cons.injEq,
      true_and] at he
    obtain ⟨rfl, -⟩ := he
    rw [aD_ea_subst] at hk
    cases hk; omega

/-! ### The knowledge bases of the run -/

theorem mem_FL {j : Nat} {f : DFact Hom} (h : f ∈ FL j) :
    f ∈ symL ∨ f = U ∨ ∃ m, m + 1 ≤ max j 1 ∧ f = P m := by
  induction j with
  | zero =>
    simp only [FL, F0, symL, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    rcases h with h | h | h | h | h | rfl
    all_goals first | exact Or.inl (by simp [h]) | exact Or.inr (Or.inr ⟨0, by omega, rfl⟩)
  | succ j ih =>
    cases j with
    | zero =>
      simp only [FL, F0, symL, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with rfl | h | h | h | h | h | rfl
      · exact Or.inr (Or.inl rfl)
      all_goals first | exact Or.inl (by simp [h]) | exact Or.inr (Or.inr ⟨0, by omega, rfl⟩)
    | succ j =>
      simp only [FL, List.mem_cons] at h
      rcases h with rfl | h
      · exact Or.inr (Or.inr ⟨j + 1, by omega, rfl⟩)
      · rcases ih h with h | h | ⟨m, hm, rfl⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨m, by omega, rfl⟩)

theorem U_unsolved : ¬ U.Solved := fun h => by
  obtain ⟨x, hx⟩ := h (10, .app .pair [.var 0, .var 1]) (by simp [U])
  cases hx

theorem FL_ok {j : Nat} : ∀ f ∈ FL j, f.Solved → f ∈ symL ∨ ∃ m, m + 1 ≤ max j 1 ∧ f = P m := by
  intro f hf hs
  rcases mem_FL hf with h | rfl | h
  · exact Or.inl h
  · exact absurd hs U_unsolved
  · exact Or.inr h

theorem U_mem : ∀ n, U ∈ FL (n + 1)
  | 0 => by simp [FL]
  | n + 1 => List.mem_cons_of_mem _ (U_mem n)

theorem P_mem : ∀ n, P n ∈ FL (n + 1)
  | 0 => by simp [FL, F0]
  | n + 1 => by simp [FL]

theorem F0_sub : ∀ j, ∀ f ∈ F0, f ∈ FL j
  | 0, _, h => h
  | 1, _, h => List.mem_cons_of_mem _ h
  | n + 2, f, h => List.mem_cons_of_mem _ (F0_sub (n + 1) f h)


/-! ### Canonical forms and `Init(ϕ)` -/

/-- A solved fact whose side conditions have distinct variables, all occurring in its term, is
in canonical form. -/
theorem no_canon {f : DFact Hom}
    (hkey : ∀ X X' x, (X, .var x) ∈ f.side → (X', .var x) ∈ f.side → X = X')
    (hin : ∀ X x, (X, .var x) ∈ f.side → f.t.vars x) : ∀ g, ¬ CanonStep f g := by
  intro g h
  cases h with
  | merge R t pre post Xi Xj x hs hj hfresh =>
    have := hkey Xj Xi x (by simp at hj ⊢; rcases hj with h | h <;> simp [h])
      (by simp)
    exact hfresh _ hj this
  | drop R t pre post Xi x hs ht hother => exact ht (hin Xi x (by simp))

theorem P_canon (k : Nat) : ∀ g, ¬ CanonStep (P k) g := by
  apply no_canon
  · intro X X' x h h'
    obtain ⟨i, -, -, e⟩ := mem_SS.1 h
    obtain ⟨i', -, -, e'⟩ := mem_SS.1 h'
    simp only [Prod.mk.injEq, Term.atom.injEq, Atom.var.injEq] at e e'
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨rfl, e'⟩ := e'
    simp only [zv, Xv] at e' ⊢; omega
  · intro X x h
    obtain ⟨i, h1, h2, e⟩ := mem_SS.1 h
    simp only [Prod.mk.injEq, Term.atom.injEq, Atom.var.injEq] at e
    obtain ⟨-, rfl⟩ := e
    exact Term.occ_app.2 ⟨_, by simp [P], (vars_ea na_ground).2 ⟨i, h1, h2, rfl⟩⟩

theorem P_solved (k : Nat) : (P k).Solved := by
  intro p hp
  obtain ⟨i, -, -, rfl⟩ := mem_SS.1 hp
  exact ⟨_, rfl⟩

/-- `ϕ = ν a, b. {w ↦ pair(a, b)}` -/
def homFrame : Frame Hom where
  bn := [0, 1]
  dom := [0]
  sub := fun _ => .app .pair [na, nb]
  ground := fun _ q h => by
    simp only [Term.occ_app, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with ⟨t, rfl | rfl, ht⟩ <;> simp at ht <;> exact ⟨_, ht⟩

theorem initFacts_hom : initFacts sigHom homFrame =
    [P 0, symFact .fst 1, symFact .snd 1, symFact .pair 2, symFact .enc 2, symFact .dec 2] := by
  simp [initFacts, Frame.freeNames, homFrame, Term.nameList, sigHom, P, MR, ea, SS]

theorem not_gen_app {Fs : List (DFact Hom)} {g : Hom} {ts : List Tm}
    (h : ∀ f ∈ Fs, f.Solved → ∀ σ : Nat → Tm, f.t.subst σ ≠ .app g ts) :
    ¬ Generated Fs (.app g ts) := by
  rintro ⟨N, h'⟩
  obtain ⟨f, hf, hs, σ, -, -, he, -⟩ := h'.inv (by intro x; simp)
  exact h f hf hs σ he.symm

theorem update_self {ch : RecipeChoice Hom} {kb : KB Hom} {f : DFact Hom} (hs : f.Solved)
    (hng : ¬ Generated kb.facts f.t) (hc : ∀ g, ¬ CanonStep f g) :
    Update ch kb f ⟨f :: kb.facts, kb.eqs⟩ :=
  .useful hs hng f ⟨.refl _, hc⟩

theorem init_hom (ch : RecipeChoice Hom) : Init ch sigHom homFrame ⟨F0, []⟩ := by
  unfold Init
  rw [initFacts_hom]
  refine .cons (update_self (P_solved 0) ?_ (P_canon 0)) ?_
  · rintro ⟨N, h⟩
    obtain ⟨f, hf, -⟩ := h.inv (by intro x; simp [P])
    simp at hf
  refine .cons (update_self (symFact_solved _ _) ?_ (symFact_canon _ _)) ?_
  · rw [symFact_fst]
    exact not_gen_app fun f hf _ σ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; subst hf; simp [P]
  refine .cons (update_self (symFact_solved _ _) ?_ (symFact_canon _ _)) ?_
  · rw [symFact_snd]
    exact not_gen_app fun f hf _ σ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp [P, symFact_fst]
  refine .cons (update_self (symFact_solved _ _) ?_ (symFact_canon _ _)) ?_
  · rw [symFact_pair]
    exact not_gen_app fun f hf _ σ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> simp [P, symFact_fst, symFact_snd, ea]
  refine .cons (update_self (symFact_solved _ _) ?_ (symFact_canon _ _)) ?_
  · rw [symFact_enc]
    exact not_gen_app fun f hf _ σ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> simp [P, symFact_fst, symFact_snd, symFact_pair]
  refine .cons (update_self (symFact_solved _ _) ?_ (symFact_canon _ _)) (.nil _)
  · rw [symFact_dec]
    exact not_gen_app fun f hf _ σ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl <;>
        simp [P, symFact_fst, symFact_snd, symFact_pair, symFact_enc]


/-! ### The unifiers -/

/-- Renames the variables `0, 1, 2, 3` of the facts of the symbols apart from those of the
rules. -/
def π0 (z : Nat) : Nat := swap 0 10 (swap 1 11 (swap 2 12 (swap 3 13 z)))

theorem π0_bij : Bijective π0 :=
  (swap_bij 0 10).comp ((swap_bij 1 11).comp ((swap_bij 2 12).comp (swap_bij 3 13)))

theorem enc_rename : (symFact Hom.enc 2).rename π0 =
    ⟨.app .enc [.var 10, .var 12], .app .enc [.var 11, .var 13], [(10, .var 11), (12, .var 13)]⟩ := by
  simp [symFact_enc, DFact.rename, Side.rename, Term.ren, π0, swap]

theorem fst_rename : (symFact Hom.fst 1).rename π0 =
    ⟨.app .fst [.var 10], .app .fst [.var 11], [(10, .var 11)]⟩ := by
  simp [symFact_fst, DFact.rename, Side.rename, Term.ren, π0, swap]

/-- The unifier of `enc(pair(x, y), z)` (R4) and `enc(x₁₁, x₁₃)`. -/
def σA : Nat → Tm := fun x =>
  if x = 11 then .app .pair [.var 0, .var 1] else if x = 2 then .var 13 else .var x

theorem mgu_A : IsMGU σA (.app .enc [.app .pair [.var 0, .var 1], .var 2])
    (.app .enc [.var 11, .var 13]) := by
  refine ⟨by simp [σA], fun θ h => ⟨θ, fun x => ?_⟩, fun x h1 h2 => ?_, fun x hx y hy => ?_,
    fun x => ?_⟩
  · simp only [Term.subst_app, Term.subst_var, List.map_cons, List.map_nil, Term.app.injEq,
      List.cons.injEq, true_and, and_true] at h
    obtain ⟨h1, h2⟩ := h
    unfold σA
    split
    · subst x; simp [← h1]
    · split
      · subst x; simp [h2]
      · simp
  · simp [Term.vars] at h1 h2
    unfold σA
    split
    · omega
    · split
      · omega
      · rfl
  · simp [Term.vars] at hx
    unfold σA at hy
    split at hy
    · simp [Term.vars] at hy ⊢; omega
    · split at hy
      · simp [Term.vars] at hy ⊢; omega
      · simp [Term.vars] at hy ⊢; omega
  · unfold σA
    split
    · simp [σA]
    · split
      · simp [σA]
      · simp only [Term.subst_var]; split <;> simp_all

/-- The unifier of `fst(pair(x, y))` (R1) and `fst(x₁₁)`. -/
def σF : Nat → Tm := fun x => if x = 11 then .app .pair [.var 0, .var 1] else .var x

theorem mgu_F : IsMGU σF (.app .fst [.app .pair [.var 0, .var 1]]) (.app .fst [.var 11]) := by
  refine ⟨by simp [σF], fun θ h => ⟨θ, fun x => ?_⟩, fun x h1 h2 => ?_, fun x hx y hy => ?_,
    fun x => ?_⟩
  · simp only [Term.subst_app, Term.subst_var, List.map_cons, List.map_nil, Term.app.injEq,
      List.cons.injEq, true_and, and_true] at h
    unfold σF
    split
    · subst x; simp [← h]
    · simp
  · simp [Term.vars] at h1 h2
    unfold σF
    split
    · omega
    · rfl
  · simp [Term.vars] at hx
    unfold σF at hy
    split at hy
    · simp [Term.vars] at hy ⊢; omega
    · simp [Term.vars] at hy ⊢; omega
  · unfold σF
    split
    · simp [σF]
    · simp only [Term.subst_var]; split <;> simp_all

theorem narrow_U : (⟨(symFact Hom.enc 2).rename π0 |>.R,
    ((Ctx.hole : Ctx Hom).fill (.app .pair [.app .enc [.var 0, .var 2], .app .enc [.var 1, .var 2]])).subst σA,
    ((symFact Hom.enc 2).rename π0).side.subst σA⟩ : DFact Hom) = U := by
  rw [enc_rename]
  simp [U, Ctx.fill, Side.subst, σA]

/-- Renames `U` apart from `P n`. -/
def πn (n : Nat) (z : Nat) : Nat := swap 12 (Xv (n + 1)) (swap 13 (zv (n + 1)) z)

theorem πn_bij (n : Nat) : Bijective (πn n) := (swap_bij _ _).comp (swap_bij _ _)

theorem U_rename (n : Nat) : U.rename (πn n) =
    ⟨.app .enc [.var 10, .var (Xv (n + 1))],
      .app .pair [.app .enc [.var 0, .var (zv (n + 1))], .app .enc [.var 1, .var (zv (n + 1))]],
      [(10, .app .pair [.var 0, .var 1]), (Xv (n + 1), .var (zv (n + 1)))]⟩ := by
  have h10 : πn n 10 = 10 := by unfold πn swap Xv zv; repeat (first | omega | split)
  have h0 : πn n 0 = 0 := by unfold πn swap Xv zv; repeat (first | omega | split)
  have h1 : πn n 1 = 1 := by unfold πn swap Xv zv; repeat (first | omega | split)
  have h12 : πn n 12 = Xv (n + 1) := by unfold πn swap Xv zv; repeat (first | omega | split)
  have h13 : πn n 13 = zv (n + 1) := by unfold πn swap Xv zv; repeat (first | omega | split)
  simp [U, DFact.rename, Side.rename, Term.ren, h10, h0, h1, h12, h13]

/-- The unifier of `pair(enc(…a…), enc(…b…))` and `pair(x, y)`. -/
def σB (n : Nat) : Nat → Tm := fun x => if x = 0 then ea na n else if x = 1 then ea nb n else .var x

theorem σB_zv (n i : Nat) : σB n (zv i) = .var (zv i) := by
  unfold σB zv; split
  · omega
  · split
    · omega
    · rfl

theorem ea_σB (n : Nat) {c : Tm} (hc : c.Ground) (k : Nat) : (ea c k).subst (σB n) = ea c k :=
  ea_subst hc fun i _ _ => σB_zv n i

theorem mgu_B (n : Nat) : IsMGU (σB n) (P n).t (.app .pair [.var 0, .var 1]) := by
  refine ⟨?_, fun θ h => ⟨θ, fun x => ?_⟩, fun x h1 h2 => ?_, fun x hx y hy => ?_, fun x => ?_⟩
  · simp [P, ea_σB n na_ground, ea_σB n nb_ground, σB]
  · simp only [P, Term.subst_app, Term.subst_var, List.map_cons, List.map_nil, Term.app.injEq,
      List.cons.injEq, true_and, and_true] at h
    obtain ⟨h1, h2⟩ := h
    unfold σB
    split
    · subst x; simp [h1]
    · split
      · subst x; simp [h2]
      · simp
  · simp only [Term.vars, Term.occ_app, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, Term.occ_atom, Atom.var.injEq, not_or] at h2
    unfold σB
    split
    · omega
    · split
      · omega
      · rfl
  · have hP : ∀ z, (P n).t.vars z ↔ (ea na n).vars z ∨ (ea nb n).vars z := by
      intro z; simp [P, Term.vars]
    unfold σB at hy
    split at hy
    · exact Or.inl ((hP y).2 (Or.inl hy))
    · split at hy
      · exact Or.inl ((hP y).2 (Or.inr hy))
      · simp [Term.vars] at hy; subst hy; exact hx
  · unfold σB
    split
    · exact ea_σB n na_ground n
    · split
      · exact ea_σB n nb_ground n
      · simp only [Term.subst_var]; split <;> simp_all

theorem SS_σB (n k : Nat) : Side.subst (σB n) (SS k) = SS k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [SS, Side.subst, List.map_cons] at ih ⊢
    rw [ih]; simp [σB_zv]

theorem fsolve_P (n : Nat) :
    (⟨(U.rename (πn n)).R.subst (Term.upd Term.idS 10 (P n).R), (U.rename (πn n)).t.subst (σB n),
      Side.subst (σB n) ([] ++ [(Xv (n + 1), .var (zv (n + 1)))]) ++ (P n).side.subst (σB n)⟩ :
      DFact Hom) = P (n + 1) := by
  rw [U_rename]
  have hX : Xv (n + 1) ≠ 10 := by unfold Xv; omega
  have h0 : σB n 0 = ea na n := rfl
  have h1 : σB n 1 = ea nb n := rfl
  have := SS_σB n n
  simp only [Side.subst] at this
  simp only [P, Term.subst_app, Term.subst_var, List.map_cons, List.map_nil, Term.upd_same,
    Term.upd_other _ _ hX, Term.idS, h0, h1, σB_zv, MR, ea, SS, List.nil_append,
    Side.subst, List.cons_append, List.nil_append, this]


/-! ### The infinite run -/

theorem aD_ea : ∀ k, aD (ea na k) = some k
  | 0 => rfl
  | k + 1 => by simp [ea, aD, aD_ea k]

theorem app_of_FL {j : Nat} {g : DFact Hom} (hg : g ∈ FL j) : ∃ h ts, g.t = .app h ts := by
  rcases mem_FL hg with h | rfl | ⟨m, -, rfl⟩
  · simp only [symL, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

/-- Only the fact `P m` has `a` at depth `m` in the first argument of its `pair`. -/
theorem firstA_FL {j : Nat} {g : DFact Hom} (hg : g ∈ FL j) (π : Nat → Nat) {k : Nat}
    (h : firstA ((g.rename π).t) = some k) : ∃ m, m + 1 ≤ max j 1 ∧ g = P m ∧ m = k := by
  rcases mem_FL hg with h' | rfl | ⟨m, hm, rfl⟩
  · simp only [symL, List.mem_cons, List.not_mem_nil, or_false] at h'
    rcases h' with rfl | rfl | rfl | rfl | rfl <;>
      simp [DFact.rename, firstA, aD, symFact_fst, symFact_snd, symFact_pair, symFact_enc,
        symFact_dec, Term.ren] at h
  · simp [DFact.rename, firstA, aD, U, Term.ren] at h
  · refine ⟨m, hm, rfl, ?_⟩
    simp only [DFact.rename, P, Term.subst_app, List.map_cons, List.map_nil, firstA,
      aD_ea_subst] at h
    exact Option.some.inj h

variable (ch : RecipeChoice Hom)

/-- The knowledge bases of the run. -/
def S (j : Nat) : KB Hom := ⟨FL j, []⟩

theorem step0 : SatStep Rhom ch (S 0) (S 1) := by
  refine .narrowing ((symFact Hom.enc 2).rename π0) ⟨_, by simp [S, FL, F0], π0, π0_bij, rfl⟩
    ?_ .hole _ rfl ?_ (.app .enc [.app .pair [.var 0, .var 1], .var 2])
    (.app .pair [.app .enc [.var 0, .var 2], .app .enc [.var 1, .var 2]]) (by simp [Rhom]) σA ?_ ?_ ?_
  · rw [enc_rename]; intro p hp; simp at hp; rcases hp with rfl | rfl <;> exact ⟨_, rfl⟩
  · rw [enc_rename]; intro x; simp
  · rw [enc_rename]; exact mgu_A
  · rw [enc_rename]; intro x hx
    simp [DFact.Vars, Term.vars] at hx ⊢; omega
  · rw [narrow_U]; exact .unsolved U_unsolved

theorem stepS (n : Nat) : SatStep Rhom ch (S (n + 1)) (S (n + 2)) := by
  have hX : Xv (n + 1) ≠ 10 := by unfold Xv; omega
  refine .fSolving (U.rename (πn n)) (P n) ⟨U, U_mem n, πn n, πn_bij n, rfl⟩
    ⟨P n, P_mem n, _, bijective_id, (DFact.rename_id _).symm⟩ (P_solved n) []
    [(Xv (n + 1), .var (zv (n + 1)))] 10 (.app .pair [.var 0, .var 1]) (by rw [U_rename]; rfl)
    (by simp [hX]) (by intro x; simp) (σB n) (mgu_B n) ?_ ?_
  · intro x hx hx'
    rw [U_rename] at hx
    obtain ⟨i, h1, h2, h⟩ := vars_P hx'
    simp [DFact.Vars, Term.vars] at hx
    simp only [Xv, zv] at h hx
    omega
  · rw [fsolve_P]
    refine update_self (P_solved _) ?_ (P_canon _)
    exact noPair (n := n) (fun f hf hs => (FL_ok f hf hs).imp id fun ⟨m, hm, e⟩ => ⟨m, by omega, e⟩)
      (aD_ea (n + 1)) (by omega)

theorem new0 : ¬ KB.Subsumed (S 1) (S 0) := by
  intro h
  obtain ⟨g, hg, π, -, e⟩ := h.1 U (by simp [S, FL])
  simp only [S, FL, F0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [U, DFact.rename, symFact_fst, symFact_snd, symFact_pair, symFact_enc, symFact_dec, P,
      Term.ren, ea] at e

theorem newS (n : Nat) : ¬ KB.Subsumed (S (n + 2)) (S (n + 1)) := by
  intro h
  obtain ⟨g, hg, π, -, e⟩ := h.1 (P (n + 1)) (by simp [S, FL])
  have h1 : firstA ((g.rename π).t) = some (n + 1) := by
    rw [← e]; simp only [P, firstA]; exact aD_ea (n + 1)
  obtain ⟨m, hm, -, rfl⟩ := firstA_FL hg π h1
  omega

/-- **An infinite run of the saturation for `E_hom`** (Section 5.3), from
`ϕ = ν a, b. {w ↦ pair(a, b)}`, whatever the choice of recipes for `⊕`. -/
def homRun : Run Rhom ch sigHom where
  ϕ := homFrame
  s := S
  init := init_hom ch
  step := fun i => match i with
    | 0 => step0 ch
    | n + 1 => stepS ch n
  new := fun i => match i with
    | 0 => new0
    | n + 1 => newS n

/-- Step `n + 1` adds the solved fact
`[enc(…enc(w, X₁)…, Xₙ₊₁) ▷ pair(enc(…enc(a, z₁)…, zₙ₊₁), enc(…enc(b, z₁)…, zₙ₊₁)) | …]`. -/
theorem homRun_adds (n : Nat) : (homRun ch).AddD (n + 1) (P (n + 1)) ∧ (P (n + 1)).Solved :=
  ⟨rfl, P_solved _⟩

/-- Hence the saturation does not terminate for `E_hom`, for any choice of recipes. -/
theorem hom_not_terminates : ¬ SatTerminates Rhom ch sigHom :=
  (homRun ch).not_terminates

/-- The run is not fair: Narrowing `[fst(X) ▷ fst(x) | X ▷ x]` with R1, which gives
`[fst(X) ▷ x | X ▷ pair(x, y)]`, is enabled from the start but never taken. -/
theorem homRun_unfair : ¬ (homRun ch).Fair := by
  intro hfair
  have hinst : NarrowingInstance Rhom ((homRun ch).s 0)
      ⟨.app .fst [.var 10], .var 0, [(10, .app .pair [.var 0, .var 1])]⟩ := by
    refine ⟨(symFact Hom.fst 1).rename π0, .hole, _, .app .fst [.app .pair [.var 0, .var 1]],
      .var 0, σF,
      ⟨_, by simp [homRun, S, FL, F0], π0, π0_bij, rfl⟩, ?_, rfl, ?_, (by simp [Rhom]), ?_, ?_, ?_⟩
    · rw [fst_rename]; intro p hp; simp at hp; subst hp; exact ⟨_, rfl⟩
    · rw [fst_rename]; intro x; simp
    · rw [fst_rename]; exact mgu_F
    · rw [fst_rename]; intro x hx
      simp [DFact.Vars, Term.vars] at hx ⊢; omega
    · rw [fst_rename]; simp [Ctx.fill, Side.subst, σF]
  obtain ⟨j, -, hj⟩ := hfair.narrowing 0 _ hinst
  rcases hj with ⟨hs, -⟩ | ⟨-, g, hg, π, -, e⟩
  · obtain ⟨x, hx⟩ := hs _ (List.mem_singleton_self _)
    cases hx
  · obtain ⟨h, ts, ht⟩ := app_of_FL hg
    have := congrArg DFact.t e
    simp [DFact.rename, ht] at this

end CK.HomT
