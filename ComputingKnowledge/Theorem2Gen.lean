import ComputingKnowledge.Theorem2Runs

/-!
# Theorem 2 (Section 6.2), generic version

The counting argument of `Theorem2.lean` only uses a few properties of the invariant of the
theory. We isolate them in `T2Spec`:

* solved facts are ground (`[t | ∅]`), symbol facts (`[g(y₁, …, yₖ) | y₁, …, yₖ]`), or have
  the shape `[g(a₁, …, x, …, aₖ) | x]` with ground `aᵢ` (as `[enc(x, u) | x]` for `E_mal`,
  `[sign(t, x) | x]` for `E_blind`, `[f(t₁, t₂, t₃, x) | x]` for `E_td`);
* Narrowing only applies at the root of symbol facts (the frame is in normal form);
* the solved facts are labelled by a list `Q` of projections.

From these, the number of steps of a run is bounded by a polynomial in `|Q|`. The instances
for `E_mal`, `E_blind` and `E_td` are in `Theorem2Mal.lean`, `Theorem2Blind.lean` and
`Theorem2TD.lean`.
-/

namespace CK

variable {F : Type}

open Classical

/-! ### Shapes of solved facts -/

/-- The shapes of (renamings of) solved facts. -/
inductive SShape (sig : Signature F) (f : DFact F) : Prop
  | ground : f.side = [] → f.t.Ground → SShape sig f
  | sym (g : F) (ys : List Nat) : g ∈ sig.syms → ys.Nodup → ys.length = sig.ar g →
      f.t = .app g (ys.map Term.var) → f.side.map Prod.snd = ys.map Term.var → SShape sig f
  | one (g : F) (A B : List (Term F)) (x : Nat) : (∀ a ∈ A ++ B, a.Ground) →
      f.t = .app g (A ++ .var x :: B) → f.side.map Prod.snd = [.var x] → SShape sig f

theorem split_at_len {α : Type} {A B us : List α} {x : α}
    (h : us.length = (A ++ x :: B).length) :
    ∃ A' w B', us = A' ++ w :: B' ∧ A'.length = A.length := by
  have hl : A.length < us.length := by simp at h; omega
  cases hd : us.drop A.length with
  | nil => have := congrArg List.length hd; simp at this; omega
  | cons w B' =>
    refine ⟨us.take A.length, w, B', ?_, ?_⟩
    · rw [← hd, List.take_append_drop]
    · simp; omega

theorem map_subst_ground {L : List (Term F)} (h : ∀ a ∈ L, a.Ground) (σ : Nat → Term F) :
    L.map (Term.subst σ) = L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨Term.subst_ground (h a (by simp)) σ,
      ih fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

/-- `σ` maps `v` to a variable or to a ground term. -/
def VGv (σ : Nat → Term F) (v : Nat) : Prop := (∃ z, σ v = .var z) ∨ (σ v).Ground

/-- Unifying `g(A, x, B)` (with `A`, `B` ground) with `g(us)`, where `x` does not occur in `us`,
maps every variable other than `x` to a variable or to a ground term. -/
theorem mgu_one_vg {σ : Nat → Term F} {g : F} {A B us : List (Term F)} {x : Nat}
    (hAB : ∀ a ∈ A ++ B, a.Ground) (hx : ∀ s ∈ us, ¬ s.vars x)
    (hσ : IsMGU σ (.app g (A ++ .var x :: B)) (.app g us)) (v : Nat) (hv : v ≠ x) :
    VGv σ v := by
  have heq := hσ.1
  simp only [Term.subst_app, Term.app.injEq, true_and] at heq
  have hlen : us.length = (A ++ .var x :: B).length := by
    have := congrArg List.length heq; simp at this ⊢; omega
  obtain ⟨A', w, B', rfl, hA'⟩ := split_at_len hlen
  rw [List.map_append, List.map_append, List.map_cons, List.map_cons] at heq
  obtain ⟨e1, e2⟩ := List.append_inj heq (by simp [hA'])
  simp only [List.cons.injEq] at e2
  obtain ⟨_, e4⟩ := e2
  have hA : ∀ a ∈ A, a.Ground := fun a ha => hAB a (List.mem_append_left _ ha)
  have hB : ∀ a ∈ B, a.Ground := fun a ha => hAB a (List.mem_append_right _ ha)
  rw [map_subst_ground hA] at e1
  rw [map_subst_ground hB] at e4
  have hgr : ∀ s ∈ A' ++ B', (s.subst σ).Ground := by
    intro s hs
    rcases List.mem_append.1 hs with hs | hs
    · have : s.subst σ ∈ A := by rw [e1]; exact List.mem_map_of_mem hs
      exact hA _ this
    · have : s.subst σ ∈ B := by rw [e4]; exact List.mem_map_of_mem hs
      exact hB _ this
  by_cases hG : ∃ s ∈ A' ++ B', s.vars v
  · obtain ⟨s, hs, hvs⟩ := hG
    exact Or.inr (ground_of_subst (hgr s hs) hvs)
  · left
    let γ : Nat → Term F := fun z => if ∃ s ∈ A' ++ B', s.vars z then σ z else .var z
    let θ : Nat → Term F := fun z => if z = x then w.subst γ else γ z
    have hγ : ∀ s ∈ A' ++ B', s.subst γ = s.subst σ := fun s hs =>
      Term.subst_congr fun z hz => by simp only [γ]; rw [if_pos ⟨s, hs, hz⟩]
    have hθγ : ∀ s ∈ A' ++ w :: B', s.subst θ = s.subst γ := fun s hs =>
      Term.subst_congr fun z hz => by
        simp only [θ]; rw [if_neg]; rintro rfl; exact hx s hs hz
    have hθ : (Term.app g (A ++ .var x :: B)).subst θ =
        (Term.app g (A' ++ w :: B')).subst θ := by
      simp only [Term.subst_app, Term.app.injEq, true_and, List.map_append, List.map_cons]
      rw [map_subst_ground hA, map_subst_ground hB]
      have m1 : A'.map (Term.subst θ) = A := by
        rw [e1]; exact List.map_congr_left fun s hs =>
          (hθγ s (by simp [hs])).trans (hγ s (by simp [hs]))
      have m2 : B'.map (Term.subst θ) = B := by
        rw [e4]; exact List.map_congr_left fun s hs =>
          (hθγ s (by simp [hs])).trans (hγ s (by simp [hs]))
      rw [m1, m2, hθγ w (by simp)]
      simp [θ]
    obtain ⟨θ', h⟩ := hσ.2.1 θ hθ
    have hv' : θ v = .var v := by simp only [θ, γ]; rw [if_neg hv, if_neg hG]
    exact var_of_subst_var' ((h v).symm.trans hv')

section Shapes

variable {sig : Signature F}

theorem SShape.length_le {f : DFact F} (h : SShape sig f) : f.side.length ≤ arSum sig + 1 := by
  cases h with
  | ground e _ => simp [e]
  | sym g ys hg _ hl _ hs => rw [length_of_vars hs, hl]; have := ar_le_arSum hg; omega
  | one _ _ _ _ _ _ hs => have := congrArg List.length hs; simp at this; omega

theorem tvar_of_side {f : DFact F} {y : Nat} {ys : List Nat} {g : F}
    (ht : f.t = .app g (ys.map Term.var)) (hy : y ∈ ys) : f.Vars y :=
  Or.inr (Or.inl (by rw [ht]; exact Term.occ_app.2 ⟨_, List.mem_map_of_mem hy, .here⟩))

theorem tvar_of_one {f : DFact F} {g : F} {A B : List (Term F)} {x : Nat}
    (ht : f.t = .app g (A ++ .var x :: B)) : f.Vars x :=
  Or.inr (Or.inl (by rw [ht]; exact Term.occ_app.2 ⟨_, by simp, .here⟩))

/-- Unifying two solved facts maps the side variables to variables or ground terms. -/
theorem SShape.side_vg {f f' : DFact F} (h : SShape sig f) (h' : SShape sig f')
    {σ : Nat → Term F} (hσ : IsMGU σ f'.t f.t) (hd : ∀ x, f.Vars x → ¬ f'.Vars x) :
    ∀ p ∈ f.side, ∃ y, p.2 = .var y ∧ VGv σ y := by
  intro p hp
  have hpv : p.2 ∈ f.side.map Prod.snd := List.mem_map_of_mem hp
  have hgr : ∀ y, f.t.vars y → f'.t.Ground → VGv σ y := fun y hy hg' =>
    Or.inr (ground_of_subst (by rw [← hσ.1, Term.subst_ground hg']; exact hg') hy)
  cases h with
  | ground e _ => rw [e] at hp; cases hp
  | sym g ys hg hnd hl ht hs =>
    rw [hs] at hpv
    obtain ⟨y, hy, hpy⟩ := List.mem_map.1 hpv
    refine ⟨y, hpy.symm, ?_⟩
    have hyt : f.t.vars y := by rw [ht]; exact Term.occ_app.2 ⟨_, List.mem_map_of_mem hy, .here⟩
    cases h' with
    | ground _ hg' => exact hgr y hyt hg'
    | sym g' ys' _ hnd' _ ht' _ =>
      have hσ' := hσ
      rw [ht', ht] at hσ'
      have e := hσ'.1
      simp only [Term.subst_app, Term.app.injEq] at e
      obtain ⟨hgg, e⟩ := e
      subst hgg
      left
      refine mgu_zip_var' hnd' (by have := congrArg List.length e; simpa using this) ?_ hσ' ?_
      · intro z hz s hs hv
        obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hs
        have : z = z' := by simpa [Term.vars] using hv
        subst this
        exact hd z (tvar_of_side ht hz') (tvar_of_side ht' hz)
      · intro hy'; exact hd y (tvar_of_side ht hy) (tvar_of_side ht' hy')
    | one g' A B x hAB ht' _ =>
      have hσ' := hσ
      rw [ht', ht] at hσ'
      have e := hσ'.1
      simp only [Term.subst_app, Term.app.injEq] at e
      obtain ⟨hgg, _⟩ := e
      subst hgg
      refine mgu_one_vg hAB (fun s hs hv => ?_) hσ' y (fun hyx => ?_)
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hs
        have : x = z := by simpa [Term.vars] using hv
        subst this
        exact hd x (tvar_of_side ht hz) (tvar_of_one ht')
      · subst hyx; exact hd y (tvar_of_side ht hy) (tvar_of_one ht')
  | one g A B x hAB ht hs =>
    rw [hs] at hpv
    simp only [List.mem_singleton] at hpv
    refine ⟨x, hpv, ?_⟩
    have hxt : f.t.vars x := by rw [ht]; exact Term.occ_app.2 ⟨_, by simp, .here⟩
    cases h' with
    | ground _ hg' => exact hgr x hxt hg'
    | sym g' ys' _ hnd' _ ht' _ =>
      have hσ' := hσ
      rw [ht', ht] at hσ'
      have e := hσ'.1
      simp only [Term.subst_app, Term.app.injEq] at e
      obtain ⟨hgg, e⟩ := e
      subst hgg
      left
      refine mgu_zip_var' hnd' (by have := congrArg List.length e; simpa using this) ?_ hσ' ?_
      · intro z hz s hs hv
        rcases List.mem_append.1 hs with hs | hs
        · exact Term.ground_noVars (hAB s (List.mem_append_left _ hs)) z hv
        · rcases List.mem_cons.1 hs with rfl | hs
          · have : z = x := by simpa [Term.vars] using hv
            subst this
            exact hd z (tvar_of_one ht) (tvar_of_side ht' hz)
          · exact Term.ground_noVars (hAB s (List.mem_append_right _ hs)) z hv
      · intro hx'; exact hd x (tvar_of_one ht) (tvar_of_side ht' hx')
    | one g' A' B' x' hAB' ht' _ =>
      have hσ' := hσ
      rw [ht', ht] at hσ'
      have e := hσ'.1
      simp only [Term.subst_app, Term.app.injEq] at e
      obtain ⟨hgg, _⟩ := e
      subst hgg
      refine mgu_one_vg hAB' (fun s hs hv => ?_) hσ' x (fun hxx => ?_)
      · rcases List.mem_append.1 hs with hs | hs
        · exact Term.ground_noVars (hAB s (List.mem_append_left _ hs)) x' hv
        · rcases List.mem_cons.1 hs with rfl | hs
          · have : x' = x := by simpa [Term.vars] using hv
            subst this
            exact hd x' (tvar_of_one ht) (tvar_of_one ht')
          · exact Term.ground_noVars (hAB s (List.mem_append_right _ hs)) x' hv
      · subst hxx; exact hd x (tvar_of_one ht) (tvar_of_one ht')

theorem sideVG_subst_of {Δ : Side F} {σ : Nat → Term F}
    (h : ∀ p ∈ Δ, ∃ y, p.2 = .var y ∧ VGv σ y) : SideVG (Δ.subst σ) := by
  intro p hp
  simp only [Side.subst, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨y, hy, hv⟩ := h q hq
  show (∃ x, q.2.subst σ = .var x) ∨ (q.2.subst σ).Ground
  rw [hy, Term.subst_var]; exact hv

/-- The invariant of the equational facts (generic Theorem 2). -/
def EqOKG (sig : Signature F) (Es : List (EFact F)) : Prop :=
  ∀ e ∈ Es, SideVG e.side ∧ e.side.length ≤ 2 * (arSum sig + 1)

/-- The shape of the side conditions of Unifying. -/
theorem eqOK_unifyingG {f₁ f₂ : DFact F} (h₁ : SShape sig f₁) (h₂ : SShape sig f₂)
    {σ : Nat → Term F} (hσ : IsMGU σ f₂.t f₁.t) (hdisj : ∀ x, f₁.Vars x → ¬ f₂.Vars x) :
    SideVG (f₁.side.subst σ ++ f₂.side.subst σ) ∧
      (f₁.side.subst σ ++ f₂.side.subst σ).length ≤ 2 * (arSum sig + 1) := by
  refine ⟨fun p hp => ?_, ?_⟩
  · rcases List.mem_append.1 hp with hp | hp
    · exact sideVG_subst_of (h₁.side_vg h₂ hσ hdisj) p hp
    · exact sideVG_subst_of (h₂.side_vg h₁ hσ.symm fun x h h' => hdisj x h' h) p hp
  · have l1 := h₁.length_le
    have l2 := h₂.length_le
    simp only [List.length_append, Side.subst, List.length_map]; omega

theorem tm_arg_lt {c : Nat} (hc : 1 ≤ c) {g : F} {us : List (Term F)} {w : Term F} (hw : w ∈ us)
    (hng : ¬ (Term.app g us).Ground) : tm c w < tm c (.app g us) := by
  have hs : (us.map ng).sum ≠ 0 := fun h0 => hng (ng_eq_zero.1 (by rw [ng_app, if_pos h0]))
  have hngu : ng (Term.app g us) = 1 + (us.map ng).sum := by rw [ng_app, if_neg hs]
  have hw' : ng w ≤ (us.map ng).sum := nat_le_sum_of_mem (List.mem_map_of_mem hw)
  have e1 : tm c (Term.app g us) = c * (1 + (us.map ng).sum) := by
    unfold tm; rw [hngu, if_neg (show ¬ (1 + (us.map ng).sum = 0) by omega), Nat.add_zero]
  rw [e1, Nat.mul_add, Nat.mul_one]
  have h2 := Nat.mul_le_mul_left c hw'
  unfold tm
  by_cases h0 : ng w = 0
  · rw [if_pos h0, h0]
    have h3 := Nat.mul_le_mul_left c (show 1 ≤ (us.map ng).sum by omega)
    rw [Nat.mul_one] at h3
    omega
  · rw [if_neg h0]; omega

/-- F-Solving (on a non-ground side condition) decreases the measure. -/
theorem measure_fSolvingG {f₁ f₂ : DFact F} (h₂ : SShape sig f₂) {pre post : Side F} {X : Nat}
    {u : Term F} (hside : f₁.side = pre ++ (X, u) :: post) (huv : ∀ x, u ≠ .var x)
    (hng : ¬ u.Ground) {σ : Nat → Term F} (hσ : IsMGU σ f₂.t u)
    (hdisj : ∀ x, f₁.Vars x → ¬ f₂.Vars x) :
    sm (arSum sig + 1) ((Side.subst σ (pre ++ post) ++ f₂.side.subst σ).map Prod.snd) <
      sm (arSum sig + 1) (f₁.side.map Prod.snd) := by
  have hc1 : 1 ≤ arSum sig + 1 := by omega
  have hP : ∀ p ∈ (pre ++ post).map Prod.snd, ∀ x, p.vars x → f₁.Vars x := by
    intro p hp x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    refine Or.inr (Or.inr ⟨q, ?_, Or.inr hx⟩)
    rw [hside]; simp only [List.mem_append, List.mem_cons] at hq ⊢
    rcases hq with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have hu : ∀ x, u.vars x → f₁.Vars x := fun x hx =>
    Or.inr (Or.inr ⟨(X, u), by rw [hside]; simp, Or.inr hx⟩)
  rw [hside, sm_side_split, List.map_append, sm_append, side_subst_snd, side_subst_snd]
  have htu := tm_pos hc1 u
  cases h₂ with
  | ground h1 hgr =>
    have hvg : ∀ t, VG σ t := by
      intro t x _
      by_cases hx : u.vars x
      · right; exact ground_of_subst (by rw [← hσ.1, Term.subst_ground hgr]; exact hgr) hx
      · left; exact ⟨x, hσ.2.2.1 x (Term.ground_noVars hgr x) hx⟩
    have := sm_subst_le hc1 (L := (pre ++ post).map Prod.snd) (fun t _ => hvg t)
    have e : sm (arSum sig + 1) (List.map (Term.subst σ) (List.map Prod.snd ([] : Side F))) =
      0 := rfl
    rw [h1, e]; omega
  | sym g ys hg hnd hl ht hsd =>
    cases u with
    | atom a =>
      cases a with
      | var x => exact absurd rfl (huv x)
      | name n => exact absurd (fun b hb => ⟨n, Term.occ_atom.1 hb⟩) hng
      | param w => have := hσ.1; rw [ht] at this; simp at this
    | app g' us =>
      have heq := hσ.1
      rw [ht] at heq
      simp only [Term.subst_app, Term.app.injEq] at heq
      obtain ⟨rfl, heq⟩ := heq
      have hl' : ys.length = us.length := by have := congrArg List.length heq; simpa using this
      have hf2 : ∀ y ∈ ys, f₂.Vars y := fun y hy => tvar_of_side ht hy
      have hd : ∀ y ∈ ys, ∀ s ∈ us, ¬ s.vars y := fun y hy s hs hv =>
        hdisj y (hu y (Term.occ_app.2 ⟨s, hs, hv⟩)) (hf2 y hy)
      have hσ' : IsMGU σ (.app g (ys.map Term.var)) (.app g us) := by rw [← ht]; exact hσ
      have hvar : ∀ v, v ∉ ys → ∃ z, σ v = .var z := fun v hv => mgu_zip_var' hnd hl' hd hσ' hv
      have h1 := sm_subst_le hc1 (L := (pre ++ post).map Prod.snd) fun t ht' x hx =>
        Or.inl (hvar x fun hxy => hdisj x (hP t ht' x hx) (hf2 x hxy))
      have e2 : (f₂.side.map Prod.snd).map (Term.subst σ) = us.map (Term.subst σ) := by
        rw [hsd]; exact heq
      rw [e2]
      have h2 := sm_subst_le hc1 (L := us) fun t ht' x hx =>
        Or.inl (hvar x fun hxy => hd x hxy t ht' hx)
      have h3 := sm_le_ng (arSum sig + 1) us
      have hlen : us.length ≤ arSum sig := by rw [← hl', hl]; exact ar_le_arSum hg
      have hngu : ng (Term.app g us) = 1 + (us.map ng).sum := by
        rw [ng_app]; split
        · rename_i h0; exact absurd (ng_eq_zero.1 (by rw [ng_app, if_pos h0])) hng
        · rfl
      have htu' : tm (arSum sig + 1) (Term.app g us) =
          (arSum sig + 1) * (1 + (us.map ng).sum) := by
        unfold tm; rw [hngu, if_neg (by omega), Nat.add_zero]
      rw [htu', Nat.mul_add, Nat.mul_one]
      omega
  | one g A B x hAB ht hsd =>
    cases u with
    | atom a =>
      cases a with
      | var x => exact absurd rfl (huv x)
      | name n => exact absurd (fun b hb => ⟨n, Term.occ_atom.1 hb⟩) hng
      | param w => have := hσ.1; rw [ht] at this; simp at this
    | app g' us =>
      have hσ' : IsMGU σ (.app g (A ++ .var x :: B)) (.app g' us) := by rw [← ht]; exact hσ
      have e := hσ'.1
      simp only [Term.subst_app, Term.app.injEq] at e
      obtain ⟨hgg, e⟩ := e
      subst hgg
      have hxf2 : f₂.Vars x := tvar_of_one ht
      have hxus : ∀ s ∈ us, ¬ s.vars x := fun s hs hv =>
        hdisj x (hu x (Term.occ_app.2 ⟨s, hs, hv⟩)) hxf2
      have hvg := mgu_one_vg hAB hxus hσ'
      have h1 := sm_subst_le hc1 (L := (pre ++ post).map Prod.snd) fun t ht' z hz =>
        hvg z fun hzx => hdisj z (hP t ht' z hz) (hzx ▸ hxf2)
      have hlen : us.length = (A ++ .var x :: B).length := by
        have := congrArg List.length e; simp at this ⊢; omega
      obtain ⟨A', w, B', rfl, hA'⟩ := split_at_len hlen
      rw [List.map_append, List.map_append, List.map_cons, List.map_cons] at e
      obtain ⟨_, e2⟩ := List.append_inj e (by simp [hA'])
      simp only [List.cons.injEq, Term.subst_var] at e2
      rw [hsd]
      simp only [List.map_cons, List.map_nil, Term.subst_var, e2.1]
      have hw : w ∈ A' ++ w :: B' := by simp
      have h2 := tm_subst_le hc1 (σ := σ) (t := w) fun z hz =>
        hvg z fun hzx => hxus w hw (hzx ▸ hz)
      have h3 := tm_arg_lt hc1 (g := g) hw hng
      have e3 : sm (arSum sig + 1) [w.subst σ] = tm (arSum sig + 1) (w.subst σ) := by
        simp [sm]
      rw [e3]; omega

/-- The facts produced by Narrowing (at the root of a symbol fact) have a bounded measure. -/
theorem measure_rootG (hterm : Terminating R) {f : DFact F} {g : F} {ys : List Nat}
    (hg : g ∈ sig.syms) (hnd : ys.Nodup) (hl : ys.length = sig.ar g)
    (ht : f.t = .app g (ys.map Term.var)) (hsd : f.side.map Prod.snd = ys.map Term.var)
    {l r : Term F} {σ : Nat → Term F} (hlr : (l, r) ∈ R.rules)
    (hσ : IsMGU σ l f.t) (hdisj : ∀ x, f.Vars x → ¬ l.vars x) :
    sm (arSum sig + 1) ((f.side.subst σ).map Prod.snd) ≤ (arSum sig + 1) * ng l + arSum sig := by
  have hc1 : 1 ≤ arSum sig + 1 := by omega
  rw [side_subst_snd]
  rw [ht] at hσ
  cases l with
  | atom a =>
    cases a with
    | var x => exact absurd rfl (lhs_not_var hterm hlr x)
    | name n => have := hσ.1; simp at this
    | param w => have := hσ.1; simp at this
  | app g' ls =>
    have heq := hσ.1
    simp only [Term.subst_app, Term.app.injEq] at heq
    obtain ⟨rfl, heq⟩ := heq
    have hl' : ys.length = ls.length := by
      have := congrArg List.length heq; simp at this; omega
    have hf2 : ∀ y ∈ ys, f.Vars y := fun y hy => tvar_of_side ht hy
    have hd : ∀ y ∈ ys, ∀ s ∈ ls, ¬ s.vars y := fun y hy s hs hv =>
      hdisj y (hf2 y hy) (Term.occ_app.2 ⟨s, hs, hv⟩)
    have hvar : ∀ v, v ∉ ys → ∃ z, σ v = .var z := fun v hv => mgu_zip_var' hnd hl' hd hσ.symm hv
    rw [hsd, ← heq]
    have h2 := sm_subst_le hc1 (L := ls) fun t ht' x hx =>
      Or.inl (hvar x fun hxy => hd x hxy t ht' hx)
    have h3 := sm_le_ng (arSum sig + 1) ls
    have h4 := Nat.mul_le_mul_left (arSum sig + 1) (ng_app_ge g' ls)
    have hlen : ls.length ≤ arSum sig := by rw [← hl', hl]; exact ar_le_arSum hg
    omega

end Shapes

/-! ### The specification of a theory -/

/-- What the generic Theorem 2 needs of a theory, for a given frame. -/
structure T2Spec (R : RewriteSystem F) (sig : Signature F) (ϕ : Frame F) where
  /-- An invariant of the deduction facts. -/
  Inv : List (DFact F) → Prop
  /-- It holds along the optimized saturation. -/
  reach : ∀ {ch : RecipeChoice F} {gch : GroundChoice F} {kb₀ kb : KB F}, Init ch sig ϕ kb₀ →
    OptStar R ch (some gch) kb₀ kb → Inv kb.facts
  /-- The shapes of the solved facts. -/
  shape : ∀ {Fs : List (DFact F)} {f : DFact F}, Inv Fs → MemRen f Fs → f.Solved → SShape sig f
  /-- Narrowing only applies to symbol facts. -/
  narrow : ∀ {Fs : List (DFact F)} {f : DFact F} {C : Ctx F} {t l r : Term F}
    {σ : Nat → Term F}, Inv Fs → MemRen f Fs → f.Solved → f.t = C.fill t → (∀ x, t ≠ .var x) →
    (l, r) ∈ R.rules → IsMGU σ l t → ∃ g ∈ sig.syms, ∃ ys : List Nat, ys.Nodup ∧
      ys.length = sig.ar g ∧ f.t = .app g (ys.map Term.var) ∧ f.side.map Prod.snd = ys.map Term.var
  /-- The labels of the solved facts. -/
  Q : List (Proj F)
  label : ∀ {Fs : List (DFact F)} {f : DFact F}, Inv Fs → f ∈ Fs → f.Solved →
    ∃ q ∈ Q, Proj.Equiv q f.proj

section Spec

variable {R : RewriteSystem F} {ch : RecipeChoice F} {gch : GroundChoice F} {sig : Signature F}
  {ϕ : Frame F}

theorem Update.eqOKG {kb kb' : KB F} {f : DFact F} (hu : Update ch kb f kb')
    (h : EqOKG sig kb.eqs) : EqOKG sig kb'.eqs := by
  cases hu with
  | useful => exact h
  | unsolved => exact h
  | redundant =>
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨fun p hp => by simp at hp, by simp⟩
    · exact h e he

theorem EMemRen.eqOKG {Es : List (EFact F)} (h : EqOKG sig Es) {e : EFact F}
    (he : EMemRen e Es) : SideVG e.side ∧ e.side.length ≤ 2 * (arSum sig + 1) := by
  obtain ⟨g, hg, π, _, rfl⟩ := he
  exact ⟨(h g hg).1.rename π, by simpa [EFact.rename, Side.rename] using (h g hg).2⟩

theorem T2Spec.eqOK (S : T2Spec R sig ϕ) {kb₀ kb : KB F} (hinit : Init ch sig ϕ kb₀)
    (hsat : OptStar R ch (some gch) kb₀ kb) : EqOKG sig kb.eqs := by
  induction hsat with
  | refl => intro e he; rw [init_eqs hinit e he]; exact ⟨fun p hp => by simp at hp, by simp⟩
  | tail a hs ih =>
    have hs' : OStep R ch gch _ _ := hs
    cases hs' with
    | narrowing _ _ _ _ _ _ _ _ _ _ _ _ _ hu => exact hu.eqOKG ih
    | fSolving _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu => exact hu.eqOKG ih
    | unifying f₁ f₂ h₁ h₂ hs₁ hs₂ σ hσ hdisj =>
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · have hinv := S.reach hinit a
        exact eqOK_unifyingG (S.shape hinv h₁ hs₁) (S.shape hinv h₂ hs₂) hσ hdisj
      · exact ih e he
    | eSolving e f he _ _ pre post Y s hside _ hsv hng =>
      exfalso
      rcases (he.eqOKG ih).1 (Y, s) (by rw [hside]; simp) with ⟨x, hx⟩ | hg
      · exact hsv x hx
      · exact hng hg
    | ground h =>
      cases h with
      | fSolving' _ _ _ _ _ _ _ _ _ _ _ _ _ hu => exact hu.eqOKG ih
      | eSolving' e he pre post Y s hside =>
        intro e' he'
        rcases List.mem_cons.1 he' with rfl | he'
        · obtain ⟨h1, h2⟩ := he.eqOKG ih
          rw [hside] at h1 h2
          refine ⟨fun p hp => h1 p ?_, ?_⟩
          · simp only [List.mem_append, List.mem_cons] at hp ⊢
            rcases hp with hp | hp
            · exact Or.inl hp
            · exact Or.inr (Or.inr hp)
          · simp only [List.length_append, List.length_cons] at h2 ⊢; omega
        · exact ih e' he'

/-- **Solved facts**: at most `|Q|` of them. -/
theorem T2Spec.solved_len (S : T2Spec R sig ϕ) {Fs : List (DFact F)} (hinv : S.Inv Fs)
    (hsd : SolvedDistinct Fs) : (Fs.filter fun f => f.Solved).length ≤ S.Q.length := by
  refine pigeon (fun (q : Proj F) (f : DFact F) => Proj.Equiv q f.proj) S.Q _ ?_ ?_
  · refine List.Pairwise.imp_of_mem ?_ (hsd.filter _)
    intro a b ha hb hab q hqa hqb
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    exact hab ha.2 hb.2 (hqb.symm.trans hqa)
  · intro a ha
    simp only [List.mem_filter, decide_eq_true_eq] at ha
    exact S.label hinv ha.1 ha.2

end Spec


namespace ORun

variable {R : RewriteSystem F} {ch : RecipeChoice F} {gch : GroundChoice F}
  {sig : Signature F} {ϕ : Frame F} {n : Nat} {ρ : ORun R ch gch sig ϕ n}

variable (ρ)

/-- Every step is Narrowing (at the root of a symbol fact), F-Solving, F-Solving′, Unifying or
E-Solving′: E-Solving never applies, nor does Narrowing on a fact `[t | ∅]`. -/
theorem step_srcG (S : T2Spec R sig ϕ) {j : Nat} (hj : j < n) :
    (∃ a f₀, ρ.NOut j a f₀) ∨ (∃ x a f₀, ρ.FOut x j a f₀) ∨ (∃ x k f₀, ρ.GOut x j k f₀) ∨
      (∃ a e, ρ.UOut j a e) ∨ (∃ y k e, ρ.GEOut y j k e) := by
  have hwf := ρ.wf j (by omega)
  have hinv := S.reach ρ.init (ρ.reach j (by omega))
  have heq := S.eqOK ρ.init (ρ.reach j (by omega))
  have h := ρ.step j hj
  generalize hk : ρ.s j = kb at h hwf hinv heq
  generalize hk' : ρ.s (j + 1) = kb' at h
  cases h with
  | narrowing f hf hs C t hft htv l r hlr σ hσ hdisj hu =>
    subst hk hk'
    obtain ⟨g', _, ys, _, _, h3, _⟩ := S.narrow hinv hf hs hft htv hlr hσ
    have hC : C = .hole := fill_flat (by rw [← h3]; exact hft) htv
    subst hC
    obtain ⟨g, hg, π, hπ, rfl⟩ := hf
    have ht : t = g.t.subst (Term.ren π) := hft.symm
    subst ht
    exact Or.inl ⟨(g, (l, r)), _, hg, hwf.sepD g hg, Side.solved_rename hs, hlr, π, σ, hπ, hσ,
      hdisj, rfl, hu⟩
  | fSolving f₁ f₂ h₁ h₂ hs₂ pre post X u hside hX huv hng σ hσ hdisj hu =>
    subst hk hk'
    obtain ⟨x, hx, α, hα, rfl⟩ := h₁
    obtain ⟨g, hg, β, hβ, rfl⟩ := h₂
    exact Or.inr (Or.inl ⟨x, (g, pre.length), _, hx, hwf.sepD x hx, hg, hwf.sepD g hg,
      Side.solved_rename hs₂, α, β, pre, post, X, u, σ, hα, hβ, hside, rfl, huv, hng, hσ, hdisj,
      rfl, hu⟩)
  | unifying f₁ f₂ h₁ h₂ hs₁ hs₂ σ hσ hdisj =>
    subst hk
    obtain ⟨x, hx, α, hα, rfl⟩ := h₁
    obtain ⟨g, hg, β, hβ, rfl⟩ := h₂
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(x, g), _, hx, hwf.sepD x hx, hg, hwf.sepD g hg,
      Side.solved_rename hs₁, Side.solved_rename hs₂, α, β, σ, hα, hβ, hσ, hdisj, rfl, hk'⟩)))
  | eSolving e f he _ _ pre post Y s hside _ hsv hng =>
    exfalso
    rcases (he.eqOKG heq).1 (Y, s) (by rw [hside]; simp) with ⟨x, hx⟩ | hg
    · exact hsv x hx
    · exact hng hg
  | ground h =>
    cases h with
    | fSolving' f₁ h₁ pre post X u hside hX hug hgen π hπ hdisj hu =>
      subst hk hk'
      obtain ⟨x, hx, α, hα, rfl⟩ := h₁
      exact Or.inr (Or.inr (Or.inl ⟨x, pre.length, _, hx, α, π, pre, post, X, u, hα, hπ, hside,
        rfl, hug, ⟨_, hgen⟩, hdisj, rfl, hu⟩))
    | eSolving' e he pre post Y s hside hY hsg hgen π hπ hdisj =>
      subst hk
      obtain ⟨y, hy, α, hα, rfl⟩ := he
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨y, pre.length, _, hy, α, π, pre, post, Y, s, hα, hπ,
        hside, rfl, hsg, ⟨_, hgen⟩, hdisj, rfl, hk'⟩)))

variable {ρ}

theorem FOut.measureG (S : T2Spec R sig ϕ) {x : DFact F} {j : Nat} {a : DFact F × Nat} {f₀ : DFact F}
    (hinv : S.Inv (ρ.s j).facts) (h : ρ.FOut x j a f₀) :
    dm (arSum sig + 1) f₀ < dm (arSum sig + 1) x := by
  obtain ⟨g, k⟩ := a
  obtain ⟨_, _, hg, _, hgs, α, β, pre, post, X, u, σ, hα, hβ, hside, _, huv, hng, hσ, hd, rfl, _⟩ := h
  rw [← dm_rename (c := arSum sig + 1) hα x]
  exact measure_fSolvingG (S.shape hinv ⟨g, hg, β, hβ, rfl⟩ (Side.solved_rename' hgs β)) hside huv
    hng hσ hd

/-- The facts produced by Narrowing have a bounded measure. -/
theorem NOut.measureG (S : T2Spec R sig ϕ) (hterm : Terminating R) {j : Nat} {a : DFact F × Rule F} {f₀ : DFact F}
    (hwf : (ρ.s j).WF) (hinv : S.Inv (ρ.s j).facts) (h : ρ.NOut j a f₀) :
    dm (arSum sig + 1) f₀ ≤ rootBound R sig := by
  obtain ⟨g, l, r⟩ := a
  obtain ⟨hg, _, hgs, hlr, π, σ, hπ, hσ, hd, rfl, _⟩ := h
  have htv : ∀ x, (g.rename π).t ≠ .var x := fun x hx => by
    obtain ⟨z, hz⟩ := var_of_subst_var' hx
    exact (hwf.canon g hg hgs).1 z hz
  obtain ⟨g', hg', ys, hnd, hl, ht, hsd⟩ := S.narrow hinv ⟨g, hg, π, hπ, rfl⟩
    (Side.solved_rename' hgs π) (C := Ctx.hole) rfl htv hlr hσ
  have h1 := measure_rootG (sig := sig) hterm hg' hnd hl ht hsd hlr hσ hd
  have h2 : ng l ≤ (R.rules.map fun lr => ng lr.1).sum :=
    nat_le_sum_of_mem (List.mem_map_of_mem (f := fun lr => ng lr.1) hlr)
  have h3 := Nat.mul_le_mul_left (arSum sig + 1) h2
  unfold rootBound; unfold dm; simp only [nOut]; omega


/-! ### Counting -/

theorem SolF_lenG (S : T2Spec R sig ϕ) :
    ρ.SolF.length ≤ S.Q.length :=
  S.solved_len (S.reach ρ.init (ρ.reach n (Nat.le_refl _)))
    (oreach_sd ρ.init (ρ.reach n (Nat.le_refl _)))

/-- **Solved deduction facts**: at most `|Q|` steps add one. -/
theorem dsol_leG (S : T2Spec R sig ϕ) :
    cnt n (fun j => ∃ d, ρ.AddD j d ∧ d.Solved) ≤ S.Q.length := by
  have key : ∀ q i j d d', i < j → j < n → ρ.AddD i d → d.Solved → Proj.Equiv q d.proj →
      ρ.AddD j d' → d'.Solved → Proj.Equiv q d'.proj → False := by
    intro q i j d d' hij hjn hi hs hq hj hs' hq'
    have hmem := ρ.facts_mono hij (by omega) hi.mem
    have hgen := gen_of_proj hmem hs ((ρ.wf j (by omega)).distinct d hmem) (hq.symm.trans hq')
    obtain ⟨f₀, hu⟩ := upd_of_D hjn hj
    rcases upd_D hu hj with ⟨_, hng⟩ | ⟨hns, rfl⟩
    · exact hng hgen
    · exact hns hs'
  have h := cnt_le_label S.Q n
    (fun j => ∃ d, ρ.AddD j d ∧ d.Solved)
    (fun q j => j < n ∧ ∃ d, ρ.AddD j d ∧ d.Solved ∧ Proj.Equiv q d.proj)
    (by
      rintro j hj ⟨d, hd, hs⟩
      have hinv := S.reach ρ.init (ρ.reach (j + 1) hj)
      obtain ⟨q, hq, he⟩ := S.label hinv hd.mem hs
      exact ⟨q, hq, hj, d, hd, hs, he⟩)
    (by
      rintro q j j' ⟨hjn, d, hj, hs, hq⟩ ⟨hjn', d', hj', hs', hq'⟩
      rcases Nat.lt_trichotomy j j' with h | h | h
      · exact (key q j j' d d' h hjn' hj hs hq hj' hs' hq').elim
      · exact h
      · exact (key q j' j d' d h hjn hj' hs' hq' hj hs hq).elim)
  simpa using h


/-- **Unsolved deduction facts**: they form a forest whose roots are produced by Narrowing,
whose measure decreases from parents to children, and in which each fact has at most
`rootBound · (|SolF| + 1)` children. -/
theorem unsolved_forestG (S : T2Spec R sig ϕ) (hterm : Terminating R)
    (hgs : GChoiceStable gch) :
    (∀ j < n, ρ.PresU j → ρ.mD j ≤ rootBound R sig) ∧
    cnt n ρ.PresU ≤ (ρ.SolF.length * R.rules.length) * (rootBound R sig + 1) *
      (rootBound R sig * (ρ.SolF.length + 1) + 1) ^ (rootBound R sig + 1) := by
  have hsrc : ∀ j < n, ρ.PresU j →
      (∃ a f₀, ρ.NOut j a f₀) ∨ ∃ i < j, ρ.PresU i ∧ ρ.ChildU i j := by
    intro j hj hp
    obtain ⟨_, d, hd, hns⟩ := hp
    have parent : ∀ x, x ∈ (ρ.s j).facts → ¬ x.Solved → ∃ i < j, ρ.AddD i x ∧ ρ.PresU i := by
      intro x hx hxs
      rcases ρ.facts_src (by omega) hx with h0 | ⟨i, hij, hi⟩
      · exact absurd (init_solved ρ.init x h0) hxs
      · exact ⟨i, hij, hi, by omega, x, hi, hxs⟩
    rcases ρ.step_srcG S hj with h | ⟨x, a, f₀, h⟩ | ⟨x, k, f₀, h⟩ | ⟨a, e, h⟩ |
        ⟨y, k, e, h⟩
    · exact Or.inl h
    · obtain ⟨hx, hxs⟩ := h.parent
      obtain ⟨i, hij, hi, hpi⟩ := parent x hx hxs
      exact Or.inr ⟨i, hij, hpi, ⟨hj, d, hd, hns⟩, x, hi, Or.inl ⟨a, f₀, h⟩⟩
    · obtain ⟨hx, hxs⟩ := h.parent
      obtain ⟨i, hij, hi, hpi⟩ := parent x hx hxs
      exact Or.inr ⟨i, hij, hpi, ⟨hj, d, hd, hns⟩, x, hi, Or.inr ⟨k, f₀, h⟩⟩
    · exact (not_AddD_AddE hd h.add).elim
    · exact (not_AddD_AddE hd h.add).elim
  have hrm : ∀ j < n, ρ.PresU j → (∃ a f₀, ρ.NOut j a f₀) → ρ.mD j ≤ rootBound R sig := by
    rintro j hj ⟨_, d, hd, hns⟩ ⟨a, f₀, h⟩
    rw [mD_eq hd, unsolved_eq h.upd hd hns]
    exact h.measureG S hterm (ρ.wf j (by omega)) (S.reach ρ.init (ρ.reach j (by omega)))
  have hdec : ∀ i j, i < n → j < n → ρ.PresU i → ρ.ChildU i j → ρ.mD j < ρ.mD i := by
    rintro i j _ hj ⟨_, x', hx', _⟩ ⟨⟨_, d, hd, hns⟩, x, hx, hop⟩
    obtain rfl := hx'.unique hx
    rw [mD_eq hx', mD_eq hd]
    rcases hop with ⟨a, f₀, h⟩ | ⟨k, f₀, h⟩
    · rw [unsolved_eq h.upd hd hns]
      exact h.measureG S (S.reach ρ.init (ρ.reach j (by omega)))
    · rw [unsolved_eq h.upd hd hns]; exact h.measure
  have hM := forest_m_le ρ.PresU (fun j => ∃ a f₀, ρ.NOut j a f₀) ρ.ChildU ρ.mD hrm hdec hsrc
  refine ⟨hM, forest_cnt' _ _ _ _ ?_ hrm ?_ hdec hsrc⟩
  · have h := cnt_le_label (prodL ρ.SolF R.rules) n
      (fun j => ρ.PresU j ∧ ∃ a f₀, ρ.NOut j a f₀)
      (fun a j => ρ.PresU j ∧ ∃ f₀, ρ.NOut j a f₀)
      (by
        rintro j hj ⟨hp, a, f₀, h⟩
        obtain ⟨h1, h2, h3⟩ := h.idx
        exact ⟨a, mem_prodL (mem_SolF (by omega) h1 h2) h3, hp, f₀, h⟩)
      (by
        rintro a j j' ⟨⟨hj, d, hd, hns⟩, f₀, h⟩ ⟨⟨hj', d', hd', hns'⟩, f₀', h'⟩
        rw [unsolved_eq h.upd hd hns] at hd
        rw [unsolved_eq h'.upd hd' hns'] at hd'
        exact AddD.inj hj hj' hd hd' (h.unique h'))
    rwa [length_prodL] at h
  · intro i hi hpi hmi
    obtain ⟨_, x, hx, _⟩ := hpi
    have h := cnt_le_label (prodL (List.range (rootBound R sig)) (none :: ρ.SolF.map some)) n
      (ρ.ChildU i)
      (fun a j => ρ.ChildU i j ∧ ((∃ g f₀, a.2 = some g ∧ ρ.FOut x j (g, a.1) f₀) ∨
        (a.2 = none ∧ ∃ f₀, ρ.GOut x j a.1 f₀)))
      (by
        intro j hj hc
        obtain ⟨_, x', hx', hop⟩ := id hc
        obtain rfl := hx'.unique hx
        have hdx : x'.side.length ≤ rootBound R sig := by
          have := side_length_le_dm (c := arSum sig + 1) (by omega) x'
          rw [mD_eq hx'] at hmi; omega
        rcases hop with ⟨⟨g, k⟩, f₀, h⟩ | ⟨k, f₀, h⟩
        · obtain ⟨h1, h2, h3⟩ := h.idx
          exact ⟨(k, some g), mem_prodL (List.mem_range.2 (by simp only at h3; omega))
            (List.mem_cons_of_mem _ (List.mem_map_of_mem (mem_SolF (by omega) h1 h2))),
            hc, Or.inl ⟨g, f₀, rfl, h⟩⟩
        · exact ⟨(k, none), mem_prodL (List.mem_range.2 (by have := h.idx; omega))
            (List.mem_cons_self ..), hc, Or.inr ⟨rfl, f₀, h⟩⟩)
      (by
        intro a j j' hq hq'
        obtain ⟨⟨⟨hj, d, hd, hns⟩, _⟩, h⟩ := hq
        obtain ⟨⟨⟨hj', d', hd', hns'⟩, _⟩, h'⟩ := hq'
        rcases h with ⟨g, f₀, he, h⟩ | ⟨he, f₀, h⟩ <;>
          rcases h' with ⟨g', f₀', he', h'⟩ | ⟨he', f₀', h'⟩
        · have : g = g' := Option.some.inj (he.symm.trans he')
          subst this
          rw [unsolved_eq h.upd hd hns] at hd
          rw [unsolved_eq h'.upd hd' hns'] at hd'
          exact AddD.inj hj hj' hd hd' (h.unique h')
        · rw [he] at he'; cases he'
        · rw [he] at he'; cases he'
        · rw [unsolved_eq h.upd hd hns] at hd
          rw [unsolved_eq h'.upd hd' hns'] at hd'
          exact AddD.inj hj hj' hd hd' (h.unique hgs (by omega) (by omega) h'))
    simpa [length_prodL] using h


/-- The number of facts at the end of the run. -/
theorem facts_n_leG (S : T2Spec R sig ϕ) :
    (ρ.s n).facts.length ≤ (S.Q.length) +
      cnt n (fun j => ∃ d, ρ.AddD j d ∧ d.Solved) + cnt n ρ.PresU := by
  rw [ρ.facts_length n (Nat.le_refl _)]
  have h0 : (ρ.s 0).facts.length ≤ S.Q.length := by
    have := S.solved_len (S.reach ρ.init (ρ.reach 0 (Nat.zero_le _)))
      (init_solvedDistinct ρ.init)
    rwa [List.filter_eq_self.2 fun f hf => decide_eq_true (init_solved ρ.init f hf)] at this
  have h1 := cnt_or_le (n := n) (P := fun j => ∃ d, ρ.AddD j d)
    (P₁ := fun j => ∃ d, ρ.AddD j d ∧ d.Solved) (P₂ := ρ.PresU) fun j hj ⟨d, hd⟩ => by
      by_cases hs : d.Solved
      · exact Or.inl ⟨d, hd, hs⟩
      · exact Or.inr ⟨hj, d, hd, hs⟩
  omega

/-- **Redundant deduction facts** (equational facts added by `⊕`): each operation adds at
most one such fact between two additions of deduction facts. -/
theorem red_leG (S : T2Spec R sig ϕ) (hterm : Terminating R) (hgs : GChoiceStable gch)
    (hun : Uniform ch) :
    cnt n ρ.RedC ≤ (ρ.ops (rootBound R sig)).length * ((ρ.s n).facts.length + 1) := by
  have hM := (unsolved_forestG (ρ := ρ) S hterm hgs).1
  -- the parent of F-Solving or F-Solving′ has a bounded number of side conditions
  have hpar : ∀ j < n, ∀ x, x ∈ (ρ.s j).facts → ¬ x.Solved →
      x ∈ (ρ.s n).facts ∧ x.side.length ≤ rootBound R sig := by
    intro j hj x hx hxs
    refine ⟨ρ.facts_mono (by omega) (Nat.le_refl _) hx, ?_⟩
    rcases ρ.facts_src (by omega) hx with h0 | ⟨i, hij, hi⟩
    · exact absurd (init_solved ρ.init x h0) hxs
    · have := hM i (by omega) ⟨by omega, x, hi, hxs⟩
      rw [mD_eq hi] at this
      have := side_length_le_dm (c := arSum sig + 1) (by omega) x
      omega
  have h := cnt_le_label (prodL (ρ.ops (rootBound R sig)) (List.range ((ρ.s n).facts.length + 1)))
    n ρ.RedC
    (fun a j => ρ.RedC j ∧ (∃ f₀, ρ.DOut j a.1 f₀) ∧ (ρ.s j).facts.length = a.2)
    (by
      rintro j hj hr
      obtain ⟨_, _, o, f₀, h⟩ := id hr
      have hv : (ρ.s j).facts.length < (ρ.s n).facts.length + 1 := by
        obtain ⟨L', hL'⟩ := ρ.facts_suffix (i := j) (j := n) (by omega) (Nat.le_refl _)
        rw [hL', List.length_append]; omega
      refine ⟨(o, (ρ.s j).facts.length), mem_prodL ?_ (List.mem_range.2 hv), hr, ⟨f₀, h⟩, rfl⟩
      cases o with
      | narr a =>
        have h' : ρ.NOut j a f₀ := h
        obtain ⟨h1, h2, h3⟩ := h'.idx
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem ?_))
        exact mem_prodL (mem_SolF (by omega) h1 h2) h3
      | fs x a =>
        obtain ⟨g, k⟩ := a
        have h' : ρ.FOut x j (g, k) f₀ := h
        obtain ⟨h1, h2, h3⟩ := h'.idx
        obtain ⟨hx, hxs⟩ := h'.parent
        obtain ⟨hxn, hxl⟩ := hpar j hj x hx hxs
        refine List.mem_append_left _ (List.mem_append_right _ ?_)
        exact List.mem_map.2 ⟨(x, (g, k)), mem_prodL hxn (mem_prodL (mem_SolF (by omega) h1 h2)
          (List.mem_range.2 (by simp only at h3; omega))), rfl⟩
      | gs x k =>
        have h' : ρ.GOut x j k f₀ := h
        have h3 := h'.idx
        obtain ⟨hx, hxs⟩ := h'.parent
        obtain ⟨hxn, hxl⟩ := hpar j hj x hx hxs
        refine List.mem_append_right _ ?_
        exact List.mem_map.2 ⟨(x, k), mem_prodL hxn (List.mem_range.2 (by omega)), rfl⟩)
    (by
      have key : ∀ (a : DOp F × Nat) j j', j ≤ j' → (ρ.RedC j ∧ (∃ f₀, ρ.DOut j a.1 f₀) ∧
          (ρ.s j).facts.length = a.2) → (ρ.RedC j' ∧ (∃ f₀, ρ.DOut j' a.1 f₀) ∧
          (ρ.s j').facts.length = a.2) → j = j' := by
        rintro a j j' hjj ⟨⟨hj, ⟨e, he⟩, _⟩, ⟨f₀, h⟩, hl⟩ ⟨⟨hj', ⟨e', he'⟩, _⟩, ⟨f₀', h'⟩, hl'⟩
        have hF : (ρ.s j').facts = (ρ.s j).facts :=
          ρ.facts_eq_of_length hjj (by omega) (hl.trans hl'.symm)
        have e1 := upd_E h.upd he
        have e2 := upd_E h'.upd he'
        rw [hF] at e2
        subst e1 e2
        exact AddE.inj hj hj' he he' (redEq_equiv hun _ (h.unique hgs (by omega) (by omega) h'))
      intro a j j' hq hq'
      rcases Nat.le_total j j' with hjj | hjj
      · exact key a j j' hjj hq hq'
      · exact (key a j' j hjj hq' hq).symm)
  rwa [length_prodL, List.length_range] at h

/-- **Equational facts**: a forest whose roots are added by Unifying or `⊕`, and whose
children are added by E-Solving′. -/
theorem eq_leG (S : T2Spec R sig ϕ) (hgs : GChoiceStable gch) :
    cnt n ρ.PresE ≤ (cnt n ρ.UC + cnt n ρ.RedC) * (2 * (arSum sig + 1) + 1) *
      (2 * (arSum sig + 1) + 1) ^ (2 * (arSum sig + 1) + 1) := by
  have hok : ∀ j, j < n → ∀ e, ρ.AddE j e → e.side.length ≤ 2 * (arSum sig + 1) := fun j hj e he =>
    (S.eqOK ρ.init (ρ.reach (j + 1) hj) e he.mem).2
  refine forest_cnt' ρ.PresE (fun j => ρ.UC j ∨ ρ.RedC j) ρ.ChildE ρ.mE ?_ ?_ ?_ ?_ ?_
  · have h := cnt_or_le (n := n) (P := fun j => ρ.PresE j ∧ (ρ.UC j ∨ ρ.RedC j))
      (P₁ := ρ.UC) (P₂ := ρ.RedC) fun j _ h => h.2
    exact h
  · rintro j hj ⟨_, e, he⟩ _
    rw [mE_eq he]; exact hok j hj e he
  · intro i hi hpi _
    obtain ⟨_, y, hy⟩ := hpi
    have h := cnt_le_label (List.range (2 * (arSum sig + 1))) n (ρ.ChildE i)
      (fun k j => ρ.ChildE i j ∧ ∃ e, ρ.GEOut y j k e)
      (by
        intro j hj hc
        obtain ⟨_, y', hy', k, e, h⟩ := id hc
        obtain rfl := hy'.unique hy
        have := h.idx.1
        have := hok i hi y' hy'
        exact ⟨k, List.mem_range.2 (by omega), hc, e, h⟩)
      (by
        rintro k j j' ⟨⟨⟨hj, _⟩, _⟩, e, h⟩ ⟨⟨⟨hj', _⟩, _⟩, e', h'⟩
        exact AddE.inj hj hj' h.add h'.add (h.unique hgs (by omega) (by omega) h'))
    simpa using h
  · rintro i j _ _ ⟨_, y', hy'⟩ ⟨_, y, hy, k, e, h⟩
    obtain rfl := hy'.unique hy
    rw [mE_eq hy', mE_eq h.add]
    have := h.idx.2; omega
  · rintro j hj ⟨_, e, he⟩
    rcases ρ.step_srcG S hj with ⟨a, f₀, h⟩ | ⟨x, a, f₀, h⟩ | ⟨x, k, f₀, h⟩ |
        ⟨a, e', h⟩ | ⟨y, k, e', h⟩
    · exact Or.inl (Or.inr ⟨hj, ⟨e, he⟩, .narr a, f₀, h⟩)
    · exact Or.inl (Or.inr ⟨hj, ⟨e, he⟩, .fs x a, f₀, h⟩)
    · exact Or.inl (Or.inr ⟨hj, ⟨e, he⟩, .gs x k, f₀, h⟩)
    · exact Or.inl (Or.inl ⟨hj, a, e', h⟩)
    · have hy := h.1
      rcases ρ.eqs_src (by omega) hy with h0 | ⟨i, hij, hi⟩
      · have := h.idx.1
        rw [init_eqs ρ.init y h0] at this; simp at this
      · exact Or.inr ⟨i, hij, ⟨by omega, y, hi⟩, ⟨hj, e, he⟩, y, hi, k, e', h⟩



end ORun

/-- Narrowing `g(a₁, …, x, …, aₖ)` (with ground `aᵢ` in normal form) only applies at the root. -/
theorem one_narrow_hole {R : RewriteSystem F} {g : F} {A B : List (Term F)} {x : Nat}
    (hAB : ∀ a ∈ A ++ B, a.Ground ∧ NormalForm R a) {C : Ctx F} {t l r : Term F}
    {σ : Nat → Term F} (hft : Term.app g (A ++ .var x :: B) = C.fill t) (htv : ∀ x, t ≠ .var x)
    (hlr : (l, r) ∈ R.rules) (hσ : IsMGU σ l t) : C = .hole := by
  cases C with
  | hole => rfl
  | app f pre C post =>
    exfalso
    simp only [Ctx.fill, Term.app.injEq] at hft
    have hm : C.fill t ∈ A ++ .var x :: B := by rw [hft.2]; simp
    rcases List.mem_append.1 hm with h | h
    · obtain ⟨hg, hn⟩ := hAB _ (List.mem_append_left _ h)
      exact no_narrow_nf hn hg rfl hlr hσ
    · rcases List.mem_cons.1 h with h | h
      · cases C with
        | hole => exact htv x (by simpa [Ctx.fill] using h)
        | app _ _ _ _ => simp [Ctx.fill] at h
      · obtain ⟨hg, hn⟩ := hAB _ (List.mem_append_right _ h)
        exact no_narrow_nf hn hg rfl hlr hσ

/-- Narrowing `g(a₁, …, aₖ)` (with ground `aᵢ` in normal form) only applies at the root. -/
theorem args_narrow_hole {R : RewriteSystem F} {g : F} {as : List (Term F)}
    (has : ∀ a ∈ as, a.Ground ∧ NormalForm R a) {C : Ctx F} {t l r : Term F}
    {σ : Nat → Term F} (hft : Term.app g as = C.fill t)
    (hlr : (l, r) ∈ R.rules) (hσ : IsMGU σ l t) : C = .hole := by
  cases C with
  | hole => rfl
  | app f pre C post =>
    exfalso
    simp only [Ctx.fill, Term.app.injEq] at hft
    have hm : C.fill t ∈ as := by rw [hft.2]; simp
    obtain ⟨hg, hn⟩ := has _ hm
    exact no_narrow_nf hn hg rfl hlr hσ

/-! ### The polynomial bound -/

def t2Kg (R : RewriteSystem F) (sig : Signature F) : Nat :=
  (R.rules.length + 1) * (2 * ORun.rootBound R sig + 2) * (2 * (arSum sig + 1) + 2)

def t2dg (R : RewriteSystem F) (sig : Signature F) : Nat :=
  2 * ORun.rootBound R sig + 2 * (arSum sig + 1) + 22

def t2cg (R : RewriteSystem F) (sig : Signature F) : Nat :=
  (t2Kg R sig * (0 + 1)) ^ t2dg R sig

/-- **Theorem 2** (generic): the number of steps is polynomial in the number of labels. -/
theorem theorem2_boundG {R : RewriteSystem F} {ch : RecipeChoice F} {gch : GroundChoice F}
    {sig : Signature F} {ϕ : Frame F} (S : T2Spec R sig ϕ) (hterm : Terminating R)
    (hgs : GChoiceStable gch) (hun : Uniform ch) {n : Nat} (ρ : ORun R ch gch sig ϕ n) :
    n ≤ t2cg R sig * (S.Q.length + 1) ^ t2dg R sig := by
  have hRed := ρ.red_leG S hterm hgs hun
  rw [ORun.length_ops] at hRed
  have h1 := ρ.SolF_lenG S
  have h2 := ρ.dsol_leG S
  have h4 := ρ.facts_n_leG S
  exact t2_arith (Sy := 0) (by omega) (by omega)
    (ρ.unsolved_forestG S hterm hgs).2 (by omega) hRed ρ.uc_le (ρ.eq_leG S hgs) ρ.n_le

/-- **Theorem 2** (generic): if, for every frame in normal form, the theory has a `T2Spec`
with at most `k · (|L| + 1)^e` labels (`L` a list containing the subterms of the frame), then the
optimized saturation runs in a polynomial number of steps. -/
theorem theorem2G {R : RewriteSystem F} {sig : Signature F} (hterm : Terminating R) (k e : Nat)
    (spec : ∀ (ϕ : Frame F) (L : List (Term F)), FrameNF R ϕ → Covers ϕ L →
      ∃ S : T2Spec R sig ϕ, S.Q.length + 1 ≤ k * (L.length + 1) ^ e) :
    ∃ c d : Nat, ∀ (ch : RecipeChoice F) (gch : GroundChoice F), Uniform ch → GChoiceStable gch →
      ∀ (ϕ : Frame F) (L : List (Term F)) (n : Nat), FrameNF R ϕ → Covers ϕ L →
        ORun R ch gch sig ϕ n → n ≤ c * (L.length + 1) ^ d := by
  refine ⟨t2cg R sig * k ^ t2dg R sig, e * t2dg R sig, fun ch gch hun hgs ϕ L n hnf hL ρ => ?_⟩
  obtain ⟨S, hS⟩ := spec ϕ L hnf hL
  have h := theorem2_boundG S hterm hgs hun ρ
  have h2 := Nat.pow_le_pow_left hS (t2dg R sig)
  rw [Nat.mul_pow, ← Nat.pow_mul] at h2
  rw [Nat.mul_assoc]
  exact Nat.le_trans h (Nat.mul_le_mul_left _ h2)

end CK
