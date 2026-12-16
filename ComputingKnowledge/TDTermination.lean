import ComputingKnowledge.BlindTermination

/-!
# Section 5.2.3 — Termination for trapdoor commitment (Lemma 12, Appendix B.3)

`R_td`: `open(td(x, y, z), y) → x`, `td(x₂, f(x₁, y, z, x₂), z) → td(x₁, y, z)`,
`open(td(x₁, y, z), f(x₁, y, z, x₂)) → x₂`, `f(x₂, f(x₁, y, z, x₂), z, x₃) → f(x₁, y, z, x₃)`.

We let `G(ϕ)` be `st_{R_E}(ϕ)` together with the terms `td(t₁, r, tp)` such that
`f(t₁, r, tp, t₂) ∈ st_{R_E}(ϕ)` for some `t₂`; this set is closed under subterms and rewriting.
The solved facts are then of the paper's types 1–4: `[t | ∅]` with `t ∈ G(ϕ)` (types 1 and 2),
`[g(x₁, …, xₖ) | x₁, …, xₖ]`, and `[f(t₁, r, tp, x) | x]` with `f(t₁, r, tp, t₂) ∈ st_{R_E}(ϕ)`.
The unsolved facts (the paper's types 5–19) are covered by four cases: the term is in a public
context over the side terms (which may also use `f(t₁, r, tp, ·)` once the corresponding type 4
fact exists), the term is in `G(ϕ)`, the term is `td(A, B, C)`, or the term is `f(A, B, C, x)`
where `x` is a side term occurring in no other side term; in the last two cases either
`f(A, B, C, D) ∈ st_{R_E}(ϕ)` or `f(A, B, C, D)` is a side term, for some `D`.

As in the paper, the signature contains `td` (with arity 3).
-/

namespace CK

variable {F : Type}

open Classical

/-! ### Generic lemmas -/

/-- Solving `X ▷ t₁` with a fact `[g(…, x', …) | x']` whose other arguments are ground,
presented as the unification problem `g'(x', u) = g'(a, b)`. -/
theorem measure_type3g {pre post : Side F} {X : Nat} {t₁ : Term F} {σ : Nat → Term F} {g : F}
    {x' : Nat} {u a b : Term F} (hu : u.Ground)
    (hdisj : ¬ listVars (t₁ :: (pre ++ post).map Prod.snd) x')
    (hσ : IsMGU σ (.app g [.var x', u]) (.app g [a, b]))
    (hvt : ∀ z, (Term.app g [a, b]).vars z → t₁.vars z)
    (hsza : a.size < t₁.size) {Δ₂ : Side F}
    (hΔ₂ : Δ₂.map Prod.snd = [.var x']) :
    LexLt (sideMeasure (Side.subst σ (pre ++ post) ++ Δ₂.subst σ))
      (sideMeasure (pre ++ (X, t₁) :: post)) := by
  rw [sideMeasure_split]
  obtain ⟨P, hP⟩ : ∃ P, P = (pre ++ post).map Prod.snd := ⟨_, rfl⟩
  rw [← hP] at hdisj ⊢
  have hxa : ¬ a.vars x' := fun h =>
    hdisj ⟨_, List.mem_cons_self .., hvt _ (Term.occ_app.2 ⟨a, by simp, h⟩)⟩
  have hxb : ¬ b.vars x' := fun h =>
    hdisj ⟨_, List.mem_cons_self .., hvt _ (Term.occ_app.2 ⟨b, by simp, h⟩)⟩
  have hxP : ∀ t ∈ P, ¬ t.vars x' := fun t ht h => hdisj ⟨t, List.mem_cons_of_mem _ ht, h⟩
  have hub : b.subst σ = u := by
    have h1 := hσ.1
    simp only [Term.subst_app, List.map_cons, List.map_nil, Term.app.injEq, List.cons.injEq,
      true_and, and_true] at h1
    rw [← h1.2, Term.subst_ground hu]
  -- the canonical unifier `σ₀ = {x' ↦ aτ} ∪ τ` where `τ` matches `b` against `u`
  let τ : Nat → Term F := fun v => if b.vars v then σ v else .var v
  have hτin : ∀ v, b.vars v → (τ v).Ground := by
    intro v hv q hq
    simp only [τ, hv, ite_true] at hq
    exact hu q (by rw [← hub]; exact (Term.occ_bind.2 ⟨_, hv, hq⟩))
  have hτout : ∀ v, ¬ b.vars v → τ v = .var v := fun v hv => by simp [τ, hv]
  have hbτ : b.subst τ = u := by
    rw [← hub]; exact Term.subst_congr fun v hv => by simp [τ, hv]
  have hτvars : ∀ t : Term F, ∀ z, (t.subst τ).vars z → t.vars z ∧ ¬ b.vars z := by
    intro t z hz
    obtain ⟨v, hv, hz⟩ := Term.vars_subst.1 hz
    by_cases hb : b.vars v
    · exact absurd hz (Term.ground_noVars (hτin v hb) z)
    · rw [hτout v hb] at hz
      simp only [Term.vars, Term.occ_atom, Atom.var.injEq] at hz
      subst hz; exact ⟨hv, hb⟩
  let σ₀ : Nat → Term F := fun v => if v = x' then a.subst τ else τ v
  have hσ₀a : ∀ t : Term F, ¬ t.vars x' → t.subst σ₀ = t.subst τ := fun t ht =>
    Term.subst_congr fun v hv => by
      have : v ≠ x' := fun e => ht (e ▸ hv)
      simp [σ₀, this]
  have hmgu0 : IsMGU σ₀ (.app g [.var x', u]) (.app g [a, b]) := by
    refine ⟨?_, fun θ hθ => ⟨θ, fun v => ?_⟩, fun v h1 h2 => ?_, fun v hv z hz => ?_,
      fun v => ?_⟩
    · simp only [Term.subst_app, List.map_cons, List.map_nil, Term.subst_var, σ₀, ite_true,
        Term.subst_ground hu, hσ₀a a hxa, hσ₀a b hxb, hbτ]
    · simp only [Term.subst_app, List.map_cons, List.map_nil, Term.subst_var, Term.app.injEq,
        List.cons.injEq, true_and, and_true] at hθ
      have hag : ∀ w, b.vars w → τ w = θ w := fun w hw =>
        subst_agree (hbτ.trans ((Term.subst_ground hu θ).symm.trans hθ.2)) w hw
      have key : ∀ w, (τ w).subst θ = θ w := by
        intro w
        by_cases hw : b.vars w
        · rw [Term.subst_ground (hτin w hw), hag w hw]
        · rw [hτout w hw, Term.subst_var]
      by_cases hv : v = x'
      · subst hv
        simp only [σ₀, ite_true]
        rw [hθ.1, Term.subst_subst]
        exact Term.subst_congr fun w _ => (key w).symm
      · simp only [σ₀, hv, ite_false]; exact (key v).symm
    · have hv : v ≠ x' := fun e => h1 (Term.occ_app.2 ⟨Term.var x', by simp, by rw [e]; exact .here⟩)
      have hb : ¬ b.vars v := fun h => h2 (Term.occ_app.2 ⟨b, by simp, h⟩)
      simp [σ₀, hv, hτout v hb]
    · by_cases hvx : v = x'
      · simp only [σ₀, hvx, ite_true] at hz
        exact Or.inr (Term.occ_app.2 ⟨a, by simp, (hτvars a z hz).1⟩)
      · simp only [σ₀, hvx, ite_false] at hz
        by_cases hb : b.vars v
        · exact absurd hz (Term.ground_noVars (hτin v hb) z)
        · rw [hτout v hb] at hz
          simp only [Term.vars, Term.occ_atom, Atom.var.injEq] at hz
          subst hz; exact hv
    · by_cases hvx : v = x'
      · simp only [σ₀, hvx, ite_true]
        conv => rhs; rw [← Term.subst_id (a.subst τ)]
        refine Term.subst_congr fun w hw => ?_
        have hw' := hτvars a w hw
        have : w ≠ x' := fun e => hxa (e ▸ hw'.1)
        simp [σ₀, this, hτout w hw'.2, Term.idS]
      · simp only [σ₀, hvx, ite_false]
        by_cases hb : b.vars v
        · exact Term.subst_ground (hτin v hb) _
        · rw [hτout v hb, Term.subst_var]; simp [σ₀, hvx, hτout v hb]
  have hσ' : IsMGU σ ((Term.app g [Term.var x', u]).subst (Term.ren fun x => x))
      ((Term.app g [a, b]).subst (Term.ren fun x => x)) := by
    rw [Term.ren_id, Term.ren_id]; exact hσ
  obtain ⟨δ, hδ, hv⟩ := mgu_variant Bijective.id hmgu0 hσ' (P ++ [Term.var x'])
  rw [map_ren_id] at hv
  have hres : (Side.subst σ (pre ++ post) ++ Δ₂.subst σ).map Prod.snd =
      (P ++ [Term.var x']).map (Term.subst σ) := by
    rw [List.map_append, side_subst_snd, side_subst_snd, hΔ₂, hP, List.map_append (l₁ := List.map Prod.snd (pre ++ post))]
  have h0 : (P ++ [Term.var x']).map (Term.subst σ₀) = P.map (Term.subst τ) ++ [a.subst τ] := by
    rw [List.map_append]
    congr 1
    · exact List.map_congr_left fun t ht => hσ₀a t (hxP t ht)
    · simp [σ₀]
  simp only [sideMeasure, termMeasure, hres, hv, varCount_ren hδ, sizeSum_ren, h0]
  have hsub : ∀ z, listVars (P.map (Term.subst τ) ++ [a.subst τ]) z →
      listVars (t₁ :: P) z ∧ ¬ b.vars z := by
    intro z ⟨t, ht, hz⟩
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨t, htP, rfl⟩ := List.mem_map.1 ht
      exact ⟨⟨t, List.mem_cons_of_mem _ htP, (hτvars t z hz).1⟩, (hτvars t z hz).2⟩
    · rw [List.mem_singleton] at ht; subst ht
      exact ⟨⟨_, List.mem_cons_self .., hvt _ (Term.occ_app.2 ⟨a, by simp, (hτvars a z hz).1⟩)⟩,
        (hτvars a z hz).2⟩
  by_cases hex : ∃ v, b.vars v
  · obtain ⟨v, hv⟩ := hex
    left
    exact varCount_lt (fun z hz => (hsub z hz).1)
      ⟨_, List.mem_cons_self .., hvt _ (Term.occ_app.2 ⟨b, by simp, hv⟩)⟩ fun h => (hsub v h).2 hv
  · have hτid : ∀ t : Term F, t.subst τ = t := fun t =>
      (Term.subst_congr fun v _ => hτout v fun h => hex ⟨v, h⟩).trans (Term.subst_id t)
    have hle := varCount_le (fun z hz => (hsub z hz).1)
    have hPτ : P.map (Term.subst τ) = P := by
      conv => rhs; rw [← List.map_id P]
      exact List.map_congr_left fun t _ => hτid t
    have hsz : sizeSum (P.map (Term.subst τ) ++ [a.subst τ]) <
        t₁.size + sizeSum P := by
      rw [hPτ, hτid a]
      simp only [sizeSum, List.map_append, List.sum_append, Term.size]
      simp; omega
    rcases Nat.lt_or_eq_of_le hle with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hsz⟩


/-- A most general unifier does not introduce a variable absent from both terms. -/
theorem mgu_noVar {σ : Nat → Term F} {s t : Term F} (hσ : IsMGU σ s t) {x : Nat}
    (hs : ¬ s.vars x) (ht : ¬ t.vars x) {v : Nat} (hv : (σ v).vars x) : v = x := by
  by_cases h : s.vars v ∨ t.vars v
  · exact absurd (hσ.2.2.2.1 v h x hv) (by rintro (h | h) <;> contradiction)
  · rw [hσ.2.2.1 v (fun h' => h (Or.inl h')) (fun h' => h (Or.inr h'))] at hv
    simp only [Term.vars, Term.occ_atom, Atom.var.injEq] at hv
    exact hv.symm

/-- Unifying `g(y₁, …, yₖ)` (fresh, distinct `yᵢ`) with `g(s₁, …, sₖ)`: some `θ'` maps every
`σ v` (`v ∉ ys`) back to `v`. -/
theorem mgu_zip_fix {σ : Nat → Term F} {g : F} {ys : List Nat} {ss : List (Term F)}
    (hnd : ys.Nodup) (hl : ys.length = ss.length) (hd : ∀ y ∈ ys, ∀ s ∈ ss, ¬ s.vars y)
    (hσ : IsMGU σ (.app g (ys.map Term.var)) (.app g ss)) :
    ∃ θ' : Nat → Term F, ∀ v, v ∉ ys → (σ v).subst θ' = .var v := by
  let θ := Side.toSubst (ys.zip ss)
  have fix0 : ∀ z, z ∉ ys → θ z = .var z := fun z hz =>
    toSubst_of_not_key fun p hp e => hz (e ▸ (List.of_mem_zip hp).1)
  obtain ⟨θ', h⟩ := hσ.2.1 θ (by
    rw [Term.subst_app, Term.subst_app, toSubst_zip ys ss hnd hl]
    congr 1
    conv => lhs; rw [← List.map_id ss]
    exact (List.map_congr_left fun s hs =>
      ((Term.subst_congr (τ := Term.idS) fun z hz => fix0 z fun h => hd z h s hs hz).trans
        (Term.subst_id s)).symm))
  exact ⟨θ', fun v hv => (h v).symm.trans (fix0 v hv)⟩

theorem var_isolated {σ θ' : Nat → Term F} {P : Nat → Prop}
    (hθ : ∀ v, P v → (σ v).subst θ' = .var v) {w z v : Nat} (hw : P w) (hv : P v)
    (hz : σ w = .var z) (hzv : (σ v).vars z) : v = w := by
  have h1 : ((σ v).subst θ').vars w := Term.vars_subst.2 ⟨z, hzv, by
    have := hθ w hw; rw [hz, Term.subst_var] at this; rw [this]; exact .here⟩
  rw [hθ v hv] at h1
  simp only [Term.vars, Term.occ_atom, Atom.var.injEq] at h1
  exact h1.symm

theorem IsMGU.congr {σ : Nat → Term F} {s t s' t' : Term F}
    (he : ∀ θ : Nat → Term F, s.subst θ = t.subst θ ↔ s'.subst θ = t'.subst θ)
    (hv : ∀ z, s.vars z ∨ t.vars z ↔ s'.vars z ∨ t'.vars z) (h : IsMGU σ s t) :
    IsMGU σ s' t' :=
  ⟨(he σ).1 h.1, fun θ hθ => h.2.1 θ ((he θ).2 hθ),
    fun x h1 h2 => h.2.2.1 x (fun h => ((hv x).1 (Or.inl h)).elim h1 h2)
      (fun h => ((hv x).1 (Or.inr h)).elim h1 h2),
    fun x hx y hy => (hv y).1 (h.2.2.2.1 x ((hv x).2 hx) y hy), h.2.2.2.2⟩

theorem list_three {L : List (Term F)} (h : L.length = 3) : ∃ a b c, L = [a, b, c] := by
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, L⟩⟩⟩⟩ <;> simp at h
  exact ⟨a, b, c, rfl⟩

end CK

namespace CK.TDT

open CK

abbrev tdT (a b c : Term TD) : Term TD := .app .td [a, b, c]
abbrev fT (a b c d : Term TD) : Term TD := .app .f [a, b, c, d]

/-! ### `R_td` terminates -/

theorem step_size {u v : Term TD} (h : Step Rtd u v) : v.size < u.size := by
  cases h with
  | mk C l r σ hlr =>
    apply size_fill_lt'
    simp only [Rtd, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlr
    rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Term.size] <;> omega

theorem Rtd_terminating : Terminating Rtd :=
  Subrelation.wf (fun h => step_size h) (InvImage.wf Term.size Nat.lt_wfRel.wf)

/-! ### The set `G(ϕ)` -/

variable (sig : Signature TD) (ϕ : Frame TD)

abbrev Gx (t : Term TD) : Prop := ExtSubtermFrame Rtd ϕ t

/-- `f(A, B, C, D) ∈ st_{R_E}(ϕ)` for some `D`. -/
def Wit (A B C : Term TD) : Prop := ∃ D, Gx ϕ (fT A B C D)

def G (t : Term TD) : Prop := Gx ϕ t ∨ ∃ A B C, t = tdT A B C ∧ Wit ϕ A B C

variable {sig ϕ}

theorem Gx.arg {g : TD} {ts : List (Term TD)} {t : Term TD} (h : Gx ϕ (.app g ts))
    (ht : t ∈ ts) : Gx ϕ t := ExtSubtermFrame.sub h (Sub.arg ht)

theorem Wit.ground {A B C : Term TD} (h : Wit ϕ A B C) : A.Ground ∧ B.Ground ∧ C.Ground := by
  obtain ⟨D, h⟩ := h
  exact ⟨(h.arg (by simp)).ground, (h.arg (by simp)).ground, (h.arg (by simp)).ground⟩
where
  ground {t : Term TD} (h : Gx ϕ t) : t.Ground := ExtSubtermFrame.ground h

theorem Gx.ground {t : Term TD} (h : Gx ϕ t) : t.Ground := ExtSubtermFrame.ground h

theorem G.ground {t : Term TD} (h : G ϕ t) : t.Ground := by
  rcases h with h | ⟨A, B, C, rfl, hw⟩
  · exact h.ground
  · obtain ⟨hA, hB, hC⟩ := hw.ground
    intro q hq
    simp only [Term.occ_app, List.mem_cons, List.not_mem_nil, or_false] at hq
    obtain ⟨t, rfl | rfl | rfl, hq⟩ := hq
    · exact hA q hq
    · exact hB q hq
    · exact hC q hq

theorem G.sub {t v : Term TD} (h : G ϕ t) (hv : Sub v t) : G ϕ v := by
  rcases h with h | ⟨A, B, C, rfl, D, hw⟩
  · exact Or.inl (ExtSubtermFrame.sub h hv)
  · rcases Sub.cases hv with e | ⟨t, ht, hs⟩
    · exact Or.inr ⟨A, B, C, e, D, hw⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      left
      rcases ht with rfl | rfl | rfl <;> exact ExtSubtermFrame.sub (hw.arg (by simp)) hs

theorem Gx.step {t v : Term TD} (h : Gx ϕ t) (hs : Step Rtd t v) : Gx ϕ v := by
  obtain ⟨w, hw, he⟩ := h; exact ⟨w, hw, .step he hs⟩

/-- A step inside an argument of `g(pre ++ X :: post)`. -/
theorem step_arg {g : TD} {pre post : List (Term TD)} {C : Ctx TD} {l r : Term TD}
    {σ : Nat → Term TD} (hlr : (l, r) ∈ Rtd.rules) :
    Step Rtd (.app g (pre ++ C.fill (l.subst σ) :: post))
      (.app g (pre ++ C.fill (r.subst σ) :: post)) :=
  Step.mk (.app g pre C post) l r σ hlr

theorem G.step {t v : Term TD} (h : G ϕ t) (hs : Step Rtd t v) : G ϕ v := by
  rcases h with h | ⟨A, B, C, rfl, D, hw⟩
  · exact Or.inl (h.step hs)
  · right
    generalize ht : tdT A B C = t at hs
    cases hs with
    | mk Cx l r σ hlr =>
      cases Cx with
      | hole =>
        simp only [Ctx.fill] at ht ⊢
        simp only [Rtd, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlr
        rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at ht
        obtain ⟨rfl, rfl, rfl⟩ := ht
        refine ⟨σ 0, σ 1, σ 2, by simp, σ 3, ?_⟩
        have := hw.arg (t := fT (σ 0) (σ 1) (σ 2) (σ 3)) (by simp)
        exact this
      | app g pre C' post =>
        simp only [Ctx.fill, Term.app.injEq] at ht ⊢
        obtain ⟨rfl, hl⟩ := ht
        have hl3 : (pre ++ C'.fill (r.subst σ) :: post).length = 3 := by
          have := congrArg List.length hl; simp at this ⊢; omega
        obtain ⟨A', B', C'', e⟩ := list_three hl3
        refine ⟨A', B', C'', by rw [e]; exact ⟨rfl, rfl⟩, D, ?_⟩
        have hst := step_arg (g := TD.f) (pre := pre) (post := post ++ [D]) (C := C') (σ := σ) hlr
        have e1 : pre ++ C'.fill (l.subst σ) :: (post ++ [D]) = [A, B, C, D] := by
          rw [← List.cons_append, ← List.append_assoc, ← hl]; rfl
        have e2 : pre ++ C'.fill (r.subst σ) :: (post ++ [D]) = [A', B', C'', D] := by
          rw [← List.cons_append, ← List.append_assoc, e]; rfl
        rw [e1, e2] at hst
        exact hw.step hst

/-! ### The invariant -/

variable (sig ϕ)

/-- Type 4: `[f(t₁, r, tp, x) | x]`. -/
def T4 (f : DFact TD) (A B C : Term TD) : Prop :=
  ∃ x, f.t = fT A B C (.var x) ∧ f.side.map Prod.snd = [.var x] ∧ Wit ϕ A B C

def S4 (Fs : List (DFact TD)) (A B C : Term TD) : Prop := ∃ f ∈ Fs, T4 ϕ f A B C

def LeafT (Fs : List (DFact TD)) (S : List (Term TD)) (τ : Term TD) : Prop :=
  τ ∈ S ∨ (G ϕ τ ∧ Generated Fs τ)

/-- Public contexts, which may also use `f(A, B, C, ·)` when `E A B C`. -/
inductive BuiltT (T : Term TD → Prop) (E : Term TD → Term TD → Term TD → Prop) : Term TD → Prop
  | base {t : Term TD} : T t → BuiltT T E t
  | app (g : TD) (ts : List (Term TD)) : g ∈ sig.syms → ts.length = sig.ar g →
      (∀ t ∈ ts, BuiltT T E t) → BuiltT T E (.app g ts)
  | f4 {A B C s : Term TD} : E A B C → BuiltT T E s → BuiltT T E (fT A B C s)

/-- `x` is a side term and occurs in no other side term. -/
def Iso (f : DFact TD) (x : Nat) : Prop :=
  Term.var x ∈ f.side.map Prod.snd ∧ ∀ s ∈ f.side.map Prod.snd, s ≠ .var x → ¬ s.vars x

def W (f : DFact TD) (A B C : Term TD) : Prop :=
  Wit ϕ A B C ∨ ∃ D, fT A B C D ∈ f.side.map Prod.snd

def UInvT (Fs : List (DFact TD)) (f : DFact TD) : Prop :=
  (∃ w, BuiltT sig (LeafT ϕ Fs (f.side.map Prod.snd)) (S4 ϕ Fs) w ∧ Sub f.t w) ∨
  G ϕ f.t ∨ (∃ A B C, f.t = tdT A B C ∧ W ϕ f A B C) ∨
  (∃ A B C x, f.t = fT A B C (.var x) ∧ W ϕ f A B C ∧ Iso f x)

def TInv (Fs : List (DFact TD)) : Prop :=
  (∀ f ∈ Fs, f.Solved → (f.side = [] ∧ G ϕ f.t) ∨
      (∃ g ∈ sig.syms, Proj.Equiv (symProj g (sig.ar g)) f.proj) ∨ ∃ A B C, T4 ϕ f A B C) ∧
  (∀ f ∈ Fs, ¬ f.Solved → UInvT sig ϕ Fs f)

def GoodT (Fs : List (DFact TD)) (f₀ : DFact TD) : Prop :=
  (f₀.Solved → Generated Fs f₀.t ∨ G ϕ f₀.t ∨
    ∃ A B C x, f₀.t = fT A B C (.var x) ∧ Wit ϕ A B C) ∧
  (¬ f₀.Solved → UInvT sig ϕ Fs f₀)

variable {sig ϕ}

theorem S4.wit {Fs : List (DFact TD)} {A B C : Term TD} (h : S4 ϕ Fs A B C) : Wit ϕ A B C :=
  let ⟨_, _, _, _, _, h⟩ := h; h

theorem fT_subst_ground {A B C s : Term TD} (h : Wit ϕ A B C) (σ : Nat → Term TD) :
    (fT A B C s).subst σ = fT A B C (s.subst σ) := by
  obtain ⟨hA, hB, hC⟩ := h.ground
  simp [Term.subst_ground hA, Term.subst_ground hB, Term.subst_ground hC]

theorem BuiltT.mono {T T' : Term TD → Prop} {E E' : Term TD → Term TD → Term TD → Prop}
    (hT : ∀ t, T t → T' t) (hE : ∀ A B C, E A B C → E' A B C) {v : Term TD}
    (hv : BuiltT sig T E v) : BuiltT sig T' E' v := by
  induction hv with
  | base ht => exact .base (hT _ ht)
  | app g ts hg hl _ ih => exact .app g ts hg hl ih
  | f4 hu _ ih => exact .f4 (hE _ _ _ hu) ih

theorem BuiltT.subst {T T' : Term TD → Prop} {Fs : List (DFact TD)} {σ : Nat → Term TD}
    (h : ∀ t, T t → BuiltT sig T' (S4 ϕ Fs) (t.subst σ)) {v : Term TD}
    (hv : BuiltT sig T (S4 ϕ Fs) v) : BuiltT sig T' (S4 ϕ Fs) (v.subst σ) := by
  induction hv with
  | base ht => exact h _ ht
  | app g ts hg hl _ ih =>
    rw [Term.subst_app]
    exact .app g _ hg (by simpa using hl) fun t ht => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht; exact ih u hu
  | f4 hu _ ih =>
    rw [fT_subst_ground hu.wit]; exact .f4 hu ih

theorem BuiltT.sub {T : Term TD → Prop} {Fs : List (DFact TD)} {v w : Term TD}
    (hw : BuiltT sig T (S4 ϕ Fs) w) (h : Sub v w) :
    BuiltT sig T (S4 ϕ Fs) v ∨ (∃ τ, T τ ∧ Sub v τ) ∨ G ϕ v := by
  induction hw with
  | base ht => exact Or.inr (Or.inl ⟨_, ht, h⟩)
  | app g ts hg hl hts ih =>
    rcases h.cases with rfl | ⟨t, ht, hs⟩
    · exact Or.inl (.app g ts hg hl hts)
    · exact ih t ht hs
  | @f4 A B C s hu hs ih =>
    rcases Sub.cases (f := TD.f) (ts := [A, B, C, s]) h with e | ⟨t', ht, hst⟩
    · exact Or.inl (e ▸ .f4 hu hs)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      obtain ⟨D, hD⟩ := hu.wit
      rcases ht with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl (ExtSubtermFrame.sub (hD.arg (by simp)) hst)))
      · exact Or.inr (Or.inr (Or.inl (ExtSubtermFrame.sub (hD.arg (by simp)) hst)))
      · exact Or.inr (Or.inr (Or.inl (ExtSubtermFrame.sub (hD.arg (by simp)) hst)))
      · exact ih hst

/-- A fact with a single side condition `X ▷ x` generates its instances. -/
theorem gen_single {Fs : List (DFact TD)} {f : DFact TD} (hf : f ∈ Fs) {x : Nat}
    (hside : f.side.map Prod.snd = [.var x]) {s : Term TD} (hs : Generated Fs s) :
    Generated Fs (f.t.subst fun v => if v = x then s else .var v) := by
  obtain ⟨X, hX⟩ := side_singleton hside
  obtain ⟨N, hN⟩ := hs
  have hsol : f.Solved := solved_of_snd hside
  have := Gen.fact f hf hsol (fun v => if v = x then s else .var v)
    (fun Y => if Y = X then N else .var Y) Term.idS (fun Y hY => by
      have : Y ≠ X := fun e => hY (X, .var x) (by rw [hX]; simp) e.symm
      simp only [this, ite_false]; exact Gen.var Y)
    (fun p hp => by
      rw [hX] at hp; simp only [List.mem_singleton] at hp; subst hp
      simpa using hN)
  exact ⟨_, this⟩

theorem gen_f4 {Fs : List (DFact TD)} {A B C s : Term TD} (h : S4 ϕ Fs A B C)
    (hs : Generated Fs s) : Generated Fs (fT A B C s) := by
  obtain ⟨f, hf, x, ht, hside, hw⟩ := h
  have := gen_single hf hside hs
  rwa [ht, fT_subst_ground hw, show (Term.var x).subst
    (fun v => if v = x then s else .var v) = s by simp] at this

theorem gen_builtT {kb : KB TD} (hcov : ∀ f ∈ initFacts sig ϕ, Covered kb f)
    {T : Term TD → Prop} (hT : ∀ τ, T τ → Generated kb.facts τ) {v : Term TD}
    (hv : BuiltT sig T (S4 ϕ kb.facts) v) : Generated kb.facts v := by
  induction hv with
  | base ht => exact hT _ ht
  | app f ts hf hl _ ih => exact gen_app hcov hf hl ih
  | f4 hu _ ih => exact gen_f4 hu ih

theorem UInvT.mono {Fs Fs' : List (DFact TD)} (hsub : ∀ f ∈ Fs, f ∈ Fs') {f : DFact TD}
    (h : UInvT sig ϕ Fs f) : UInvT sig ϕ Fs' f := by
  rcases h with ⟨w, hw, hs⟩ | h | h
  · refine Or.inl ⟨w, hw.mono (fun τ hτ => ?_) (fun A B C ⟨g, hg, h⟩ => ⟨g, hsub g hg, h⟩), hs⟩
    rcases hτ with hτ | ⟨a, b⟩
    · exact Or.inl hτ
    · exact Or.inr ⟨a, b.mono hsub⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem not_solved_of_app {f : DFact TD} {g : TD} {ts : List (Term TD)}
    (h : Term.app g ts ∈ f.side.map Prod.snd) : ¬ f.Solved := fun hs => by
  obtain ⟨p, hp, e⟩ := List.mem_map.1 h
  obtain ⟨x, hx⟩ := hs p hp
  rw [hx] at e; cases e

theorem goodT_of_pre {kb : KB TD} (hcov : ∀ f ∈ initFacts sig ϕ, Covered kb f)
    {f₀ : DFact TD}
    (h : ∃ w, BuiltT sig (LeafT ϕ kb.facts (f₀.side.map Prod.snd)) (S4 ϕ kb.facts) w ∧
      Sub f₀.t w) :
    GoodT sig ϕ kb.facts f₀ := by
  refine ⟨fun hs => ?_, fun _ => Or.inl h⟩
  obtain ⟨w, hw, hsub⟩ := h
  have hleaf : ∀ τ, LeafT ϕ kb.facts (f₀.side.map Prod.snd) τ →
      (∃ x, τ = .var x) ∨ (G ϕ τ ∧ Generated kb.facts τ) := by
    rintro τ (hτ | hτ)
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hτ; exact Or.inl (hs p hp)
    · exact Or.inr hτ
  rcases hw.sub hsub with hb | ⟨τ, hτ, hs'⟩ | hG
  · left
    refine gen_builtT hcov (fun τ hτ => ?_) hb
    rcases hleaf τ hτ with ⟨x, rfl⟩ | ⟨_, hg⟩
    · exact ⟨_, .var x⟩
    · exact hg
  · rcases hleaf τ hτ with ⟨x, rfl⟩ | ⟨hg, _⟩
    · left; rw [Sub.atom hs']; exact ⟨_, .var x⟩
    · right; left; exact hg.sub hs'
  · right; left; exact hG

theorem goodT_of_G {Fs : List (DFact TD)} {f₀ : DFact TD} (h : G ϕ f₀.t) :
    GoodT sig ϕ Fs f₀ :=
  ⟨fun _ => Or.inr (Or.inl h), fun _ => Or.inr (Or.inl h)⟩

theorem goodT_of_td {Fs : List (DFact TD)} {f₀ : DFact TD}
    (h : ∃ A B C, f₀.t = tdT A B C ∧ W ϕ f₀ A B C) : GoodT sig ϕ Fs f₀ := by
  refine ⟨fun hs => ?_, fun _ => Or.inr (Or.inr (Or.inl h))⟩
  obtain ⟨A, B, C, ht, hw | ⟨D, hD⟩⟩ := h
  · exact Or.inr (Or.inl (Or.inr ⟨A, B, C, ht, hw⟩))
  · exact absurd hs (not_solved_of_app hD)

theorem goodT_of_f {Fs : List (DFact TD)} {f₀ : DFact TD}
    (h : ∃ A B C x, f₀.t = fT A B C (.var x) ∧ W ϕ f₀ A B C ∧ Iso f₀ x) :
    GoodT sig ϕ Fs f₀ := by
  refine ⟨fun hs => ?_, fun _ => Or.inr (Or.inr (Or.inr h))⟩
  obtain ⟨A, B, C, x, ht, hw | ⟨D, hD⟩, _⟩ := h
  · exact Or.inr (Or.inr ⟨A, B, C, x, ht, hw⟩)
  · exact absurd hs (not_solved_of_app hD)

theorem ground_side_nil {f : DFact TD} (hcan : f.Canon) (hg : f.t.Ground) : f.side = [] := by
  cases hside : f.side with
  | nil => rfl
  | cons p rest =>
    obtain ⟨x, _, hxt⟩ := hcan.2.1 p (by rw [hside]; exact List.mem_cons_self ..)
    exact absurd hxt (Term.ground_noVars hg x)

theorem vars_fT {A B C : Term TD} (hw : Wit ϕ A B C) (x v : Nat) :
    (fT A B C (.var x)).vars v ↔ v = x := by
  obtain ⟨hA, hB, hC⟩ := hw.ground
  simp only [Term.vars, Term.occ_app, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨t, rfl | rfl | rfl | rfl, hv⟩
    · exact absurd hv (Term.ground_noVars hA v)
    · exact absurd hv (Term.ground_noVars hB v)
    · exact absurd hv (Term.ground_noVars hC v)
    · simpa using hv
  · rintro rfl; exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), .here⟩

theorem inv_updateT {ch : RecipeChoice TD} {kb kb' : KB TD} {f₀ : DFact TD}
    (hinv : TInv sig ϕ kb.facts) (hu : Update ch kb f₀ kb') (hwf : kb'.WF)
    (hvk : kb'.VarsOK) (hg : GoodT sig ϕ kb.facts f₀) : TInv sig ϕ kb'.facts := by
  have hle := hu.le
  have mono : ∀ f ∈ kb.facts, ¬ f.Solved → UInvT sig ϕ kb'.facts f := fun f hf hs =>
    (hinv.2 f hf hs).mono hle.1
  cases hu with
  | useful hs hng f' hc =>
    refine ⟨fun f hf hfs => ?_, fun f hf hfs => ?_⟩
    · rcases List.mem_cons.1 hf with rfl | hf
      · have ht : f.t = f₀.t := Star.canon_t hc.1
        have hmem : f ∈ (⟨f :: kb.facts, kb.eqs⟩ : KB TD).facts := List.mem_cons_self ..
        have hcan := hwf.canon f hmem hfs
        rcases (hg.1 hs).resolve_left hng with he | ⟨A, B, C, x, h4, hw⟩
        · exact Or.inl ⟨ground_side_nil hcan (ht ▸ he.ground), ht ▸ he⟩
        · right; right
          rw [h4] at ht
          exact ⟨A, B, C, x, ht, canon_singleton hcan (hwf.distinct f hmem) (hvk f hmem)
            fun v => by rw [ht]; exact vars_fT hw x v, hw⟩
      · exact hinv.1 f hf hfs
    · rcases List.mem_cons.1 hf with rfl | hf
      · exact absurd (Star.canon_solved hc.1 hs) hfs
      · exact mono f hf hfs
  | redundant => exact hinv
  | unsolved hs =>
    refine ⟨fun f hf hfs => ?_, fun f hf hfs => ?_⟩
    · rcases List.mem_cons.1 hf with rfl | hf
      · exact absurd hfs hs
      · exact hinv.1 f hf hfs
    · rcases List.mem_cons.1 hf with rfl | hf
      · exact (hg.2 hs).mono hle.1
      · exact mono f hf hfs

variable (sig ϕ) in
/-- The shape of a solved fact. -/
inductive Shape (Fs : List (DFact TD)) (f : DFact TD) : Prop
  | ground : f.side = [] → G ϕ f.t → Generated Fs f.t → Shape Fs f
  | sym (g : TD) (ys : List Nat) : g ∈ sig.syms → ys.Nodup → ys.length = sig.ar g →
      f.t = .app g (ys.map Term.var) → f.side.map Prod.snd = ys.map Term.var → Shape Fs f
  | t4 (A B C : Term TD) (x : Nat) : f.t = fT A B C (.var x) →
      f.side.map Prod.snd = [.var x] → Wit ϕ A B C → S4 ϕ Fs A B C → Shape Fs f

theorem solved_shapeT {Fs : List (DFact TD)} (hinv : TInv sig ϕ Fs) {f : DFact TD}
    (hf : MemRen f Fs) (hs : f.Solved) : Shape sig ϕ Fs f := by
  obtain ⟨x, hx, β, hβ, rfl⟩ := hf
  have hxs : x.Solved := Side.solved_rename hs
  have hgen : x.side = [] → Generated Fs x.t := fun h1 => ⟨x.R.subst Term.idS, by
    have := Gen.fact x hx hxs Term.idS Term.idS Term.idS (fun X _ => Gen.var X) (by simp [h1])
    simpa only [Term.subst_id] using this⟩
  have hsnd : (x.side.rename β).map Prod.snd =
      (x.side.map Prod.snd).map (Term.subst (Term.ren β)) := by simp [Side.rename]
  rcases hinv.1 x hx hxs with ⟨h1, h2⟩ | ⟨g, hg, hq⟩ | ⟨A, B, C, h3⟩
  · have ht : (x.rename β).t = x.t := Term.subst_ground h2.ground _
    exact .ground (by simp [DFact.rename, Side.rename, h1]) (ht ▸ h2) (ht ▸ hgen h1)
  · obtain ⟨ys, h1, h2, h3, h4⟩ := symProj_equiv (hq.trans (proj_rename hβ x))
    exact .sym g ys hg h1 h2 h3 h4
  · have h3' := h3
    obtain ⟨z, ht, hside, hw⟩ := h3
    refine .t4 A B C (β z) ?_ ?_ hw ⟨x, hx, h3'⟩
    · show x.t.subst (Term.ren β) = _
      rw [ht, fT_subst_ground hw]; simp [Term.ren]
    · show (x.side.rename β).map Prod.snd = _
      rw [hsnd, hside]; simp [Term.ren]

/-- Narrowing a type 4 fact `[f(A, B, C, x) | x]`: at the root with the fourth rule, or inside one
of the ground arguments. -/
theorem narrow_f4 {A B C t₀ : Term TD} {x : Nat} {Cx : Ctx TD}
    (hft : fT A B C (.var x) = Cx.fill t₀) (htv : ∀ y, t₀ ≠ .var y) {l r : Term TD}
    (hlr : (l, r) ∈ Rtd.rules) {σ : Nat → Term TD} (hσ : IsMGU σ l t₀) (hw : Wit ϕ A B C)
    (hxl : ¬ l.vars x) :
    ∃ A' B' C' x', (Cx.fill r).subst σ = fT A' B' C' (.var x') ∧ σ x = .var x' ∧
      Wit ϕ A' B' C' := by
  obtain ⟨hAg, hBg, hCg⟩ := hw.ground
  obtain ⟨D₀, hD₀⟩ := hw
  cases Cx with
  | hole =>
    simp only [Ctx.fill] at hft ⊢
    subst hft
    have e1 := hσ.1
    rw [fT_subst_ground ⟨D₀, hD₀⟩] at e1
    simp only [Rtd, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlr
    rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at e1
    obtain ⟨h3, hB, h2, h4⟩ := e1
    have hB' : fT (σ 0) (σ 1) C A = B := by rw [← hB, h2, h3]
    have hne : ∀ i, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 → x ≠ i := by
      intro i hi e
      subst e
      apply hxl
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [Term.vars, Term.occ_app]
    let θ : Nat → Term TD := fun v => if v = 4 ∨ v = x then .var x else σ v
    have hθi : ∀ i, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 → θ i = σ i := by
      intro i hi
      have h4' : i ≠ 4 := by omega
      have hx' : i ≠ x := fun e => hne i (by omega) e.symm
      simp [θ, h4', hx']
    have hθ : (fT (.var 3) (fT (.var 0) (.var 1) (.var 2) (.var 3)) (.var 2) (.var 4)).subst θ =
        (fT A B C (.var x)).subst θ := by
      rw [fT_subst_ground ⟨D₀, hD₀⟩]
      simp only [Term.subst_app, List.map_cons, List.map_nil, Term.subst_var,
        hθi 0 (by omega), hθi 1 (by omega), hθi 2 (by omega), hθi 3 (by omega)]
      simp [θ, h3, h2, hB']
    obtain ⟨x', hx'⟩ := mgu_var_of_unifier (y := x) hσ hθ (by simp [θ])
    refine ⟨σ 0, σ 1, C, x', by simp [h2, h4, hx'], hx', A, ?_⟩
    rw [hB']; exact hD₀.arg (by simp)
  | app g pre C' post =>
    simp only [Ctx.fill, Term.app.injEq] at hft
    obtain ⟨rfl, hl⟩ := hft
    have hstep : ∀ X : Term TD, X.Ground → X = C'.fill t₀ →
        t₀.Ground ∧ l.subst σ = t₀ ∧ C'.subst σ = C' ∧ σ x = .var x := by
      intro X hX e
      have htg : t₀.Ground := hX.sub ⟨C', e⟩
      exact ⟨htg, hσ.1.trans (Term.subst_ground htg σ), Ctx.subst_ground (e ▸ hX) σ,
        hσ.2.2.1 x hxl (Term.ground_noVars htg x)⟩
    rcases pre with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, pre⟩⟩⟩⟩
    · simp only [List.nil_append, List.cons.injEq] at hl
      obtain ⟨hA0, rfl⟩ := hl
      obtain ⟨_, e, hC', hσx⟩ := hstep A hAg hA0
      refine ⟨C'.fill (r.subst σ), B, C, x, ?_, hσx, D₀, ?_⟩
      · simp [Ctx.fill, Ctx.subst_fill, hC', Term.subst_ground hBg, Term.subst_ground hCg, hσx]
      · have := step_arg (g := TD.f) (pre := []) (post := [B, C, D₀]) (C := C') (σ := σ) hlr
        rw [e, ← hA0] at this
        exact hD₀.step this
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hl
      obtain ⟨rfl, hB0, rfl⟩ := hl
      obtain ⟨_, e, hC', hσx⟩ := hstep B hBg hB0
      refine ⟨A, C'.fill (r.subst σ), C, x, ?_, hσx, D₀, ?_⟩
      · simp [Ctx.fill, Ctx.subst_fill, hC', Term.subst_ground hAg, Term.subst_ground hCg, hσx]
      · have := step_arg (g := TD.f) (pre := [A]) (post := [C, D₀]) (C := C') (σ := σ) hlr
        rw [e, ← hB0] at this
        exact hD₀.step this
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hl
      obtain ⟨rfl, rfl, hC0, rfl⟩ := hl
      obtain ⟨_, e, hC', hσx⟩ := hstep C hCg hC0
      refine ⟨A, B, C'.fill (r.subst σ), x, ?_, hσx, D₀, ?_⟩
      · simp [Ctx.fill, Ctx.subst_fill, hC', Term.subst_ground hAg, Term.subst_ground hBg, hσx]
      · have := step_arg (g := TD.f) (pre := [A, B]) (post := [D₀]) (C := C') (σ := σ) hlr
        rw [e, ← hC0] at this
        exact hD₀.step this
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hl
      exact absurd (Sub.atom (show Sub t₀ (Term.var x) from ⟨C', hl.2.2.2.1⟩)) (htv x)
    · simp at hl

theorem goodT_narrowing {kb : KB TD}
    (hinv : TInv sig ϕ kb.facts) (hcov : ∀ f ∈ initFacts sig ϕ, Covered kb f) {f : DFact TD}
    (hf : MemRen f kb.facts) (hs : f.Solved) {C : Ctx TD} {t : Term TD}
    (hft : f.t = C.fill t) (htv : ∀ x, t ≠ .var x) {l r : Term TD}
    (hlr : (l, r) ∈ Rtd.rules) {σ : Nat → Term TD} (hσ : IsMGU σ l t)
    (hdisj : ∀ x, f.Vars x → ¬ l.vars x) :
    GoodT sig ϕ kb.facts ⟨f.R, (C.fill r).subst σ, f.side.subst σ⟩ := by
  rcases solved_shapeT hinv hf hs with ⟨_, hG, _⟩ | ⟨g, ys, hg, hnd, _, h3, h4⟩ |
    ⟨A, B, C₀, x, h3, h4, hw, _⟩
  · -- type 1: a rewriting step on a ground term
    have hgr : (C.fill t).Ground := hft ▸ hG.ground
    have htg : t.Ground := hgr.sub ⟨C, rfl⟩
    have e : l.subst σ = t := hσ.1.trans (Term.subst_ground htg σ)
    have hstep : Step Rtd f.t ((C.fill r).subst σ) := by
      rw [Ctx.subst_fill, Ctx.subst_ground hgr σ, hft]
      have := Step.mk C l r σ hlr
      rwa [e] at this
    exact goodT_of_G (hG.step hstep)
  · -- type 3: narrowing at the head of `g(x₁, …, xₖ)`
    have hC : C = .hole := by
      cases C with
      | hole => rfl
      | app h pre C' post =>
        rw [h3] at hft
        simp only [Ctx.fill, Term.app.injEq] at hft
        have hm : C'.fill t ∈ ys.map Term.var := by rw [hft.2]; simp
        obtain ⟨y, _, hy⟩ := List.mem_map.1 hm
        exact absurd (Sub.atom (show Sub t (Term.var y) from ⟨C', hy⟩)) (htv y)
    subst hC
    simp only [Ctx.fill] at hft ⊢
    have e1 := hσ.1
    rw [← hft, h3] at e1
    have hS : (f.side.subst σ).map Prod.snd = (ys.map Term.var).map (Term.subst σ) := by
      rw [side_subst_snd, h4]
    have hyl : ∀ y ∈ ys, ¬ l.vars y := fun y hy => hdisj y (Or.inr (Or.inl (by
      rw [h3]; exact Term.occ_app.2 ⟨_, List.mem_map_of_mem hy, .here⟩)))
    have hσ' : IsMGU σ (.app g (ys.map Term.var)) l := by rw [← h3, hft]; exact hσ.symm
    simp only [Rtd, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlr
    rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- `open(td(x, y, z), y) → x`
      apply goodT_of_pre hcov
      rw [Term.subst_app, Term.subst_app] at e1
      obtain ⟨-, e2⟩ := Term.app.inj e1
      refine ⟨(tdT (.var 0) (.var 1) (.var 2)).subst σ, .base (Or.inl ?_),
        (Sub.arg (f := TD.td) (ts := [.var 0, .var 1, .var 2]) (by simp)).subst σ⟩
      show _ ∈ (f.side.subst σ).map Prod.snd
      rw [hS, ← e2]; simp
    · -- `td(x₂, f(x₁, y, z, x₂), z) → td(x₁, y, z)`
      apply goodT_of_td
      rw [Term.subst_app, Term.subst_app] at e1
      obtain ⟨-, e2⟩ := Term.app.inj e1
      refine ⟨σ 0, σ 1, σ 2, by simp, Or.inr ⟨σ 3, ?_⟩⟩
      show _ ∈ (f.side.subst σ).map Prod.snd
      rw [hS, ← e2]; simp
    · -- `open(td(x₁, y, z), f(x₁, y, z, x₂)) → x₂`
      apply goodT_of_pre hcov
      rw [Term.subst_app, Term.subst_app] at e1
      obtain ⟨-, e2⟩ := Term.app.inj e1
      refine ⟨(fT (.var 0) (.var 1) (.var 2) (.var 3)).subst σ, .base (Or.inl ?_),
        (Sub.arg (f := TD.f) (ts := [.var 0, .var 1, .var 2, .var 3]) (by simp)).subst σ⟩
      show _ ∈ (f.side.subst σ).map Prod.snd
      rw [hS, ← e2]; simp
    · -- `f(x₂, f(x₁, y, z, x₂), z, x₃) → f(x₁, y, z, x₃)`
      apply goodT_of_f
      rw [Term.subst_app, Term.subst_app] at e1
      obtain ⟨hgf, e2⟩ := Term.app.inj e1
      subst hgf
      have hl : ys.length = 4 := by
        have := congrArg List.length e2; simp at this; omega
      have hd : ∀ y ∈ ys, ∀ s ∈ [Term.var 3, fT (.var 0) (.var 1) (.var 2) (.var 3), .var 2,
          .var 4], ¬ s.vars y := fun y hy s hs hv => hyl y hy (Term.occ_app.2 ⟨s, hs, hv⟩)
      have hP : ∀ i, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 → i ∉ ys := by
        intro i hi h
        apply hyl i h
        rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [Term.vars, Term.occ_app]
      obtain ⟨θ', hθ'⟩ := mgu_zip_fix hnd (by simp [hl]) hd hσ'
      obtain ⟨z, hz⟩ := var_of_subst_var (hθ' 4 (hP 4 (by omega)))
      have hS' : (f.side.subst σ).map Prod.snd =
          [σ 3, fT (σ 0) (σ 1) (σ 2) (σ 3), σ 2, σ 4] := by
        rw [hS, ← e2]; simp
      have hiso : ∀ i, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 → ¬ (σ i).vars z := fun i hi h =>
        absurd (var_isolated (P := fun v => v ∉ ys) (fun v hv => hθ' v hv)
          (hP 4 (by omega)) (hP i (by omega)) hz h) (by omega)
      refine ⟨σ 0, σ 1, σ 2, z, by simp [hz], Or.inr ⟨σ 3, by rw [hS']; simp⟩,
        by rw [hS', hz]; simp, ?_⟩
      intro s hs hne hv
      rw [hS'] at hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact hiso 3 (by omega) hv
      · simp only [Term.vars, Term.occ_app, List.mem_cons, List.not_mem_nil, or_false] at hv
        obtain ⟨u, rfl | rfl | rfl | rfl, hu⟩ := hv
        · exact hiso 0 (by omega) hu
        · exact hiso 1 (by omega) hu
        · exact hiso 2 (by omega) hu
        · exact hiso 3 (by omega) hu
      · exact hiso 2 (by omega) hv
      · exact hne hz
  · -- type 4
    have hxl : ¬ l.vars x := hdisj x (Or.inr (Or.inl (by
      rw [h3]; exact Term.occ_app.2 ⟨_, by simp, .here⟩)))
    obtain ⟨A', B', C', x', he, hσx, hw'⟩ := narrow_f4 (h3 ▸ hft) htv hlr hσ hw hxl
    refine ⟨fun _ => Or.inr (Or.inr ⟨A', B', C', x', he, hw'⟩), fun hns => absurd ?_ hns⟩
    exact solved_of_snd (x := x') (by rw [side_subst_snd, h4]; simp [hσx])

theorem rename_snd (f : DFact TD) (α : Nat → Nat) :
    (f.rename α).side.map Prod.snd = (f.side.map Prod.snd).map (Term.subst (Term.ren α)) := by
  simp [DFact.rename, Side.rename]

theorem W.rename {f : DFact TD} {A B C : Term TD} (h : W ϕ f A B C) (α : Nat → Nat) :
    W ϕ (f.rename α) (A.subst (Term.ren α)) (B.subst (Term.ren α)) (C.subst (Term.ren α)) := by
  rcases h with hw | ⟨D, hD⟩
  · obtain ⟨hA, hB, hC⟩ := hw.ground
    rw [Term.subst_ground hA, Term.subst_ground hB, Term.subst_ground hC]; exact Or.inl hw
  · refine Or.inr ⟨D.subst (Term.ren α), ?_⟩
    rw [rename_snd]
    have := List.mem_map_of_mem (f := Term.subst (Term.ren α)) hD
    simpa using this

theorem Iso.rename {f : DFact TD} {x : Nat} (h : Iso f x) {α : Nat → Nat} (hα : Bijective α) :
    Iso (f.rename α) (α x) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun s hs hne hv => ?_⟩
  · rw [rename_snd]
    have := List.mem_map_of_mem (f := Term.subst (Term.ren α)) h1
    simpa [Term.ren] using this
  · rw [rename_snd] at hs
    obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.1 hs
    obtain ⟨v, hv0, hvx⟩ := Term.vars_subst.1 hv
    simp only [Term.ren, Term.vars, Term.occ_atom, Atom.var.injEq] at hvx
    have e : v = x := hα.injective hvx.symm
    subst e
    by_cases hs0 : s₀ = .var v
    · subst hs0; exact hne (by simp [Term.ren])
    · exact h2 s₀ hs₀ hs0 hv0

theorem mem_side_split {pre post : Side TD} {X : Nat} {u s : Term TD}
    (h : s ∈ (pre ++ (X, u) :: post).map Prod.snd) : s = u ∨ s ∈ (pre ++ post).map Prod.snd := by
  simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at h ⊢
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

theorem goodT_fSolving (hsig : TD.td ∈ sig.syms ∧ sig.ar TD.td = 3) {kb : KB TD}
    (hinv : TInv sig ϕ kb.facts) (hcov : ∀ f ∈ initFacts sig ϕ, Covered kb f)
    {f₁ f₂ : DFact TD} (h₁ : MemRen f₁ kb.facts) (h₂ : MemRen f₂ kb.facts)
    (hs₂ : f₂.Solved) {pre post : Side TD} {X : Nat} {u : Term TD}
    (hside : f₁.side = pre ++ (X, u) :: post) (huv : ∀ x, u ≠ .var x)
    {σ : Nat → Term TD} (hσ : IsMGU σ f₂.t u) (hdisj : ∀ x, f₁.Vars x → ¬ f₂.Vars x) :
    GoodT sig ϕ kb.facts ⟨f₁.R.subst (Term.upd Term.idS X f₂.R), f₁.t.subst σ,
      Side.subst σ (pre ++ post) ++ f₂.side.subst σ⟩ := by
  have hS₀ : ∀ τ, τ ∈ (pre ++ post).map Prod.snd → τ.subst σ ∈
      (Side.subst σ (pre ++ post) ++ f₂.side.subst σ).map Prod.snd := fun τ hτ => by
    rw [List.map_append, side_subst_snd]
    exact List.mem_append_left _ (List.mem_map_of_mem hτ)
  have hS₂ : ∀ τ, τ ∈ f₂.side.map Prod.snd → τ.subst σ ∈
      (Side.subst σ (pre ++ post) ++ f₂.side.subst σ).map Prod.snd := fun τ hτ => by
    rw [List.map_append, side_subst_snd, side_subst_snd]
    exact List.mem_append_right _ (List.mem_map_of_mem hτ)
  have hsh := solved_shapeT hinv h₂ hs₂
  -- solving `u = f(A, B, C, D)`
  have hsolve : ∀ A B C D, u = fT A B C D →
      Wit ϕ (A.subst σ) (B.subst σ) (C.subst σ) ∨
      ∃ g ∈ sig.syms, sig.ar g = 4 ∧ A.subst σ ∈ (Side.subst σ (pre ++ post) ++ f₂.side.subst σ).map Prod.snd ∧
        B.subst σ ∈ (Side.subst σ (pre ++ post) ++ f₂.side.subst σ).map Prod.snd ∧
        C.subst σ ∈ (Side.subst σ (pre ++ post) ++ f₂.side.subst σ).map Prod.snd ∧
        D.subst σ ∈ (Side.subst σ (pre ++ post) ++ f₂.side.subst σ).map Prod.snd ∧ g = TD.f := by
    intro A B C D hu
    have e := hσ.1
    rw [hu] at e
    rcases hsh with ⟨_, hG, _⟩ | ⟨g, ys, hg, _, hl, h3, h4⟩ | ⟨A', B', C', x', h3, _, hw, _⟩
    · left
      rw [Term.subst_ground hG.ground] at e
      rcases hG with hG | ⟨_, _, _, e', _⟩
      · exact ⟨D.subst σ, by rw [e] at hG; simpa using hG⟩
      · rw [e'] at e; simp at e
    · right
      rw [h3, Term.subst_app, Term.subst_app] at e
      obtain ⟨rfl, e2⟩ := Term.app.inj e
      have hl4 : ys.length = 4 := by have := congrArg List.length e2; simp at this; omega
      have hm : ∀ τ, τ ∈ [A, B, C, D].map (Term.subst σ) → τ ∈
          (Side.subst σ (pre ++ post) ++ f₂.side.subst σ).map Prod.snd := fun τ hτ => by
        rw [← e2] at hτ
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hτ
        exact hS₂ v (by rw [h4]; exact hv)
      exact ⟨TD.f, hg, by omega, hm _ (by simp), hm _ (by simp), hm _ (by simp), hm _ (by simp),
        rfl⟩
    · left
      rw [h3, fT_subst_ground hw] at e
      simp only [Term.subst_app, List.map_cons, List.map_nil, Term.app.injEq, List.cons.injEq,
        true_and, and_true] at e
      obtain ⟨e1, e2, e3, _⟩ := e
      rw [← e1, ← e2, ← e3]; exact hw
  obtain ⟨x, hx, α, hα, rfl⟩ := h₁
  have hxs : ¬ x.Solved := fun h => by
    obtain ⟨y, hy⟩ := Side.solved_rename' h α (X, u) (by
      rw [show (x.rename α).side = x.side.rename α from rfl] at hside; rw [hside]; simp)
    exact huv y hy
  rcases hinv.2 x hx hxs with ⟨w, hw, hsub⟩ | he | ⟨A, B, C, ht, hW⟩ | ⟨A, B, C, z, ht, hW, hI⟩
  · apply goodT_of_pre hcov
    let θ : Nat → Term TD := Term.comp (Term.ren α) σ
    have key : ∀ v : Term TD, (v.subst (Term.ren α)).subst σ = v.subst θ :=
      fun v => Term.subst_subst _ _ v
    refine ⟨w.subst θ, hw.subst (fun τ hτ => ?_), ?_⟩
    · rcases hτ with hτ | hgl
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hτ
        have hp' : (α p.1, p.2.subst (Term.ren α)) ∈ pre ++ (X, u) :: post := by
          rw [← hside]
          exact List.mem_map_of_mem (f := fun p => (α p.1, p.2.subst (Term.ren α))) hp
        rw [← key]
        have hcases : (α p.1, p.2.subst (Term.ren α)) = (X, u) ∨
            (α p.1, p.2.subst (Term.ren α)) ∈ pre ++ post := by
          simp only [List.mem_append, List.mem_cons] at hp' ⊢
          rcases hp' with h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        rcases hcases with hq | hq
        · simp only [Prod.mk.injEq] at hq
          rw [hq.2, ← hσ.1]
          rcases hsh with ⟨_, hG, hgen⟩ | ⟨g, ys, hg, _, hl, h3, h4⟩ |
            ⟨A', B', C', x', h3, h4, hw', hS4⟩
          · rw [Term.subst_ground hG.ground]; exact .base (Or.inr ⟨hG, hgen⟩)
          · rw [h3, Term.subst_app]
            refine .app g _ hg (by simp [hl]) fun t ht => .base (Or.inl ?_)
            obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ht
            exact hS₂ v (by rw [h4]; exact hv)
          · rw [h3, fT_subst_ground hw']
            exact .f4 hS4 (.base (Or.inl (by
              have := hS₂ (.var x') (by rw [h4]; simp); simpa using this)))
        · exact .base (Or.inl (hS₀ _ (List.mem_map_of_mem (f := Prod.snd) hq)))
      · rw [Term.subst_ground hgl.1.ground]; exact .base (Or.inr hgl)
    · rw [show (x.rename α).t = x.t.subst (Term.ren α) from rfl, key]
      exact hsub.subst θ
  · apply goodT_of_G
    show G ϕ ((x.t.subst (Term.ren α)).subst σ)
    rw [Term.subst_ground he.ground, Term.subst_ground he.ground]; exact he
  · -- `td(A, B, C)`
    have ht' : (x.rename α).t = tdT (A.subst (Term.ren α)) (B.subst (Term.ren α))
        (C.subst (Term.ren α)) := by show x.t.subst _ = _; rw [ht]; simp
    have hW' := hW.rename α
    generalize x.rename α = f₁ at *
    generalize A.subst (Term.ren α) = A at *
    generalize B.subst (Term.ren α) = B at *
    generalize C.subst (Term.ren α) = C at *
    have hres : f₁.t.subst σ = tdT (A.subst σ) (B.subst σ) (C.subst σ) := by rw [ht']; simp
    rcases hW' with hw | ⟨D, hD⟩
    · obtain ⟨hA, hB, hC⟩ := hw.ground
      apply goodT_of_G
      show G ϕ (f₁.t.subst σ)
      rw [hres, Term.subst_ground hA, Term.subst_ground hB, Term.subst_ground hC]
      exact Or.inr ⟨A, B, C, rfl, hw⟩
    · rw [hside] at hD
      rcases mem_side_split hD with hu | hD
      · rcases hsolve A B C D hu.symm with hw | ⟨g, hg, _, hA, hB, hC, _, _⟩
        · apply goodT_of_G
          exact Or.inr ⟨_, _, _, hres, hw⟩
        · apply goodT_of_pre hcov
          refine ⟨_, .app TD.td [A.subst σ, B.subst σ, C.subst σ] hsig.1 (by simp [hsig.2])
            fun t ht => .base (Or.inl ?_), by rw [hres]; exact Sub.refl _⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl
          · exact hA
          · exact hB
          · exact hC
      · apply goodT_of_td
        refine ⟨_, _, _, hres, Or.inr ⟨D.subst σ, ?_⟩⟩
        have := hS₀ _ hD; simpa using this
  · -- `f(A, B, C, z)`
    have ht' : (x.rename α).t = fT (A.subst (Term.ren α)) (B.subst (Term.ren α))
        (C.subst (Term.ren α)) (.var (α z)) := by
      show x.t.subst _ = _; rw [ht]; simp [Term.ren]
    have hW' := hW.rename α
    have hI' := hI.rename hα
    generalize x.rename α = f₁ at *
    generalize A.subst (Term.ren α) = A at *
    generalize B.subst (Term.ren α) = B at *
    generalize C.subst (Term.ren α) = C at *
    generalize α z = z at *
    have hz₁ : f₁.Vars z := Or.inr (Or.inl (by rw [ht']; exact Term.occ_app.2 ⟨_, by simp, .here⟩))
    have hz₂ : ¬ f₂.t.vars z := fun h => hdisj z hz₁ (Or.inr (Or.inl h))
    have hzu : ¬ u.vars z := hI'.2 u (by rw [hside]; simp) (huv z)
    have hσz : σ z = .var z := hσ.2.2.1 z hz₂ hzu
    have hres : f₁.t.subst σ = fT (A.subst σ) (B.subst σ) (C.subst σ) (.var z) := by
      rw [ht']; simp [hσz]
    have hI'' : Iso ⟨f₁.R.subst (Term.upd Term.idS X f₂.R), f₁.t.subst σ,
        Side.subst σ (pre ++ post) ++ f₂.side.subst σ⟩ z := by
      refine ⟨?_, fun s hs hne hv => ?_⟩
      · have h1 := hI'.1
        rw [hside] at h1
        rcases mem_side_split h1 with h | h
        · exact absurd h.symm (huv z)
        · have := hS₀ _ h; simpa [hσz] using this
      · show False
        rw [List.map_append, side_subst_snd, side_subst_snd, List.mem_append] at hs
        rcases hs with hs | hs
        · obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.1 hs
          obtain ⟨v, hv0, hvz⟩ := Term.vars_subst.1 hv
          have e : v = z := mgu_noVar hσ hz₂ hzu hvz
          subst e
          have hs₀' : s₀ ∈ f₁.side.map Prod.snd := by
            rw [hside]
            simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hs₀ ⊢
            rcases hs₀ with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
          by_cases h0 : s₀ = .var v
          · subst h0; exact hne (by simp [hσz])
          · exact hI'.2 s₀ hs₀' h0 hv0
        · obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.1 hs
          obtain ⟨v, hv0, hvz⟩ := Term.vars_subst.1 hv
          have e : v = z := mgu_noVar hσ hz₂ hzu hvz
          subst e
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hs₀
          exact hdisj v hz₁ (Or.inr (Or.inr ⟨p, hp, Or.inr hv0⟩))
    rcases hW' with hw | ⟨D, hD⟩
    · obtain ⟨hA, hB, hC⟩ := hw.ground
      apply goodT_of_f
      refine ⟨A, B, C, z, ?_, Or.inl hw, hI''⟩
      show f₁.t.subst σ = _
      rw [hres, Term.subst_ground hA, Term.subst_ground hB, Term.subst_ground hC]
    · rw [hside] at hD
      rcases mem_side_split hD with hu | hD
      · rcases hsolve A B C D hu.symm with hw | ⟨g, hg, hg4, hA, hB, hC, _, rfl⟩
        · exact goodT_of_f ⟨_, _, _, z, hres, Or.inl hw, hI''⟩
        · apply goodT_of_pre hcov
          refine ⟨_, .app TD.f [A.subst σ, B.subst σ, C.subst σ, .var z] hg (by simp [hg4])
            fun t ht => .base (Or.inl ?_), by rw [hres]; exact Sub.refl _⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl
          · exact hA
          · exact hB
          · exact hC
          · exact hI''.1
      · apply goodT_of_f
        refine ⟨_, _, _, z, hres, Or.inr ⟨D.subst σ, ?_⟩, hI''⟩
        have := hS₀ _ hD; simpa using this

theorem BuiltT.of_built {T : Term TD → Prop} {E : Term TD → Term TD → Term TD → Prop}
    {v : Term TD} (h : Built sig T v) : BuiltT sig T E v := by
  induction h with
  | base ht => exact .base ht
  | app g ts hg hl _ ih => exact .app g ts hg hl ih

theorem inv_initT {ch : RecipeChoice TD} {kb₀ : KB TD} (hinit : Init ch sig ϕ kb₀) :
    TInv sig ϕ kb₀.facts := by
  have h := inv_init (R := Rtd) hinit
  refine ⟨fun f hf hs => ?_, fun f hf hs => ?_⟩
  · rcases h.1 f hf hs with ⟨h1, h2⟩ | h
    · exact Or.inl ⟨h1, Or.inl h2⟩
    · exact Or.inr (Or.inl h)
  · obtain ⟨w, hw, hsub⟩ := h.2 f hf hs
    refine Or.inl ⟨w, BuiltT.of_built (Built.mono (fun τ hτ => ?_) hw), hsub⟩
    rcases hτ with hτ | ⟨he, hg⟩
    · exact Or.inl hτ
    · exact Or.inr ⟨Or.inl he, hg⟩

theorem inv_reachT (hsig : TD.td ∈ sig.syms ∧ sig.ar TD.td = 3)
    {ch : RecipeChoice TD} {kb₀ kb : KB TD} (hinit : Init ch sig ϕ kb₀)
    (hsat : SatStar Rtd ch kb₀ kb) : TInv sig ϕ kb.facts := by
  induction hsat with
  | refl => exact inv_initT hinit
  | tail a hs ih =>
    have hwf := reachable_wf hinit (.tail a hs)
    have hvk := reachable_varsOK hinit (.tail a hs)
    have hcov := reachable_covered hinit a
    cases hs with
    | narrowing f hf hs C t hft htv l r hlr σ hσ hd hu =>
      exact inv_updateT ih hu hwf hvk (goodT_narrowing ih hcov hf hs hft htv hlr hσ hd)
    | fSolving f₁ f₂ h₁ h₂ hs₂ pre post X u hside _ huv σ hσ hd hu =>
      exact inv_updateT ih hu hwf hvk (goodT_fSolving hsig ih hcov h₁ h₂ hs₂ hside huv hσ hd)
    | unifying => exact ih
    | eSolving => exact ih

/-- Solving `X ▷ t₁` with a type 4 fact `[f(A, B, C, x') | x']` decreases the measure. -/
theorem measure_type4 {pre post : Side TD} {X : Nat} {t₁ : Term TD} {σ : Nat → Term TD}
    {A B C : Term TD} {x' : Nat} (hw : Wit ϕ A B C)
    (hdisj : ¬ listVars (t₁ :: (pre ++ post).map Prod.snd) x')
    (hσ : IsMGU σ (fT A B C (.var x')) t₁) (ht : ∀ x, t₁ ≠ .var x) {Δ₂ : Side TD}
    (hΔ₂ : Δ₂.map Prod.snd = [.var x']) :
    LexLt (sideMeasure (Side.subst σ (pre ++ post) ++ Δ₂.subst σ))
      (sideMeasure (pre ++ (X, t₁) :: post)) := by
  obtain ⟨hA, hB, hC⟩ := hw.ground
  obtain ⟨u₁, u₂, u₃, u₄, rfl⟩ : ∃ u₁ u₂ u₃ u₄, t₁ = fT u₁ u₂ u₃ u₄ := by
    have h1 := hσ.1
    cases t₁ with
    | atom q => cases q with
      | var x => exact absurd rfl (ht x)
      | name n => simp at h1
      | param w => simp at h1
    | app h ts =>
      simp only [Term.subst_app, Term.app.injEq] at h1
      obtain ⟨rfl, h2⟩ := h1
      rcases ts with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, ts⟩⟩⟩⟩⟩ <;> simp at h2
      exact ⟨a, b, c, d, rfl⟩
  have nA := Term.ground_noVars hA
  have nB := Term.ground_noVars hB
  have nC := Term.ground_noVars hC
  have hgu : (tdT A B C).Ground := by
    intro q hq
    simp only [Term.occ_app, List.mem_cons, List.not_mem_nil, or_false] at hq
    obtain ⟨t, rfl | rfl | rfl, hq⟩ := hq
    · exact hA q hq
    · exact hB q hq
    · exact hC q hq
  have hσ' : IsMGU σ (.app TD.open [.var x', tdT A B C]) (.app TD.open [u₄, tdT u₁ u₂ u₃]) := by
    refine hσ.congr (fun θ => ?_) (fun z => ?_)
    · simp only [Term.subst_app, List.map_cons, List.map_nil, Term.app.injEq, List.cons.injEq,
        true_and, and_true]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h4, h1, h2, h3⟩
      · rintro ⟨h4, h1, h2, h3⟩; exact ⟨h1, h2, h3, h4⟩
    · simp only [tdT, fT, Term.vars, Term.occ_app, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (⟨t, rfl | rfl | rfl | rfl, h⟩ | ⟨t, rfl | rfl | rfl | rfl, h⟩)
        · exact absurd h (nA z)
        · exact absurd h (nB z)
        · exact absurd h (nC z)
        · exact Or.inl ⟨_, Or.inl rfl, h⟩
        · exact Or.inr ⟨_, Or.inr rfl, Term.occ_app.2 ⟨_, by simp, h⟩⟩
        · exact Or.inr ⟨_, Or.inr rfl, Term.occ_app.2 ⟨_, by simp, h⟩⟩
        · exact Or.inr ⟨_, Or.inr rfl, Term.occ_app.2 ⟨_, by simp, h⟩⟩
        · exact Or.inr ⟨_, Or.inl rfl, h⟩
      · rintro (⟨t, rfl | rfl, h⟩ | ⟨t, rfl | rfl, h⟩)
        · exact Or.inl ⟨_, Or.inr (Or.inr (Or.inr rfl)), h⟩
        · obtain ⟨t', ht', h'⟩ := Term.occ_app.1 h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
          rcases ht' with rfl | rfl | rfl
          · exact absurd h' (nA z)
          · exact absurd h' (nB z)
          · exact absurd h' (nC z)
        · exact Or.inr ⟨_, Or.inr (Or.inr (Or.inr rfl)), h⟩
        · obtain ⟨t', ht', h'⟩ := Term.occ_app.1 h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
          rcases ht' with rfl | rfl | rfl
          · exact Or.inr ⟨_, Or.inl rfl, h'⟩
          · exact Or.inr ⟨_, Or.inr (Or.inl rfl), h'⟩
          · exact Or.inr ⟨_, Or.inr (Or.inr (Or.inl rfl)), h'⟩
  refine measure_type3g hgu hdisj hσ' (fun z h => ?_) (by simp [Term.size]; omega) hΔ₂
  simp only [tdT, fT, Term.vars, Term.occ_app, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  obtain ⟨t, rfl | rfl, h⟩ := h
  · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), h⟩
  · obtain ⟨t', ht', h'⟩ := Term.occ_app.1 h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
    rcases ht' with rfl | rfl | rfl
    · exact ⟨_, Or.inl rfl, h'⟩
    · exact ⟨_, Or.inr (Or.inl rfl), h'⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), h'⟩

/-- Solving a side condition with a solved fact decreases the measure. -/
theorem measure_solveT {Fs : List (DFact TD)} (hinv : TInv sig ϕ Fs) {f : DFact TD}
    (hf : MemRen f Fs) (hs : f.Solved) {pre post : Side TD} {X : Nat} {u : Term TD}
    {σ : Nat → Term TD} (hσ : IsMGU σ f.t u) (hu : ∀ x, u ≠ .var x)
    (hdisj : ∀ y, f.Vars y → ¬ listVars (u :: (pre ++ post).map Prod.snd) y) :
    LexLt (sideMeasure (Side.subst σ (pre ++ post) ++ f.side.subst σ))
      (sideMeasure (pre ++ (X, u) :: post)) := by
  rcases solved_shapeT hinv hf hs with ⟨h1, h2, _⟩ | ⟨g, ys, _, hnd, _, h3, h4⟩ |
    ⟨A, B, C, x', h3, h4, hw, _⟩
  · rw [h1]
    simpa [Side.subst] using measure_type1 (pre := pre) (post := post) (X := X) h2.ground hσ hu
  · rw [h3] at hσ
    refine measure_type2 hnd (fun y hy => hdisj y (Or.inr (Or.inl ?_))) hσ hu h4
    rw [h3]; exact Term.occ_app.2 ⟨_, List.mem_map_of_mem hy, .here⟩
  · rw [h3] at hσ
    refine measure_type4 hw (hdisj x' (Or.inr (Or.inl ?_))) hσ hu h4
    rw [h3]; exact Term.occ_app.2 ⟨_, by simp, .here⟩

def tdOf : Term TD → List (Proj TD)
  | .app .f [a, b, c, _] => [⟨tdT a b c, []⟩]
  | _ => []

def f4Of : Term TD → List (Proj TD)
  | .app .f [a, b, c, _] => [⟨fT a b c (.var 0), [.var 0]⟩]
  | _ => []

/-- `Q(ϕ)` for `E_td`: the projections of the solved facts. -/
noncomputable def QTd (sig : Signature TD) (ϕ : Frame TD) : List (Proj TD) :=
  let L := Classical.choose (extSubtermFrame_finite Rtd_terminating ϕ)
  L.map (fun t => ⟨t, []⟩) ++ L.flatMap tdOf ++ sig.syms.map (fun g => symProj g (sig.ar g)) ++
    L.flatMap f4Of

end CK.TDT

namespace CK.Examples

open CK.TDT

/-- **Section 5.2.3** (Lemma 12 and Proposition 3): the saturation terminates for trapdoor
commitment (assuming, as the paper does, that `td` is in the signature). -/
theorem td_terminates (sig : Signature TD) (ch : RecipeChoice TD) (huni : Uniform ch)
    (hsig : TD.td ∈ sig.syms ∧ sig.ar TD.td = 3) :
    SatTerminates Rtd ch sig := by
  have hL : ∀ ϕ : Frame TD, ∀ v, ExtSubtermFrame Rtd ϕ v →
      v ∈ Classical.choose (extSubtermFrame_finite Rtd_terminating ϕ) := fun ϕ =>
    Classical.choose_spec (extSubtermFrame_finite Rtd_terminating ϕ)
  refine proposition3 Rtd ch sig huni (fun ϕ => QTd sig ϕ) (fun f => sideMeasure f.side)
    (fun e => sideMeasure e.side) LexLt LexLt lexLt_wf lexLt_wf
    (fun f π hπ => sideMeasure_rename hπ f.side) (fun e π hπ => sideMeasure_rename hπ e.side)
    ?_ ?_ ?_
  · intro ϕ kb₀ kb hinit hsat f hf hs
    have hmem : ∀ q, q ∈ QTd sig ϕ → ∃ q' ∈ QTd sig ϕ, Proj.Equiv q' q :=
      fun q hq => ⟨q, hq, Proj.Equiv.refl _⟩
    rcases (inv_reachT hsig hinit hsat).1 f hf hs with ⟨h1, h2⟩ | ⟨g, hg, hq⟩ |
      ⟨A, B, C, x, ht, hside, D, hD⟩
    · have : f.proj = ⟨f.t, []⟩ := by simp [DFact.proj, h1]
      rw [this]
      rcases h2 with h2 | ⟨A, B, C, ht, D, hD⟩
      · exact hmem _ (by simp only [QTd, List.mem_append]; exact Or.inl (Or.inl (Or.inl
          (List.mem_map_of_mem (hL ϕ _ h2)))))
      · rw [ht]
        exact hmem _ (by
          simp only [QTd, List.mem_append]
          exact Or.inl (Or.inl (Or.inr (List.mem_flatMap.2 ⟨_, hL ϕ _ hD, by simp [tdOf]⟩))))
    · exact ⟨_, by simp only [QTd, List.mem_append]; exact Or.inl (Or.inr
        (List.mem_map_of_mem hg)), hq⟩
    · obtain ⟨hA, hB, hC⟩ := (show Wit ϕ A B C from ⟨D, hD⟩).ground
      refine ⟨⟨fT A B C (.var 0), [.var 0]⟩, by
        simp only [QTd, List.mem_append]
        exact Or.inr (List.mem_flatMap.2 ⟨_, hL ϕ _ hD, by simp [f4Of]⟩),
        swap 0 x, swap_bij 0 x, ?_⟩
      have : f.proj = ⟨fT A B C (.var x), [.var x]⟩ := by simp [DFact.proj, ht, hside]
      rw [this]
      simp [Term.subst_ground hA, Term.subst_ground hB, Term.subst_ground hC, Term.ren, swap]
  · intro ϕ kb₀ kb hinit hsat f₁ f₀ hi
    obtain ⟨f₂, pre, post, X, u, σ, _, h₂, hs₂, hside, _, hu, hσ, hd, rfl⟩ := hi
    show LexLt (sideMeasure _) (sideMeasure f₁.side)
    rw [hside]
    exact measure_solveT (inv_reachT hsig hinit hsat) h₂ hs₂ hσ hu fun y hy hl =>
      hd y (by
        obtain ⟨p, hp, h⟩ := side_vars_of_listVars hside hl
        exact Or.inr (Or.inr ⟨p, hp, Or.inr h⟩)) hy
  · intro ϕ kb₀ kb hinit hsat e₁ e₀ hi
    obtain ⟨f, pre, post, Y, s, σ, _, hf, hs, hside, _, hsv, hσ, hd, rfl⟩ := hi
    show LexLt (sideMeasure _) (sideMeasure e₁.side)
    rw [hside]
    exact measure_solveT (inv_reachT hsig hinit hsat) hf hs hσ.symm hsv fun y hy hl =>
      hd y (by
        obtain ⟨p, hp, h⟩ := side_vars_of_listVars hside hl
        exact Or.inr (Or.inr ⟨p, hp, Or.inr h⟩)) hy

end CK.Examples
