import ComputingKnowledge.TDTermination

/-!
# Section 5.2.5 — Termination for addition (Lemma 14, Appendix B.5)

`R_add`: `plus(x, s(y)) → plus(s(x), y)`, `plus(x, 0) → x`, `pred(s(x)) → x`.

`R_add` terminates by a weight that counts the second argument of `plus` twice.  The solved
facts are of the paper's types 1–3: `[t | ∅]`, `[g(x₁, …, xₖ) | x₁, …, xₖ]` and
`[plus(sⁿ(x), t) | x]` with `sⁿ(t) ∈ st_{R_E}(ϕ)`.  An unsolved fact is in a public context
over its side terms (which may also use `plus(sⁿ(·), t)` once the type 3 fact exists), or its
term is an extended subterm of `ϕ`, or its term is `plus(sⁿ(x), B)`, where `x` is a side term
occurring in no other side term and either `sⁿ(B) ∈ st_{R_E}(ϕ)`, or `n = 1` and `s(B)` is a
side term.  As in the paper's proof, we also show that every side term of a deduction or an
equational fact is ground or of the form `sᵏ(x)`: this is what makes the measure decrease when
a side condition is solved with a type 3 fact.

As in the paper, the signature contains `s` (arity 1) and `plus` (arity 2).
-/

namespace CK.AddT

open CK

abbrev plusT (a b : Term Add) : Term Add := .app .plus [a, b]
abbrev sT (a : Term Add) : Term Add := .app .s [a]

def iterS : Nat → Term Add → Term Add
  | 0, t => t
  | n + 1, t => sT (iterS n t)

@[simp] theorem iterS_zero (t : Term Add) : iterS 0 t = t := rfl
@[simp] theorem iterS_succ (n : Nat) (t : Term Add) : iterS (n + 1) t = sT (iterS n t) := rfl

theorem iterS_succ' (n : Nat) (t : Term Add) : iterS (n + 1) t = iterS n (sT t) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterS_succ, ih, iterS_succ]

theorem iterS_add (n m : Nat) (t : Term Add) : iterS n (iterS m t) = iterS (n + m) t := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterS_succ, ih, show n + 1 + m = (n + m) + 1 by omega, iterS_succ]

theorem iterS_subst (n : Nat) (t : Term Add) (σ : Nat → Term Add) :
    (iterS n t).subst σ = iterS n (t.subst σ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

theorem iterS_inj {n : Nat} {a b : Term Add} (h : iterS n a = iterS n b) : a = b := by
  induction n with
  | zero => exact h
  | succ n ih => simp at h; exact ih h

theorem iterS_cancel : ∀ {n m : Nat} {a b : Term Add}, iterS n a = iterS m b → m ≤ n →
    b = iterS (n - m) a
  | n, 0, a, b, h, _ => by simpa using h.symm
  | 0, m + 1, a, b, _, h => by omega
  | n + 1, m + 1, a, b, h, hle => by
    simp only [iterS_succ, Term.app.injEq, List.cons.injEq, and_true, true_and] at h
    rw [iterS_cancel h (by omega), show n + 1 - (m + 1) = n - m by omega]

theorem vars_iterS {n : Nat} {a : Term Add} {v : Nat} : (iterS n a).vars v ↔ a.vars v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterS_succ, ← ih]
    simp only [Term.vars, Term.occ_app, List.mem_singleton, exists_eq_left]

theorem size_iterS (n : Nat) (a : Term Add) : (iterS n a).size = n + a.size := by
  induction n with
  | zero => simp
  | succ n ih => simp [Term.size, ih]; omega

theorem ground_iterS {n : Nat} {a : Term Add} (h : a.Ground) : (iterS n a).Ground := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro q hq
    simp only [iterS_succ, Term.occ_app, List.mem_singleton, exists_eq_left] at hq
    exact ih q hq

theorem sub_iterS {n : Nat} {a : Term Add} : Sub a (iterS n a) := by
  induction n with
  | zero => exact Sub.refl _
  | succ n ih => exact ih.trans (Sub.arg (f := Add.s) (by simp))

theorem sub_iterS_var {n : Nat} {x : Nat} {t : Term Add} (h : Sub t (iterS n (.var x))) :
    ∃ k, t = iterS k (.var x) := by
  induction n with
  | zero => exact ⟨0, Sub.atom h⟩
  | succ n ih =>
    rcases Sub.cases (f := Add.s) (ts := [iterS n (.var x)]) h with e | ⟨u, hu, hs⟩
    · exact ⟨n + 1, e⟩
    · simp only [List.mem_singleton] at hu; subst hu; exact ih hs

/-- A term is ground or of the form `sᵏ(x)`. -/
def OkTerm (t : Term Add) : Prop := t.Ground ∨ ∃ k y, t = iterS k (.var y)

theorem OkTerm.var (y : Nat) : OkTerm (.var y) := Or.inr ⟨0, y, rfl⟩

theorem OkTerm.rename {t : Term Add} (h : OkTerm t) (α : Nat → Nat) :
    OkTerm (t.subst (Term.ren α)) := by
  rcases h with h | ⟨k, y, rfl⟩
  · rw [Term.subst_ground h]; exact Or.inl h
  · exact Or.inr ⟨k, α y, by rw [iterS_subst]; simp [Term.ren]⟩

/-! ### `R_add` terminates -/

/-- The weight: `|plus(a, b)| = 1 + |a| + 2|b|`, `|g(t₁, …, tₖ)| = 1 + Σ|tᵢ|` otherwise. -/
def wt : Term Add → Nat
  | .atom _ => 1
  | .app g ts => 1 + (ts.map wt).sum + (if g = .plus then (ts.map wt).getLastD 0 else 0)

theorem getLastD_mono : ∀ (pre : List Nat) (d : Nat) {a b : Nat} (post : List Nat), b ≤ a →
    (pre ++ b :: post).getLastD d ≤ (pre ++ a :: post).getLastD d
  | [], d, a, b, [], h => by simpa using h
  | [], d, a, b, c :: post, h => by simp [List.getLastD_cons]
  | p :: pre, d, a, b, post, h => by
    simp only [List.cons_append, List.getLastD_cons]
    exact getLastD_mono pre p post h

theorem wt_fill {C : Ctx Add} {u v : Term Add} (h : wt v < wt u) :
    wt (C.fill v) < wt (C.fill u) := by
  induction C with
  | hole => exact h
  | app g pre C post ih =>
    simp only [Ctx.fill, wt, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    have := getLastD_mono (pre.map wt) 0 (post.map wt) (Nat.le_of_lt ih)
    split <;> omega

theorem step_wt {u v : Term Add} (h : Step Radd u v) : wt v < wt u := by
  cases h with
  | mk C l r σ hlr =>
    apply wt_fill
    simp only [Radd, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlr
    rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [wt] <;> omega

theorem Radd_terminating : Terminating Radd :=
  Subrelation.wf (fun h => step_wt h) (InvImage.wf wt Nat.lt_wfRel.wf)

theorem ground_of_subst {t : Term Add} {σ : Nat → Term Add} (h : (t.subst σ).Ground) {v : Nat}
    (hv : t.vars v) : (σ v).Ground := fun q hq => h q (Term.occ_bind.2 ⟨_, hv, hq⟩)

theorem sub_iterS_cases {n : Nat} {v s : Term Add} (h : Sub v (iterS n s)) :
    (∃ k, v = iterS k s) ∨ Sub v s := by
  induction n with
  | zero => exact Or.inr h
  | succ n ih =>
    rcases Sub.cases (f := Add.s) (ts := [iterS n s]) h with e | ⟨u, hu, hs⟩
    · exact Or.inl ⟨n + 1, e⟩
    · simp only [List.mem_singleton] at hu; subst hu; exact ih hs

/-! ### The invariant -/

variable (sig : Signature Add) (ϕ : Frame Add)

abbrev Gx (t : Term Add) : Prop := ExtSubtermFrame Radd ϕ t

/-- Type 3: `[plus(sⁿ(x), t) | x]` with `sⁿ(t) ∈ st_{R_E}(ϕ)`. -/
def T3 (f : DFact Add) (n : Nat) (t : Term Add) : Prop :=
  ∃ x, f.t = plusT (iterS n (.var x)) t ∧ f.side.map Prod.snd = [.var x] ∧ Gx ϕ (iterS n t)

def S3 (Fs : List (DFact Add)) (n : Nat) (t : Term Add) : Prop := ∃ f ∈ Fs, T3 ϕ f n t

def LeafA (Fs : List (DFact Add)) (S : List (Term Add)) (τ : Term Add) : Prop :=
  τ ∈ S ∨ (Gx ϕ τ ∧ Generated Fs τ)

/-- Public contexts, which may also use `plus(sⁿ(·), t)` when `E n t`. -/
inductive BuiltA (T : Term Add → Prop) (E : Nat → Term Add → Prop) : Term Add → Prop
  | base {t : Term Add} : T t → BuiltA T E t
  | app (g : Add) (ts : List (Term Add)) : g ∈ sig.syms → ts.length = sig.ar g →
      (∀ t ∈ ts, BuiltA T E t) → BuiltA T E (.app g ts)
  | p3 {n : Nat} {t s : Term Add} : E n t → BuiltA T E s → BuiltA T E (plusT (iterS n s) t)

def Iso (f : DFact Add) (x : Nat) : Prop :=
  Term.var x ∈ f.side.map Prod.snd ∧ ∀ s ∈ f.side.map Prod.snd, s ≠ .var x → ¬ s.vars x

def SideOK (S : List (Term Add)) : Prop := ∀ s ∈ S, OkTerm s

def UShape (Fs : List (DFact Add)) (f : DFact Add) : Prop :=
  (∃ w, BuiltA sig (LeafA ϕ Fs (f.side.map Prod.snd)) (S3 ϕ Fs) w ∧ Sub f.t w) ∨
  Gx ϕ f.t ∨ ∃ n B x, f.t = plusT (iterS n (.var x)) B ∧ Iso f x ∧
    (Gx ϕ (iterS n B) ∨ (n = 1 ∧ sT B ∈ f.side.map Prod.snd))

def AInv (kb : KB Add) : Prop :=
  (∀ f ∈ kb.facts, f.Solved → (f.side = [] ∧ Gx ϕ f.t) ∨
      (∃ g ∈ sig.syms, Proj.Equiv (symProj g (sig.ar g)) f.proj) ∨ ∃ n t, T3 ϕ f n t) ∧
  (∀ f ∈ kb.facts, ¬ f.Solved → UShape sig ϕ kb.facts f ∧ SideOK (f.side.map Prod.snd)) ∧
  (∀ e ∈ kb.eqs, SideOK (e.side.map Prod.snd))

def GoodA (Fs : List (DFact Add)) (f₀ : DFact Add) : Prop :=
  (f₀.Solved → Generated Fs f₀.t ∨ Gx ϕ f₀.t ∨
    ∃ n t x, f₀.t = plusT (iterS n (.var x)) t ∧ Gx ϕ (iterS n t)) ∧
  (¬ f₀.Solved → UShape sig ϕ Fs f₀) ∧ SideOK (f₀.side.map Prod.snd)

/-- The signature contains `s` and `plus`. -/
def HSig : Prop := Add.s ∈ sig.syms ∧ sig.ar Add.s = 1 ∧ Add.plus ∈ sig.syms ∧ sig.ar Add.plus = 2

variable {sig ϕ}

theorem Gx.ground {t : Term Add} (h : Gx ϕ t) : t.Ground := ExtSubtermFrame.ground h

theorem Gx.of_iterS {n : Nat} {t : Term Add} (h : Gx ϕ (iterS n t)) : Gx ϕ t :=
  ExtSubtermFrame.sub h sub_iterS

theorem S3.gx {Fs : List (DFact Add)} {n : Nat} {t : Term Add} (h : S3 ϕ Fs n t) :
    Gx ϕ (iterS n t) := let ⟨_, _, _, _, _, h⟩ := h; h

theorem plus_subst_ground {n : Nat} {s t : Term Add} (ht : t.Ground) (σ : Nat → Term Add) :
    (plusT (iterS n s) t).subst σ = plusT (iterS n (s.subst σ)) t := by
  simp [iterS_subst, Term.subst_ground ht]

theorem vars_plus {n : Nat} {t : Term Add} (ht : t.Ground) (x v : Nat) :
    (plusT (iterS n (.var x)) t).vars v ↔ v = x := by
  simp only [Term.vars, Term.occ_app, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨u, rfl | rfl, hv⟩
    · have : (iterS n (.var x)).vars v := hv
      rw [vars_iterS] at this; simpa [Term.vars] using this
    · exact absurd hv (Term.ground_noVars ht v)
  · rintro rfl
    exact ⟨_, Or.inl rfl, show (iterS n (.var v)).vars v from vars_iterS.2 .here⟩

theorem BuiltA.mono {T T' : Term Add → Prop} {E E' : Nat → Term Add → Prop}
    (hT : ∀ t, T t → T' t) (hE : ∀ n t, E n t → E' n t) {v : Term Add}
    (hv : BuiltA sig T E v) : BuiltA sig T' E' v := by
  induction hv with
  | base ht => exact .base (hT _ ht)
  | app g ts hg hl _ ih => exact .app g ts hg hl ih
  | p3 hu _ ih => exact .p3 (hE _ _ hu) ih

theorem BuiltA.subst {T T' : Term Add → Prop} {Fs : List (DFact Add)} {σ : Nat → Term Add}
    (h : ∀ t, T t → BuiltA sig T' (S3 ϕ Fs) (t.subst σ)) {v : Term Add}
    (hv : BuiltA sig T (S3 ϕ Fs) v) : BuiltA sig T' (S3 ϕ Fs) (v.subst σ) := by
  induction hv with
  | base ht => exact h _ ht
  | app g ts hg hl _ ih =>
    rw [Term.subst_app]
    exact .app g _ hg (by simpa using hl) fun t ht => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht; exact ih u hu
  | p3 hu _ ih =>
    rw [plus_subst_ground hu.gx.of_iterS.ground]; exact .p3 hu ih

theorem BuiltA.iter (hsig : HSig sig) {T : Term Add → Prop} {E : Nat → Term Add → Prop}
    {s : Term Add} (h : BuiltA sig T E s) (k : Nat) : BuiltA sig T E (iterS k s) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    exact .app Add.s _ hsig.1 (by simp [hsig.2.1]) fun t ht => by
      simp only [List.mem_singleton] at ht; subst ht; exact ih

theorem BuiltA.sub (hsig : HSig sig) {T : Term Add → Prop} {Fs : List (DFact Add)}
    {v w : Term Add} (hw : BuiltA sig T (S3 ϕ Fs) w) (h : Sub v w) :
    BuiltA sig T (S3 ϕ Fs) v ∨ (∃ τ, T τ ∧ Sub v τ) ∨ Gx ϕ v := by
  induction hw with
  | base ht => exact Or.inr (Or.inl ⟨_, ht, h⟩)
  | app g ts hg hl hts ih =>
    rcases h.cases with rfl | ⟨t, ht, hs⟩
    · exact Or.inl (.app g ts hg hl hts)
    · exact ih t ht hs
  | @p3 n t s hu hs ih =>
    rcases Sub.cases (f := Add.plus) (ts := [iterS n s, t]) h with e | ⟨t', ht, hst⟩
    · exact Or.inl (e ▸ .p3 hu hs)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · rcases sub_iterS_cases hst with ⟨k, rfl⟩ | hst
        · exact Or.inl (BuiltA.iter hsig hs k)
        · exact ih hst
      · exact Or.inr (Or.inr (ExtSubtermFrame.sub hu.gx.of_iterS hst))

/-- A fact with a single side condition `X ▷ x` generates its instances. -/
theorem gen_single {Fs : List (DFact Add)} {f : DFact Add} (hf : f ∈ Fs) {x : Nat}
    (hside : f.side.map Prod.snd = [.var x]) {s : Term Add} (hs : Generated Fs s) :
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

theorem gen_p3 {Fs : List (DFact Add)} {n : Nat} {t s : Term Add} (h : S3 ϕ Fs n t)
    (hs : Generated Fs s) : Generated Fs (plusT (iterS n s) t) := by
  obtain ⟨f, hf, x, ht, hside, hg⟩ := h
  have := gen_single hf hside hs
  rwa [ht, plus_subst_ground hg.of_iterS.ground, show (Term.var x).subst
    (fun v => if v = x then s else .var v) = s by simp] at this

theorem gen_builtA {kb : KB Add} (hcov : ∀ f ∈ initFacts sig ϕ, Covered kb f)
    {T : Term Add → Prop} (hT : ∀ τ, T τ → Generated kb.facts τ) {v : Term Add}
    (hv : BuiltA sig T (S3 ϕ kb.facts) v) : Generated kb.facts v := by
  induction hv with
  | base ht => exact hT _ ht
  | app f ts hf hl _ ih => exact gen_app hcov hf hl ih
  | p3 hu _ ih => exact gen_p3 hu ih

theorem gen_iterS (hsig : HSig sig) {kb : KB Add} (hcov : ∀ f ∈ initFacts sig ϕ, Covered kb f)
    {s : Term Add} (hs : Generated kb.facts s) (k : Nat) : Generated kb.facts (iterS k s) := by
  induction k with
  | zero => exact hs
  | succ k ih =>
    exact gen_app hcov hsig.1 (by simp [hsig.2.1]) fun t ht => by
      simp only [List.mem_singleton] at ht; subst ht; exact ih

theorem UShape.mono {Fs Fs' : List (DFact Add)} (hsub : ∀ f ∈ Fs, f ∈ Fs') {f : DFact Add}
    (h : UShape sig ϕ Fs f) : UShape sig ϕ Fs' f := by
  rcases h with ⟨w, hw, hs⟩ | h | h
  · refine Or.inl ⟨w, hw.mono (fun τ hτ => ?_) (fun n t ⟨g, hg, h⟩ => ⟨g, hsub g hg, h⟩), hs⟩
    rcases hτ with hτ | ⟨a, b⟩
    · exact Or.inl hτ
    · exact Or.inr ⟨a, b.mono hsub⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem not_solved_of_app {f : DFact Add} {g : Add} {ts : List (Term Add)}
    (h : Term.app g ts ∈ f.side.map Prod.snd) : ¬ f.Solved := fun hs => by
  obtain ⟨p, hp, e⟩ := List.mem_map.1 h
  obtain ⟨x, hx⟩ := hs p hp
  rw [hx] at e; cases e

theorem goodA_of_pre (hsig : HSig sig) {kb : KB Add}
    (hcov : ∀ f ∈ initFacts sig ϕ, Covered kb f) {f₀ : DFact Add}
    (h : ∃ w, BuiltA sig (LeafA ϕ kb.facts (f₀.side.map Prod.snd)) (S3 ϕ kb.facts) w ∧
      Sub f₀.t w) (hok : SideOK (f₀.side.map Prod.snd)) :
    GoodA sig ϕ kb.facts f₀ := by
  refine ⟨fun hs => ?_, fun _ => Or.inl h, hok⟩
  obtain ⟨w, hw, hsub⟩ := h
  have hleaf : ∀ τ, LeafA ϕ kb.facts (f₀.side.map Prod.snd) τ →
      (∃ x, τ = .var x) ∨ (Gx ϕ τ ∧ Generated kb.facts τ) := by
    rintro τ (hτ | hτ)
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hτ; exact Or.inl (hs p hp)
    · exact Or.inr hτ
  rcases hw.sub hsig hsub with hb | ⟨τ, hτ, hs'⟩ | hG
  · left
    refine gen_builtA hcov (fun τ hτ => ?_) hb
    rcases hleaf τ hτ with ⟨x, rfl⟩ | ⟨_, hg⟩
    · exact ⟨_, .var x⟩
    · exact hg
  · rcases hleaf τ hτ with ⟨x, rfl⟩ | ⟨hg, _⟩
    · left; rw [Sub.atom hs']; exact ⟨_, .var x⟩
    · right; left; exact ExtSubtermFrame.sub hg hs'
  · right; left; exact hG

theorem goodA_of_ext {Fs : List (DFact Add)} {f₀ : DFact Add} (h : Gx ϕ f₀.t)
    (hok : SideOK (f₀.side.map Prod.snd)) : GoodA sig ϕ Fs f₀ :=
  ⟨fun _ => Or.inr (Or.inl h), fun _ => Or.inr (Or.inl h), hok⟩

theorem goodA_of_c {Fs : List (DFact Add)} {f₀ : DFact Add}
    (h : ∃ n B x, f₀.t = plusT (iterS n (.var x)) B ∧ Iso f₀ x ∧
      (Gx ϕ (iterS n B) ∨ (n = 1 ∧ sT B ∈ f₀.side.map Prod.snd)))
    (hok : SideOK (f₀.side.map Prod.snd)) : GoodA sig ϕ Fs f₀ := by
  refine ⟨fun hs => ?_, fun _ => Or.inr (Or.inr h), hok⟩
  obtain ⟨n, B, x, ht, _, hw | ⟨_, hB⟩⟩ := h
  · exact Or.inr (Or.inr ⟨n, B, x, ht, hw⟩)
  · exact absurd hs (not_solved_of_app hB)

theorem sideOK_solved {f : DFact Add} (hs : f.Solved) : SideOK (f.side.map Prod.snd) := by
  intro s hs'
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hs'
  obtain ⟨x, hx⟩ := hs p hp
  rw [hx]; exact OkTerm.var x

theorem ground_side_nil {f : DFact Add} (hcan : f.Canon) (hg : f.t.Ground) : f.side = [] := by
  cases hside : f.side with
  | nil => rfl
  | cons p rest =>
    obtain ⟨x, _, hxt⟩ := hcan.2.1 p (by rw [hside]; exact List.mem_cons_self ..)
    exact absurd hxt (Term.ground_noVars hg x)

theorem inv_updateA {ch : RecipeChoice Add} {kb kb' : KB Add} {f₀ : DFact Add}
    (hinv : AInv sig ϕ kb) (hu : Update ch kb f₀ kb') (hwf : kb'.WF)
    (hvk : kb'.VarsOK) (hg : GoodA sig ϕ kb.facts f₀) : AInv sig ϕ kb' := by
  have hle := hu.le
  have mono : ∀ f ∈ kb.facts, ¬ f.Solved →
      UShape sig ϕ kb'.facts f ∧ SideOK (f.side.map Prod.snd) := fun f hf hs =>
    ⟨(hinv.2.1 f hf hs).1.mono hle.1, (hinv.2.1 f hf hs).2⟩
  cases hu with
  | useful hs hng f' hc =>
    refine ⟨fun f hf hfs => ?_, fun f hf hfs => ?_, hinv.2.2⟩
    · rcases List.mem_cons.1 hf with rfl | hf
      · have ht : f.t = f₀.t := Star.canon_t hc.1
        have hmem : f ∈ (⟨f :: kb.facts, kb.eqs⟩ : KB Add).facts := List.mem_cons_self ..
        have hcan := hwf.canon f hmem hfs
        rcases (hg.1 hs).resolve_left hng with he | ⟨n, t, x, h3, hw⟩
        · exact Or.inl ⟨ground_side_nil hcan (ht ▸ he.ground), ht ▸ he⟩
        · right; right
          rw [h3] at ht
          exact ⟨n, t, x, ht, canon_singleton hcan (hwf.distinct f hmem) (hvk f hmem)
            fun v => by rw [ht]; exact vars_plus hw.of_iterS.ground x v, hw⟩
      · exact hinv.1 f hf hfs
    · rcases List.mem_cons.1 hf with rfl | hf
      · exact absurd (Star.canon_solved hc.1 hs) hfs
      · exact mono f hf hfs
  | redundant =>
    refine ⟨hinv.1, hinv.2.1, fun e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · intro s hs; simp at hs
    · exact hinv.2.2 e he
  | unsolved hs =>
    refine ⟨fun f hf hfs => ?_, fun f hf hfs => ?_, hinv.2.2⟩
    · rcases List.mem_cons.1 hf with rfl | hf
      · exact absurd hfs hs
      · exact hinv.1 f hf hfs
    · rcases List.mem_cons.1 hf with rfl | hf
      · exact ⟨(hg.2.1 hs).mono hle.1, hg.2.2⟩
      · exact mono f hf hfs

variable (sig ϕ) in
/-- The shape of a solved fact. -/
inductive Shape (Fs : List (DFact Add)) (f : DFact Add) : Prop
  | ground : f.side = [] → Gx ϕ f.t → Generated Fs f.t → Shape Fs f
  | sym (g : Add) (ys : List Nat) : g ∈ sig.syms → ys.Nodup → ys.length = sig.ar g →
      f.t = .app g (ys.map Term.var) → f.side.map Prod.snd = ys.map Term.var → Shape Fs f
  | t3 (n : Nat) (t : Term Add) (x : Nat) : f.t = plusT (iterS n (.var x)) t →
      f.side.map Prod.snd = [.var x] → Gx ϕ (iterS n t) → S3 ϕ Fs n t → Shape Fs f

theorem solved_shapeA {kb : KB Add} (hinv : AInv sig ϕ kb) {f : DFact Add}
    (hf : MemRen f kb.facts) (hs : f.Solved) : Shape sig ϕ kb.facts f := by
  obtain ⟨x, hx, β, hβ, rfl⟩ := hf
  have hxs : x.Solved := Side.solved_rename hs
  have hgen : x.side = [] → Generated kb.facts x.t := fun h1 => ⟨x.R.subst Term.idS, by
    have := Gen.fact x hx hxs Term.idS Term.idS Term.idS (fun X _ => Gen.var X) (by simp [h1])
    simpa only [Term.subst_id] using this⟩
  have hsnd : (x.side.rename β).map Prod.snd =
      (x.side.map Prod.snd).map (Term.subst (Term.ren β)) := by simp [Side.rename]
  rcases hinv.1 x hx hxs with ⟨h1, h2⟩ | ⟨g, hg, hq⟩ | ⟨n, t, h3⟩
  · have ht : (x.rename β).t = x.t := Term.subst_ground h2.ground _
    exact .ground (by simp [DFact.rename, Side.rename, h1]) (ht ▸ h2) (ht ▸ hgen h1)
  · obtain ⟨ys, h1, h2, h3, h4⟩ := symProj_equiv (hq.trans (proj_rename hβ x))
    exact .sym g ys hg h1 h2 h3 h4
  · have h3' := h3
    obtain ⟨z, ht, hside, hw⟩ := h3
    refine .t3 n t (β z) ?_ ?_ hw ⟨x, hx, h3'⟩
    · show x.t.subst (Term.ren β) = _
      rw [ht, plus_subst_ground hw.of_iterS.ground]; simp [Term.ren]
    · show (x.side.rename β).map Prod.snd = _
      rw [hsnd, hside]; simp [Term.ren]

/-- The side terms of a solved fact are variables of its term. -/
theorem Shape.side_vars {Fs : List (DFact Add)} {f : DFact Add} (h : Shape sig ϕ Fs f) :
    ∀ s ∈ f.side.map Prod.snd, ∃ v, s = .var v ∧ f.t.vars v := by
  intro s hs
  cases h with
  | ground h1 _ _ => simp [h1] at hs
  | sym g ys _ _ _ h3 h4 =>
    rw [h4] at hs
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hs
    exact ⟨v, rfl, by rw [h3]; exact Term.occ_app.2 ⟨_, List.mem_map_of_mem hv, .here⟩⟩
  | t3 n t x h3 h4 hw _ =>
    rw [h4, List.mem_singleton] at hs
    exact ⟨x, hs, by rw [h3]; exact (vars_plus hw.of_iterS.ground x x).2 rfl⟩

/-! ### Side terms stay ground or of the form `sᵏ(x)` -/

theorem OkTerm.subst {s : Term Add} (hs : OkTerm s) {σ : Nat → Term Add}
    (h : ∀ y, s.vars y → (σ y).Ground ∨ ∃ z, σ y = .var z) : OkTerm (s.subst σ) := by
  rcases hs with hs | ⟨k, y, rfl⟩
  · rw [Term.subst_ground hs]; exact Or.inl hs
  · rw [iterS_subst, Term.subst_var]
    rcases h y (vars_iterS.2 .here) with hg | ⟨z, hz⟩
    · exact Or.inl (ground_iterS hg)
    · rw [hz]; exact Or.inr ⟨k, z, rfl⟩

/-- Unifying `g(y₁, …, yₖ)` with `g(s₁, …, sₖ)`, where each `sᵢ` is ground or `sᵏ(x)`. -/
theorem sym_ok {σ : Nat → Term Add} {g : Add} {ys : List Nat} {ss : List (Term Add)}
    (hnd : ys.Nodup) (hl : ys.length = ss.length) (hd : ∀ y ∈ ys, ∀ s ∈ ss, ¬ s.vars y)
    (hσ : IsMGU σ (.app g (ys.map Term.var)) (.app g ss)) (hss : ∀ s ∈ ss, OkTerm s) :
    (∀ s ∈ ss, OkTerm (s.subst σ)) ∧ ∀ y ∈ ys, OkTerm (σ y) := by
  have h1 : ∀ s ∈ ss, OkTerm (s.subst σ) := fun s hs => (hss s hs).subst fun w hw =>
    Or.inr (mgu_zip_var hnd hl hd hσ fun h => hd w h s hs hw)
  refine ⟨h1, fun y hy => ?_⟩
  have e := hσ.1
  rw [Term.subst_app, Term.subst_app] at e
  have hm : σ y ∈ ss.map (Term.subst σ) := by
    rw [← (Term.app.inj e).2]; exact List.mem_map.2 ⟨Term.var y, List.mem_map_of_mem hy, by simp⟩
  obtain ⟨s, hs, e'⟩ := List.mem_map.1 hm
  rw [← e']; exact h1 s hs

theorem sideOK_solve {Fs : List (DFact Add)} {f₂ : DFact Add} (hsh : Shape sig ϕ Fs f₂)
    {P : List (Term Add)} (hP : SideOK P) {u : Term Add} (hu : OkTerm u)
    (huv : ∀ x, u ≠ .var x) {σ : Nat → Term Add} (hσ : IsMGU σ f₂.t u)
    (hd : ∀ v, f₂.Vars v → ¬ listVars (u :: P) v) :
    SideOK (P.map (Term.subst σ) ++ (f₂.side.map Prod.snd).map (Term.subst σ)) := by
  have hnt : ∀ v, listVars (u :: P) v → ¬ f₂.t.vars v := fun v hv ht =>
    hd v (Or.inr (Or.inl ht)) hv
  have hfix : ∀ v, listVars (u :: P) v → ¬ u.vars v → σ v = .var v := fun v hv hvu =>
    hσ.2.2.1 v (hnt v hv) hvu
  have hsv := hsh.side_vars
  -- the images of the variables of `u` and of the side terms of `f₂`
  obtain ⟨hU, h2⟩ : (∀ v, u.vars v → (σ v).Ground ∨ ∃ z, σ v = .var z) ∧
      ∀ s ∈ f₂.side.map Prod.snd, OkTerm (s.subst σ) := by
    rcases hu with hg | ⟨k, y, rfl⟩
    · refine ⟨fun v hv => absurd hv (Term.ground_noVars hg v), fun s hs => ?_⟩
      obtain ⟨v, rfl, hv⟩ := hsv s hs
      have : (f₂.t.subst σ).Ground := by rw [hσ.1, Term.subst_ground hg]; exact hg
      rw [Term.subst_var]; exact Or.inl (ground_of_subst this hv)
    · cases k with
      | zero => exact absurd rfl (huv y)
      | succ k =>
      have hyv : ∀ v, (iterS (k + 1) (.var y)).vars v → v = y := fun v hv => by
        simpa [Term.vars] using vars_iterS.1 hv
      cases hsh with
      | ground h1 hG _ =>
        refine ⟨fun v hv => ?_, fun s hs => by simp [h1] at hs⟩
        have : ((iterS (k + 1) (.var y)).subst σ).Ground := by
          rw [← hσ.1, Term.subst_ground hG.ground]; exact hG.ground
        exact Or.inl (ground_of_subst this hv)
      | sym g ys _ hnd _ h3 h4 =>
        have e := hσ.1
        rw [h3, iterS_succ, Term.subst_app, Term.subst_app] at e
        obtain ⟨rfl, e2⟩ := Term.app.inj e
        have hl : ys.length = [iterS k (Term.var y)].length := by
          have := congrArg List.length e2; simpa using this
        have hd' : ∀ y' ∈ ys, ∀ s ∈ [iterS k (Term.var y)], ¬ s.vars y' := by
          intro y' hy' s hs hv
          simp only [List.mem_singleton] at hs; subst hs
          refine hnt y' ⟨_, List.mem_cons_self .., ?_⟩ (by
            rw [h3]; exact Term.occ_app.2 ⟨_, List.mem_map_of_mem hy', .here⟩)
          rw [iterS_succ]; exact Term.occ_app.2 ⟨_, by simp, hv⟩
        have hσ' : IsMGU σ (.app Add.s (ys.map Term.var)) (.app Add.s [iterS k (.var y)]) := by
          rw [← h3]; exact hσ
        have hyy : y ∉ ys := fun h => hnt y ⟨_, List.mem_cons_self .., vars_iterS.2 .here⟩ (by
          rw [h3]; exact Term.occ_app.2 ⟨_, List.mem_map_of_mem h, .here⟩)
        obtain ⟨z, hz⟩ := mgu_zip_var hnd hl hd' hσ' hyy
        refine ⟨fun v hv => by rw [hyv v hv, hz]; exact Or.inr ⟨z, rfl⟩, fun s hs => ?_⟩
        rw [h4] at hs
        obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hs
        have hm : (Term.var y').subst σ ∈ [iterS k (Term.var y)].map (Term.subst σ) := by
          rw [← e2]; exact List.mem_map_of_mem (List.mem_map_of_mem hy')
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hm
        rw [hm, iterS_subst, Term.subst_var, hz]; exact Or.inr ⟨k, z, rfl⟩
      | t3 n t x h3 _ _ _ =>
        have e := hσ.1
        rw [h3, iterS_succ] at e
        simp at e
  intro s hs
  rcases List.mem_append.1 hs with hs | hs
  · obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hs
    refine (hP s' hs').subst fun y hy => ?_
    by_cases hyu : u.vars y
    · exact hU y hyu
    · exact Or.inr ⟨y, hfix y ⟨s', List.mem_cons_of_mem _ hs', hy⟩ hyu⟩
  · obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hs
    exact h2 s' hs'

/-- Unifying the terms of two solved facts: the variables are mapped to ground terms or to
terms `sᵏ(x)`. -/
theorem okVars_left {Fs : List (DFact Add)} {A B : DFact Add} (hA : Shape sig ϕ Fs A)
    (hB : Shape sig ϕ Fs B) {σ : Nat → Term Add} (hσ : IsMGU σ A.t B.t)
    (hd : ∀ v, A.t.vars v → ¬ B.t.vars v) : ∀ v, A.t.vars v → OkTerm (σ v) := by
  intro v hv
  -- a ground `B` maps the variables of `A` to ground terms
  have hgB : B.t.Ground → OkTerm (σ v) := fun hg => by
    have : (A.t.subst σ).Ground := by rw [hσ.1, Term.subst_ground hg]; exact hg
    exact Or.inl (ground_of_subst this hv)
  cases hA with
  | ground _ hG _ => exact absurd hv (Term.ground_noVars hG.ground v)
  | sym g ys _ hnd _ h3 _ =>
    rw [h3] at hv hσ hd
    have hy : v ∈ ys := by
      obtain ⟨t, ht, hv⟩ := Term.occ_app.1 hv
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht
      simp only [Term.vars, Term.occ_atom, Atom.var.injEq] at hv
      exact hv ▸ hy
    -- `B` is `g(s₁, …, sₖ)` with each `sᵢ` ground or `sᵏ(x)`
    have hsym : ∀ ss : List (Term Add), B.t = .app g ss → (∀ s ∈ ss, OkTerm s) →
        OkTerm (σ v) := by
      intro ss hss hok
      rw [hss] at hσ hd
      have e := hσ.1
      rw [Term.subst_app, Term.subst_app] at e
      have hl : ys.length = ss.length := by
        have := congrArg List.length (Term.app.inj e).2; simpa using this
      exact (sym_ok hnd hl (fun y hy s hs hsv => hd y
        (Term.occ_app.2 ⟨_, List.mem_map_of_mem hy, .here⟩) (Term.occ_app.2 ⟨s, hs, hsv⟩))
        hσ hok).2 v hy
    cases hB with
    | ground _ hG _ => exact hgB hG.ground
    | sym g' zs _ _ _ h3' _ =>
      have e := hσ.1
      rw [h3', Term.subst_app, Term.subst_app] at e
      obtain ⟨rfl, _⟩ := Term.app.inj e
      exact hsym _ h3' fun s hs => by
        obtain ⟨z, _, rfl⟩ := List.mem_map.1 hs; exact OkTerm.var z
    | t3 n t x h3' _ hw _ =>
      have e := hσ.1
      rw [h3', Term.subst_app, Term.subst_app] at e
      obtain ⟨rfl, _⟩ := Term.app.inj e
      exact hsym _ h3' fun s hs => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · exact Or.inr ⟨n, x, rfl⟩
        · exact Or.inl hw.of_iterS.ground
  | t3 n t x h3 _ hw _ =>
    have hvx : v = x := (vars_plus hw.of_iterS.ground x v).1 (h3 ▸ hv)
    subst hvx
    cases hB with
    | ground _ hG _ => exact hgB hG.ground
    | sym g zs _ hnd _ h3' _ =>
      have e := hσ.1
      rw [h3, h3', Term.subst_app, Term.subst_app] at e
      obtain ⟨rfl, e2⟩ := Term.app.inj e
      have hl : zs.length = [iterS n (Term.var v), t].length := by
        have := congrArg List.length e2; simp at this ⊢; omega
      have hσ' : IsMGU σ (.app Add.plus (zs.map Term.var)) (.app Add.plus [iterS n (.var v), t]) := by
        have := hσ.symm; rwa [h3, h3'] at this
      have hvz : v ∉ zs := fun h => hd v hv (by
        rw [h3']; exact Term.occ_app.2 ⟨_, List.mem_map_of_mem h, .here⟩)
      have hd' : ∀ z ∈ zs, ∀ s ∈ [iterS n (Term.var v), t], ¬ s.vars z := fun z hz s hs hsv =>
        hd z (by rw [h3]; exact Term.occ_app.2 ⟨s, hs, hsv⟩)
          (by rw [h3']; exact Term.occ_app.2 ⟨_, List.mem_map_of_mem hz, .here⟩)
      obtain ⟨z, hz⟩ := mgu_zip_var hnd hl hd' hσ' hvz
      rw [hz]; exact OkTerm.var z
    | t3 m t' x' h3' _ hw' _ =>
      have hxx : v ≠ x' := fun e => hd v hv (by
        rw [h3', ← e]; exact (vars_plus hw'.of_iterS.ground v v).2 rfl)
      have e := hσ.1
      rw [h3, h3', plus_subst_ground hw.of_iterS.ground,
        plus_subst_ground hw'.of_iterS.ground] at e
      simp only [Term.app.injEq, List.cons.injEq, and_true, true_and] at e
      obtain ⟨e1, rfl⟩ := e
      rw [Term.subst_var, Term.subst_var] at e1
      rw [h3, h3'] at hσ
      have htg := hw.of_iterS.ground
      by_cases hnm : n ≤ m
      · let θ : Nat → Term Add := fun w => if w = v then iterS (m - n) (.var x') else .var w
        have hθ : (plusT (iterS n (.var v)) t).subst θ = (plusT (iterS m (.var x')) t).subst θ := by
          rw [plus_subst_ground htg, plus_subst_ground htg]
          simp [θ, hxx.symm, iterS_add, show n + (m - n) = m by omega]
        obtain ⟨z, hz⟩ := mgu_var_of_unifier (y := x') hσ hθ (by simp [θ, hxx.symm])
        rw [hz] at e1
        rw [iterS_cancel e1.symm hnm]; exact Or.inr ⟨_, z, rfl⟩
      · let θ : Nat → Term Add := fun w => if w = x' then iterS (n - m) (.var v) else .var w
        have hθ : (plusT (iterS n (.var v)) t).subst θ = (plusT (iterS m (.var x')) t).subst θ := by
          rw [plus_subst_ground htg, plus_subst_ground htg]
          simp [θ, hxx, iterS_add, show m + (n - m) = n by omega]
        obtain ⟨z, hz⟩ := mgu_var_of_unifier (y := v) hσ hθ (by simp [θ, hxx])
        rw [hz]; exact OkTerm.var z

theorem sideOK_unify {Fs : List (DFact Add)} {f₁ f₂ : DFact Add} (h₁ : Shape sig ϕ Fs f₁)
    (h₂ : Shape sig ϕ Fs f₂) {σ : Nat → Term Add} (hσ : IsMGU σ f₂.t f₁.t)
    (hdisj : ∀ x, f₁.Vars x → ¬ f₂.Vars x) :
    SideOK ((f₁.side.subst σ ++ f₂.side.subst σ).map Prod.snd) := by
  intro s hs
  rw [List.map_append, side_subst_snd, side_subst_snd, List.mem_append] at hs
  rcases hs with hs | hs
  · obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hs
    obtain ⟨v, rfl, hv⟩ := h₁.side_vars s' hs'
    rw [Term.subst_var]
    exact okVars_left h₁ h₂ hσ.symm (fun w hw hw' => hdisj w (Or.inr (Or.inl hw))
      (Or.inr (Or.inl hw'))) v hv
  · obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hs
    obtain ⟨v, rfl, hv⟩ := h₂.side_vars s' hs'
    rw [Term.subst_var]
    exact okVars_left h₂ h₁ hσ (fun w hw hw' => hdisj w (Or.inr (Or.inl hw'))
      (Or.inr (Or.inl hw))) v hv

/-! ### Narrowing -/

theorem step_sT {a b : Term Add} (h : Step Radd a b) : Step Radd (sT a) (sT b) := by
  cases h with
  | mk C l r σ hlr => exact Step.mk (.app Add.s [] C []) l r σ hlr

theorem step_iterS {a b : Term Add} (h : Step Radd a b) (n : Nat) :
    Step Radd (iterS n a) (iterS n b) := by
  induction n with
  | zero => exact h
  | succ n ih => exact step_sT ih

theorem zero_ground : (Term.app Add.zero ([] : List (Term Add))).Ground := by
  intro q hq; simp [Term.occ_app] at hq

theorem goodA_narrowing (hsig : HSig sig) {kb : KB Add}
    (hinv : AInv sig ϕ kb) (hcov : ∀ f ∈ initFacts sig ϕ, Covered kb f) {f : DFact Add}
    (hf : MemRen f kb.facts) (hs : f.Solved) {C : Ctx Add} {t : Term Add}
    (hft : f.t = C.fill t) (htv : ∀ x, t ≠ .var x) {l r : Term Add}
    (hlr : (l, r) ∈ Radd.rules) {σ : Nat → Term Add} (hσ : IsMGU σ l t)
    (hdisj : ∀ x, f.Vars x → ¬ l.vars x) :
    GoodA sig ϕ kb.facts ⟨f.R, (C.fill r).subst σ, f.side.subst σ⟩ := by
  rcases solved_shapeA hinv hf hs with ⟨h1, hG, _⟩ | ⟨g, ys, hg, hnd, _, h3, h4⟩ |
    ⟨n, t₁, x, h3, h4, hw, _⟩
  · -- type 1: a rewriting step on a ground term
    have hgr : (C.fill t).Ground := hft ▸ hG.ground
    have htg : t.Ground := hgr.sub ⟨C, rfl⟩
    have e : l.subst σ = t := hσ.1.trans (Term.subst_ground htg σ)
    have hstep : Step Radd f.t ((C.fill r).subst σ) := by
      rw [Ctx.subst_fill, Ctx.subst_ground hgr σ, hft]
      have := Step.mk C l r σ hlr
      rwa [e] at this
    refine goodA_of_ext (by obtain ⟨w, hw, he⟩ := hG; exact ⟨w, hw, .step he hstep⟩) ?_
    intro s hs; simp [h1, Side.subst] at hs
  · -- type 2: narrowing at the head of `g(x₁, …, xₖ)`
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
    simp only [Radd, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlr
    rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- `plus(x, s(y)) → plus(s(x), y)`
      have hP : ∀ i, i = 0 ∨ i = 1 → i ∉ ys := fun i hi h => hyl i h (by
        rcases hi with rfl | rfl <;> simp [Term.vars, Term.occ_app])
      rw [Term.subst_app, Term.subst_app] at e1
      obtain ⟨rfl, e2⟩ := Term.app.inj e1
      have hl : ys.length = 2 := by
        have := congrArg List.length e2; simp at this; omega
      have hd : ∀ y ∈ ys, ∀ s ∈ [Term.var 0, sT (.var 1)], ¬ s.vars y := fun y hy s hs hv =>
        hyl y hy (Term.occ_app.2 ⟨s, hs, hv⟩)
      obtain ⟨θ', hθ'⟩ := mgu_zip_fix hnd (by simp [hl]) hd hσ'
      obtain ⟨z0, hz0⟩ := var_of_subst_var (hθ' 0 (hP 0 (by omega)))
      obtain ⟨z1, hz1⟩ := var_of_subst_var (hθ' 1 (hP 1 (by omega)))
      have hS' : (f.side.subst σ).map Prod.snd = [.var z0, sT (.var z1)] := by
        rw [hS, ← e2]; simp [hz0, hz1]
      have h01 : z1 ≠ z0 := fun e => absurd (var_isolated (P := fun v => v ∉ ys)
        (fun v hv => hθ' v hv) (hP 0 (by omega)) (hP 1 (by omega)) hz0
        (by rw [hz1, e]; exact .here)) (by omega)
      refine goodA_of_c ⟨1, .var z1, z0, by simp [hz0, hz1, iterS], ⟨by rw [hS']; simp,
        fun s hs hne hv => ?_⟩, Or.inr ⟨rfl, by rw [hS']; simp⟩⟩ ?_
      · rw [hS'] at hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · exact hne rfl
        · simp [Term.vars, Term.occ_app] at hv; exact h01 hv.symm
      · rw [hS']
        intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · exact OkTerm.var z0
        · exact Or.inr ⟨1, z1, rfl⟩
    · -- `plus(x, 0) → x`
      have hP : ∀ i, i = 0 → i ∉ ys := fun i hi h => hyl i h (by
        subst hi; simp [Term.vars, Term.occ_app])
      rw [Term.subst_app, Term.subst_app] at e1
      obtain ⟨rfl, e2⟩ := Term.app.inj e1
      have hl : ys.length = 2 := by
        have := congrArg List.length e2; simp at this; omega
      have hd : ∀ y ∈ ys, ∀ s ∈ [Term.var 0, Term.app Add.zero []], ¬ s.vars y :=
        fun y hy s hs hv => hyl y hy (Term.occ_app.2 ⟨s, hs, hv⟩)
      obtain ⟨z0, hz0⟩ := mgu_zip_var hnd (by simp [hl]) hd hσ' (hP 0 (by omega))
      have hS' : (f.side.subst σ).map Prod.snd = [.var z0, .app Add.zero []] := by
        rw [hS, ← e2]; simp [hz0]
      refine goodA_of_pre hsig hcov ⟨.var z0, .base (Or.inl (by rw [hS']; simp)),
        by simp [hz0]; exact Sub.refl _⟩ ?_
      rw [hS']
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact OkTerm.var z0
      · exact Or.inl zero_ground
    · -- `pred(s(x)) → x`
      have hP : ∀ i, i = 0 → i ∉ ys := fun i hi h => hyl i h (by
        subst hi; simp [Term.vars, Term.occ_app])
      rw [Term.subst_app, Term.subst_app] at e1
      obtain ⟨rfl, e2⟩ := Term.app.inj e1
      have hl : ys.length = 1 := by
        have := congrArg List.length e2; simp at this; omega
      have hd : ∀ y ∈ ys, ∀ s ∈ [sT (.var 0)], ¬ s.vars y :=
        fun y hy s hs hv => hyl y hy (Term.occ_app.2 ⟨s, hs, hv⟩)
      obtain ⟨z0, hz0⟩ := mgu_zip_var hnd (by simp [hl]) hd hσ' (hP 0 (by omega))
      have hS' : (f.side.subst σ).map Prod.snd = [sT (.var z0)] := by
        rw [hS, ← e2]; simp [hz0]
      refine goodA_of_pre hsig hcov ⟨sT (.var z0), .base (Or.inl (by rw [hS']; simp)),
        by simp [hz0]; exact Sub.arg (f := Add.s) (by simp)⟩ ?_
      rw [hS']
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      subst hs; exact Or.inr ⟨1, z0, rfl⟩
  · -- type 3: `[plus(sⁿ(x), t₁) | x]`
    have htg := hw.of_iterS.ground
    have hxl : ¬ l.vars x := hdisj x (Or.inr (Or.inl (by
      rw [h3]; exact (vars_plus htg x x).2 rfl)))
    have hsol : ∀ x', σ x = .var x' →
        (⟨f.R, (C.fill r).subst σ, f.side.subst σ⟩ : DFact Add).Solved := fun x' hx' =>
      solved_of_snd (x := x') (by rw [side_subst_snd, h4]; simp [hx'])
    cases C with
    | hole =>
      simp only [Ctx.fill] at hft ⊢
      rw [← hft, h3] at hσ
      have e1 := hσ.1
      rw [plus_subst_ground htg] at e1
      simp only [Radd, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlr
      rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [Term.subst_app, List.map_cons, List.map_nil, Term.subst_var, Term.app.injEq,
          List.cons.injEq, and_true, true_and, reduceCtorEq, false_and] at e1
      · -- `plus(x, s(y)) → plus(s(x), y)`
        obtain ⟨h0, h1⟩ := e1
        subst h1
        have hx0 : x ≠ 0 := fun e => hxl (by subst e; simp [Term.vars, Term.occ_app])
        have hx1 : x ≠ 1 := fun e => hxl (by subst e; simp [Term.vars, Term.occ_app])
        let θ : Nat → Term Add := fun w => if w = 0 then iterS n (.var x) else
          if w = 1 then σ 1 else .var w
        have hθ : (plusT (.var 0) (sT (.var 1))).subst θ =
            (plusT (iterS n (.var x)) (sT (σ 1))).subst θ := by
          rw [plus_subst_ground htg]
          simp [θ, hx0, hx1]
        obtain ⟨x', hx'⟩ := mgu_var_of_unifier (y := x) hσ hθ (by simp [θ, hx0, hx1])
        refine ⟨fun _ => Or.inr (Or.inr ⟨n + 1, σ 1, x', ?_, by rw [iterS_succ']; exact hw⟩),
          fun hns => absurd (hsol x' hx') hns, sideOK_solved (hsol x' hx')⟩
        simp [h0, hx']
      · -- `plus(x, 0) → x`
        obtain ⟨h0, h1⟩ := e1
        subst h1
        have hx0 : x ≠ 0 := fun e => hxl (by subst e; simp [Term.vars, Term.occ_app])
        let θ : Nat → Term Add := fun w => if w = 0 then iterS n (.var x) else .var w
        have hθ : (plusT (.var 0) (.app Add.zero [])).subst θ =
            (plusT (iterS n (.var x)) (.app Add.zero [])).subst θ := by
          rw [plus_subst_ground htg]
          simp [θ, hx0]
        obtain ⟨x', hx'⟩ := mgu_var_of_unifier (y := x) hσ hθ (by simp [θ, hx0])
        refine ⟨fun _ => Or.inl ?_, fun hns => absurd (hsol x' hx') hns,
          sideOK_solved (hsol x' hx')⟩
        rw [Term.subst_var, h0, hx']
        exact gen_iterS hsig hcov ⟨_, .var x'⟩ n
    | app g pre C' post =>
      rw [h3] at hft
      simp only [Ctx.fill, Term.app.injEq] at hft
      obtain ⟨rfl, hl⟩ := hft
      rcases pre with _ | ⟨p0, _ | ⟨p1, pre⟩⟩
      · simp only [List.nil_append, List.cons.injEq] at hl
        obtain ⟨k, hk⟩ := sub_iterS_var (show Sub t (iterS n (.var x)) from ⟨C', hl.1⟩)
        cases k with
        | zero => exact absurd hk (htv x)
        | succ k =>
          exfalso
          have e := hσ.1
          rw [hk] at e
          simp only [Radd, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlr
          rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at e
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hl
        obtain ⟨rfl, hB0, rfl⟩ := hl
        have htg' : t.Ground := htg.sub ⟨C', hB0⟩
        have e : l.subst σ = t := hσ.1.trans (Term.subst_ground htg' σ)
        have hC' : C'.subst σ = C' := Ctx.subst_ground (hB0 ▸ htg) σ
        have hσx : σ x = .var x := hσ.2.2.1 x hxl (Term.ground_noVars htg' x)
        have hstep : Step Radd t₁ (C'.fill (r.subst σ)) := by
          have := Step.mk C' l r σ hlr
          rwa [e, ← hB0] at this
        refine ⟨fun _ => Or.inr (Or.inr ⟨n, C'.fill (r.subst σ), x, ?_, ?_⟩),
          fun hns => absurd (hsol x hσx) hns, sideOK_solved (hsol x hσx)⟩
        · simp [Ctx.fill, Ctx.subst_fill, hC', iterS_subst, hσx]
        · obtain ⟨w, hw', he⟩ := hw; exact ⟨w, hw', .step he (step_iterS hstep n)⟩
      · simp at hl

/-! ### F-Solving -/

theorem rename_snd (f : DFact Add) (α : Nat → Nat) :
    (f.rename α).side.map Prod.snd = (f.side.map Prod.snd).map (Term.subst (Term.ren α)) := by
  simp [DFact.rename, Side.rename]

theorem Iso.rename {f : DFact Add} {x : Nat} (h : Iso f x) {α : Nat → Nat} (hα : Bijective α) :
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

theorem SideOK.rename {S : List (Term Add)} (h : SideOK S) (α : Nat → Nat) :
    SideOK (S.map (Term.subst (Term.ren α))) := fun s hs => by
  obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.1 hs
  exact (h s₀ hs₀).rename α

theorem mem_side_split {pre post : Side Add} {X : Nat} {u s : Term Add}
    (h : s ∈ (pre ++ (X, u) :: post).map Prod.snd) : s = u ∨ s ∈ (pre ++ post).map Prod.snd := by
  simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at h ⊢
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

theorem goodA_fSolving (hsig : HSig sig) {kb : KB Add}
    (hinv : AInv sig ϕ kb) (hcov : ∀ f ∈ initFacts sig ϕ, Covered kb f)
    {f₁ f₂ : DFact Add} (h₁ : MemRen f₁ kb.facts) (h₂ : MemRen f₂ kb.facts)
    (hs₂ : f₂.Solved) {pre post : Side Add} {X : Nat} {u : Term Add}
    (hside : f₁.side = pre ++ (X, u) :: post) (huv : ∀ x, u ≠ .var x)
    {σ : Nat → Term Add} (hσ : IsMGU σ f₂.t u) (hdisj : ∀ x, f₁.Vars x → ¬ f₂.Vars x) :
    GoodA sig ϕ kb.facts ⟨f₁.R.subst (Term.upd Term.idS X f₂.R), f₁.t.subst σ,
      Side.subst σ (pre ++ post) ++ f₂.side.subst σ⟩ := by
  have hS₀ : ∀ τ, τ ∈ (pre ++ post).map Prod.snd → τ.subst σ ∈
      (Side.subst σ (pre ++ post) ++ f₂.side.subst σ).map Prod.snd := fun τ hτ => by
    rw [List.map_append, side_subst_snd]
    exact List.mem_append_left _ (List.mem_map_of_mem hτ)
  have hS₂ : ∀ τ, τ ∈ f₂.side.map Prod.snd → τ.subst σ ∈
      (Side.subst σ (pre ++ post) ++ f₂.side.subst σ).map Prod.snd := fun τ hτ => by
    rw [List.map_append, side_subst_snd, side_subst_snd]
    exact List.mem_append_right _ (List.mem_map_of_mem hτ)
  have hsh := solved_shapeA hinv h₂ hs₂
  obtain ⟨x, hx, α, hα, rfl⟩ := h₁
  have hxs : ¬ x.Solved := fun h => by
    obtain ⟨y, hy⟩ := Side.solved_rename' h α (X, u) (by
      rw [show (x.rename α).side = x.side.rename α from rfl] at hside; rw [hside]; simp)
    exact huv y hy
  obtain ⟨hU, hok₁⟩ := hinv.2.1 x hx hxs
  -- the side terms of the new fact
  have hok : SideOK ((Side.subst σ (pre ++ post) ++ f₂.side.subst σ).map Prod.snd) := by
    have h1 : SideOK ((x.rename α).side.map Prod.snd) := by
      rw [rename_snd]; exact hok₁.rename α
    rw [hside] at h1
    rw [List.map_append, side_subst_snd, side_subst_snd]
    refine sideOK_solve hsh (fun s hs => h1 s ?_) (h1 u (by simp)) huv hσ fun v hv hl =>
      hdisj v ?_ hv
    · simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hs ⊢
      rcases hs with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · obtain ⟨t, ht, hvt⟩ := hl
      refine Or.inr (Or.inr ?_)
      rw [hside]
      rcases List.mem_cons.1 ht with rfl | ht
      · exact ⟨(X, t), by simp, Or.inr hvt⟩
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
        refine ⟨p, ?_, Or.inr hvt⟩
        simp only [List.mem_append, List.mem_cons] at hp ⊢
        rcases hp with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
  rcases hU with ⟨w, hw, hsub⟩ | he | ⟨n, B, z, ht, hI, hW⟩
  · apply goodA_of_pre hsig hcov _ hok
    let θ : Nat → Term Add := Term.comp (Term.ren α) σ
    have key : ∀ v : Term Add, (v.subst (Term.ren α)).subst σ = v.subst θ :=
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
            ⟨m, t', x', h3, h4, hw', hS3⟩
          · rw [Term.subst_ground hG.ground]; exact .base (Or.inr ⟨hG, hgen⟩)
          · rw [h3, Term.subst_app]
            refine .app g _ hg (by simp [hl]) fun t ht => .base (Or.inl ?_)
            obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ht
            exact hS₂ v (by rw [h4]; exact hv)
          · rw [h3, plus_subst_ground hw'.of_iterS.ground]
            exact .p3 hS3 (.base (Or.inl (by
              have := hS₂ (.var x') (by rw [h4]; simp); simpa using this)))
        · exact .base (Or.inl (hS₀ _ (List.mem_map_of_mem (f := Prod.snd) hq)))
      · rw [Term.subst_ground hgl.1.ground]; exact .base (Or.inr hgl)
    · rw [show (x.rename α).t = x.t.subst (Term.ren α) from rfl, key]
      exact hsub.subst θ
  · refine goodA_of_ext ?_ hok
    show Gx ϕ ((x.t.subst (Term.ren α)).subst σ)
    rw [Term.subst_ground he.ground, Term.subst_ground he.ground]; exact he
  · -- `plus(sⁿ(z), B)`
    have ht' : (x.rename α).t = plusT (iterS n (.var (α z))) (B.subst (Term.ren α)) := by
      show x.t.subst _ = _; rw [ht]; simp [iterS_subst, Term.ren]
    have hW' : Gx ϕ (iterS n (B.subst (Term.ren α))) ∨
        (n = 1 ∧ sT (B.subst (Term.ren α)) ∈ (x.rename α).side.map Prod.snd) := by
      rcases hW with hw | ⟨rfl, hB⟩
      · rw [Term.subst_ground hw.of_iterS.ground]; exact Or.inl hw
      · refine Or.inr ⟨rfl, ?_⟩
        rw [rename_snd]
        have := List.mem_map_of_mem (f := Term.subst (Term.ren α)) hB
        simpa using this
    have hI' := hI.rename hα
    generalize x.rename α = f₁ at *
    generalize B.subst (Term.ren α) = B at *
    generalize α z = z at *
    have hz₁ : f₁.Vars z := Or.inr (Or.inl (by
      rw [ht']; exact Term.occ_app.2 ⟨iterS n (.var z), by simp, vars_iterS.2 .here⟩))
    have hz₂ : ¬ f₂.t.vars z := fun h => hdisj z hz₁ (Or.inr (Or.inl h))
    have hzu : ¬ u.vars z := hI'.2 u (by rw [hside]; simp) (huv z)
    have hσz : σ z = .var z := hσ.2.2.1 z hz₂ hzu
    have hres : f₁.t.subst σ = plusT (iterS n (.var z)) (B.subst σ) := by
      rw [ht']; simp [iterS_subst, hσz]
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
    rcases hW' with hw | ⟨rfl, hB⟩
    · refine goodA_of_c ⟨n, B, z, ?_, hI'', Or.inl hw⟩ hok
      show f₁.t.subst σ = _
      rw [hres, Term.subst_ground hw.of_iterS.ground]
    · rw [hside] at hB
      rcases mem_side_split hB with hu | hB
      · have e := hσ.1
        rw [← hu] at e
        rcases hsh with ⟨_, hG, _⟩ | ⟨g, ys, hg, _, hl, h3, h4⟩ | ⟨m, t', x', h3, _, _, _⟩
        · rw [Term.subst_ground hG.ground] at e
          refine goodA_of_c ⟨1, B.subst σ, z, hres, hI'', Or.inl ?_⟩ hok
          rw [e] at hG; simpa using hG
        · rw [h3, Term.subst_app, Term.subst_app] at e
          obtain ⟨rfl, e2⟩ := Term.app.inj e
          have hBm : B.subst σ ∈ (Side.subst σ (pre ++ post) ++ f₂.side.subst σ).map Prod.snd := by
            have hm : B.subst σ ∈ (ys.map Term.var).map (Term.subst σ) := by
              rw [e2]; simp
            obtain ⟨v, hv, e'⟩ := List.mem_map.1 hm
            rw [← e']; exact hS₂ v (by rw [h4]; exact hv)
          apply goodA_of_pre hsig hcov _ hok
          refine ⟨_, .app Add.plus [sT (.var z), B.subst σ] hsig.2.2.1 (by simp [hsig.2.2.2])
            fun t ht => ?_, by rw [hres]; exact Sub.refl _⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact .app Add.s [.var z] hsig.1 (by simp [hsig.2.1]) fun t ht => by
              simp only [List.mem_singleton] at ht; subst ht; exact .base (Or.inl hI''.1)
          · exact .base (Or.inl hBm)
        · rw [h3] at e; simp at e
      · refine goodA_of_c ⟨1, B.subst σ, z, hres, hI'', Or.inr ⟨rfl, ?_⟩⟩ hok
        have := hS₀ _ hB; simpa using this

/-! ### The initial knowledge base and the induction -/

theorem BuiltA.of_built {T : Term Add → Prop} {E : Nat → Term Add → Prop}
    {v : Term Add} (h : Built sig T v) : BuiltA sig T E v := by
  induction h with
  | base ht => exact .base ht
  | app g ts hg hl _ ih => exact .app g ts hg hl ih

theorem eqs_nil {ch : RecipeChoice Add} {kb kb' : KB Add} {fs : List (DFact Add)}
    (h : UpdateAll ch kb fs kb') (h0 : ∀ e ∈ kb.eqs, e.side = []) :
    ∀ e ∈ kb'.eqs, e.side = [] := by
  induction h with
  | nil => exact h0
  | cons hu _ ih =>
    apply ih
    cases hu with
    | useful => exact h0
    | unsolved => exact h0
    | redundant =>
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · rfl
      · exact h0 e he

theorem inv_initA {ch : RecipeChoice Add} {kb₀ : KB Add} (hinit : Init ch sig ϕ kb₀) :
    AInv sig ϕ kb₀ := by
  have h := inv_init (R := Radd) hinit
  have hc : ∀ f ∈ initFacts sig ϕ, ∀ g, ¬ CanonStep f g := by
    intro f hf
    simp only [initFacts, List.mem_append, List.mem_map] at hf
    rcases hf with (⟨w, _, rfl⟩ | ⟨n, _, rfl⟩) | ⟨g, _, rfl⟩
    · exact no_canon_nil
    · exact no_canon_nil
    · exact symFact_canon g _
  have hmem : ∀ f ∈ kb₀.facts, f ∈ initFacts sig ϕ := fun f hf =>
    (updateAll_facts hinit hc f hf).resolve_left (by simp)
  have hsol : ∀ f ∈ initFacts sig ϕ, f.Solved := by
    intro f hf
    simp only [initFacts, List.mem_append, List.mem_map] at hf
    rcases hf with (⟨w, _, rfl⟩ | ⟨n, _, rfl⟩) | ⟨g, _, rfl⟩
    · intro p hp; simp at hp
    · intro p hp; simp at hp
    · intro p hp
      simp only [symFact, List.mem_map, List.mem_range] at hp
      obtain ⟨i, _, rfl⟩ := hp; exact ⟨_, rfl⟩
  refine ⟨fun f hf hs => ?_, fun f hf hs => absurd (hsol f (hmem f hf)) hs, fun e he => ?_⟩
  · rcases h.1 f hf hs with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rw [eqs_nil hinit (by simp) e he]; intro s hs; simp at hs

theorem sideOK_eSolving {kb : KB Add} (hinv : AInv sig ϕ kb) {e : EFact Add} {f : DFact Add}
    (he : EMemRen e kb.eqs) (hf : MemRen f kb.facts) (hs : f.Solved) {pre post : Side Add}
    {Y : Nat} {s : Term Add} (hside : e.side = pre ++ (Y, s) :: post) (hsv : ∀ x, s ≠ .var x)
    {σ : Nat → Term Add} (hσ : IsMGU σ s f.t) (hdisj : ∀ x, e.Vars x → ¬ f.Vars x) :
    SideOK ((Side.subst σ (pre ++ post) ++ f.side.subst σ).map Prod.snd) := by
  have h1 : SideOK (e.side.map Prod.snd) := by
    obtain ⟨g, hg, π, _, rfl⟩ := he
    have : (g.rename π).side.map Prod.snd = (g.side.map Prod.snd).map (Term.subst (Term.ren π)) := by
      simp [EFact.rename, Side.rename]
    rw [this]; exact (hinv.2.2 g hg).rename π
  rw [hside] at h1
  rw [List.map_append, side_subst_snd, side_subst_snd]
  refine sideOK_solve (solved_shapeA hinv hf hs) (fun t ht => h1 t ?_) (h1 s (by simp)) hsv
    hσ.symm fun v hv hl => hdisj v ?_ hv
  · simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at ht ⊢
    rcases ht with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · obtain ⟨t, ht, hvt⟩ := hl
    refine Or.inr (Or.inr ?_)
    rw [hside]
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨(Y, t), by simp, Or.inr hvt⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
      refine ⟨p, ?_, Or.inr hvt⟩
      simp only [List.mem_append, List.mem_cons] at hp ⊢
      rcases hp with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

theorem inv_reachA (hsig : HSig sig) {ch : RecipeChoice Add} {kb₀ kb : KB Add}
    (hinit : Init ch sig ϕ kb₀) (hsat : SatStar Radd ch kb₀ kb) : AInv sig ϕ kb := by
  induction hsat with
  | refl => exact inv_initA hinit
  | tail a hs ih =>
    have hwf := reachable_wf hinit (.tail a hs)
    have hvk := reachable_varsOK hinit (.tail a hs)
    have hcov := reachable_covered hinit a
    cases hs with
    | narrowing f hf hs C t hft htv l r hlr σ hσ hd hu =>
      exact inv_updateA ih hu hwf hvk (goodA_narrowing hsig ih hcov hf hs hft htv hlr hσ hd)
    | fSolving f₁ f₂ h₁ h₂ hs₂ pre post X u hside _ huv σ hσ hd hu =>
      exact inv_updateA ih hu hwf hvk (goodA_fSolving hsig ih hcov h₁ h₂ hs₂ hside huv hσ hd)
    | unifying f₁ f₂ h₁ h₂ hs₁ hs₂ σ hσ hd =>
      refine ⟨ih.1, ih.2.1, fun e he => ?_⟩
      rcases List.mem_cons.1 he with rfl | he
      · exact sideOK_unify (solved_shapeA ih h₁ hs₁) (solved_shapeA ih h₂ hs₂) hσ hd
      · exact ih.2.2 e he
    | eSolving e f he hf hs pre post Y s hside _ hsv σ hσ hd =>
      refine ⟨ih.1, ih.2.1, fun e' he' => ?_⟩
      rcases List.mem_cons.1 he' with rfl | he'
      · exact sideOK_eSolving ih he hf hs hside hsv hσ hd
      · exact ih.2.2 e' he'

/-! ### The measure -/

/-- Solving `X ▷ u` (`u` ground) with a type 3 fact decreases the measure. -/
theorem measure_t3 {pre post : Side Add} {X : Nat} {u : Term Add} {f : DFact Add}
    {σ : Nat → Term Add} {n : Nat} {t : Term Add} {x' : Nat} (hug : u.Ground)
    (h3 : f.t = plusT (iterS n (.var x')) t) (htg : t.Ground) (h4 : f.side.map Prod.snd = [.var x'])
    (hσ : IsMGU σ f.t u) (hdisj : ∀ y, f.Vars y → ¬ listVars (u :: (pre ++ post).map Prod.snd) y) :
    LexLt (sideMeasure (Side.subst σ (pre ++ post) ++ f.side.subst σ))
      (sideMeasure (pre ++ (X, u) :: post)) := by
  rw [sideMeasure_split]
  obtain ⟨P, hP⟩ : ∃ P, P = (pre ++ post).map Prod.snd := ⟨_, rfl⟩
  rw [← hP] at hdisj ⊢
  have hfix : ∀ t ∈ P, t.subst σ = t := fun t ht =>
    (Term.subst_congr (τ := Term.idS) fun v hv => hσ.2.2.1 v
      (fun h => hdisj v (Or.inr (Or.inl h)) ⟨t, List.mem_cons_of_mem _ ht, hv⟩)
      (Term.ground_noVars hug v)).trans (Term.subst_id t)
  have hu : u = plusT (iterS n (σ x')) t := by
    rw [← Term.subst_ground hug σ, ← hσ.1, h3, plus_subst_ground htg, Term.subst_var]
  have hgx : (σ x').Ground := by
    have : (f.t.subst σ).Ground := by rw [hσ.1, Term.subst_ground hug]; exact hug
    exact ground_of_subst this (by rw [h3]; exact (vars_plus htg x' x').2 rfl)
  have hN : (Side.subst σ (pre ++ post) ++ f.side.subst σ).map Prod.snd = P ++ [σ x'] := by
    rw [List.map_append, side_subst_snd, side_subst_snd, h4, ← hP]
    congr 1
    · conv => rhs; rw [← List.map_id P]
      exact List.map_congr_left fun t ht => hfix t ht
    · simp
  simp only [sideMeasure, termMeasure, hN]
  right
  refine ⟨varCount_congr fun z => ?_, ?_⟩
  · rw [listVars_cons]
    constructor
    · rintro ⟨s, hs, hz⟩
      rcases List.mem_append.1 hs with hs | hs
      · exact Or.inr ⟨s, hs, hz⟩
      · rw [List.mem_singleton] at hs; subst hs; exact absurd hz (Term.ground_noVars hgx z)
    · rintro (hz | ⟨s, hs, hz⟩)
      · exact absurd hz (Term.ground_noVars hug z)
      · exact ⟨s, List.mem_append_left _ hs, hz⟩
  · have : u.size = 1 + (n + (σ x').size) + t.size := by
      rw [hu]; simp [Term.size, size_iterS]; omega
    simp only [sizeSum, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    omega

/-- Solving a side condition (ground or `sᵏ(x)`) with a solved fact decreases the measure. -/
theorem measure_solveA {kb : KB Add} (hinv : AInv sig ϕ kb) {f : DFact Add}
    (hf : MemRen f kb.facts) (hs : f.Solved) {pre post : Side Add} {X : Nat} {u : Term Add}
    {σ : Nat → Term Add} (hσ : IsMGU σ f.t u) (hu : ∀ x, u ≠ .var x) (hok : OkTerm u)
    (hdisj : ∀ y, f.Vars y → ¬ listVars (u :: (pre ++ post).map Prod.snd) y) :
    LexLt (sideMeasure (Side.subst σ (pre ++ post) ++ f.side.subst σ))
      (sideMeasure (pre ++ (X, u) :: post)) := by
  rcases solved_shapeA hinv hf hs with ⟨h1, h2, _⟩ | ⟨g, ys, _, hnd, _, h3, h4⟩ |
    ⟨n, t, x', h3, h4, hw, _⟩
  · rw [h1]
    simpa [Side.subst] using measure_type1 (pre := pre) (post := post) (X := X) h2.ground hσ hu
  · rw [h3] at hσ
    refine measure_type2 hnd (fun y hy => hdisj y (Or.inr (Or.inl ?_))) hσ hu h4
    rw [h3]; exact Term.occ_app.2 ⟨_, List.mem_map_of_mem hy, .here⟩
  · rcases hok with hug | ⟨k, y, rfl⟩
    · exact measure_t3 hug h3 hw.of_iterS.ground h4 hσ hdisj
    · cases k with
      | zero => exact absurd rfl (hu y)
      | succ k =>
        have e := hσ.1
        rw [h3, iterS_succ] at e
        simp at e

theorem ok_of_fside {kb : KB Add} (hinv : AInv sig ϕ kb) {f₁ : DFact Add}
    (h₁ : MemRen f₁ kb.facts) {pre post : Side Add} {X : Nat} {u : Term Add}
    (hside : f₁.side = pre ++ (X, u) :: post) (huv : ∀ x, u ≠ .var x) : OkTerm u := by
  obtain ⟨x, hx, α, _, rfl⟩ := h₁
  have hxs : ¬ x.Solved := fun h => by
    obtain ⟨y, hy⟩ := Side.solved_rename' h α (X, u) (by
      rw [show (x.rename α).side = x.side.rename α from rfl] at hside; rw [hside]; simp)
    exact huv y hy
  have h1 := (hinv.2.1 x hx hxs).2.rename α
  rw [← rename_snd, hside] at h1
  exact h1 u (by simp)

theorem ok_of_eside {kb : KB Add} (hinv : AInv sig ϕ kb) {e : EFact Add}
    (he : EMemRen e kb.eqs) {pre post : Side Add} {Y : Nat} {s : Term Add}
    (hside : e.side = pre ++ (Y, s) :: post) : OkTerm s := by
  obtain ⟨g, hg, π, _, rfl⟩ := he
  have h1 := (hinv.2.2 g hg).rename π
  have : (g.rename π).side.map Prod.snd = (g.side.map Prod.snd).map (Term.subst (Term.ren π)) := by
    simp [EFact.rename, Side.rename]
  rw [← this, hside] at h1
  exact h1 s (by simp)

/-- Strips `n` symbols `s`. -/
def unS : Nat → Term Add → Term Add
  | 0, t => t
  | n + 1, .app .s [a] => unS n a
  | _ + 1, t => t

theorem unS_iterS (n : Nat) (t : Term Add) : unS n (iterS n t) = t := by
  induction n with
  | zero => rfl
  | succ n ih => simp [unS, ih]

def t3Of (w : Term Add) : List (Proj Add) :=
  (List.range (w.size + 1)).map fun n => ⟨plusT (iterS n (.var 0)) (unS n w), [.var 0]⟩

/-- `Q(ϕ)` for `E_add`: the projections of the solved facts. -/
noncomputable def QAdd (sig : Signature Add) (ϕ : Frame Add) : List (Proj Add) :=
  let L := Classical.choose (extSubtermFrame_finite Radd_terminating ϕ)
  L.map (fun t => ⟨t, []⟩) ++ sig.syms.map (fun g => symProj g (sig.ar g)) ++ L.flatMap t3Of

end CK.AddT

namespace CK.Examples

open CK.AddT

/-- **Section 5.2.5** (Lemma 14 and Proposition 3): the saturation terminates for addition
(assuming, as the paper does, that `s` and `plus` are in the signature). -/
theorem add_terminates (sig : Signature Add) (ch : RecipeChoice Add) (huni : Uniform ch)
    (hsig : HSig sig) : SatTerminates Radd ch sig := by
  have hL : ∀ ϕ : Frame Add, ∀ v, ExtSubtermFrame Radd ϕ v →
      v ∈ Classical.choose (extSubtermFrame_finite Radd_terminating ϕ) := fun ϕ =>
    Classical.choose_spec (extSubtermFrame_finite Radd_terminating ϕ)
  refine proposition3 Radd ch sig huni (fun ϕ => QAdd sig ϕ) (fun f => sideMeasure f.side)
    (fun e => sideMeasure e.side) LexLt LexLt lexLt_wf lexLt_wf
    (fun f π hπ => sideMeasure_rename hπ f.side) (fun e π hπ => sideMeasure_rename hπ e.side)
    ?_ ?_ ?_
  · intro ϕ kb₀ kb hinit hsat f hf hs
    rcases (inv_reachA hsig hinit hsat).1 f hf hs with ⟨h1, h2⟩ | ⟨g, hg, hq⟩ |
      ⟨n, t, x, ht, hside, hw⟩
    · have : f.proj = ⟨f.t, []⟩ := by simp [DFact.proj, h1]
      rw [this]
      exact ⟨_, by simp only [QAdd, List.mem_append]; exact Or.inl (Or.inl
        (List.mem_map_of_mem (hL ϕ _ h2))), Proj.Equiv.refl _⟩
    · exact ⟨_, by simp only [QAdd, List.mem_append]; exact Or.inl (Or.inr
        (List.mem_map_of_mem hg)), hq⟩
    · have htg := hw.of_iterS.ground
      refine ⟨⟨plusT (iterS n (.var 0)) t, [.var 0]⟩, by
        simp only [QAdd, List.mem_append]
        refine Or.inr (List.mem_flatMap.2 ⟨_, hL ϕ _ hw, ?_⟩)
        simp only [t3Of, List.mem_map, List.mem_range]
        exact ⟨n, by rw [size_iterS]; omega, by rw [unS_iterS]⟩,
        swap 0 x, swap_bij 0 x, ?_⟩
      have : f.proj = ⟨plusT (iterS n (.var x)) t, [.var x]⟩ := by simp [DFact.proj, ht, hside]
      rw [this]
      simp [Term.subst_ground htg, iterS_subst, Term.ren, swap]
  · intro ϕ kb₀ kb hinit hsat f₁ f₀ hi
    obtain ⟨f₂, pre, post, X, u, σ, h₁, h₂, hs₂, hside, _, hu, hσ, hd, rfl⟩ := hi
    have hinv := inv_reachA hsig hinit hsat
    show LexLt (sideMeasure _) (sideMeasure f₁.side)
    rw [hside]
    exact measure_solveA hinv h₂ hs₂ hσ hu (ok_of_fside hinv h₁ hside hu) fun y hy hl =>
      hd y (by
        obtain ⟨p, hp, h⟩ := side_vars_of_listVars hside hl
        exact Or.inr (Or.inr ⟨p, hp, Or.inr h⟩)) hy
  · intro ϕ kb₀ kb hinit hsat e₁ e₀ hi
    obtain ⟨f, pre, post, Y, s, σ, he, hf, hs, hside, _, hsv, hσ, hd, rfl⟩ := hi
    have hinv := inv_reachA hsig hinit hsat
    show LexLt (sideMeasure _) (sideMeasure e₁.side)
    rw [hside]
    exact measure_solveA hinv hf hs hσ.symm hsv (ok_of_eside hinv he hside) fun y hy hl =>
      hd y (by
        obtain ⟨p, hp, h⟩ := side_vars_of_listVars hside hl
        exact Or.inr (Or.inr ⟨p, hp, Or.inr h⟩)) hy

end CK.Examples
