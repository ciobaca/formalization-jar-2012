import ComputingKnowledge.SubtermConvergent
import ComputingKnowledge.Examples

/-!
# Section 5.2.2 — Termination for malleable encryption (Lemma 11, Appendix B.2)

`E_mal` is not subterm convergent: the rule `mal(enc(x, y), z) → enc(z, y)` creates the
unsolved facts `[enc(z, y) | enc(x, y), z]` (type 5 of the paper) and, once `enc(x, y)` is
solved by a fact `[enc(t', t) | ∅]`, the solved facts `[enc(x, t) | x]` (type 3).

`Q(ϕ)` contains the projections of types 1–3; the measure is the one of Section 5.2.  The
invariant on unsolved facts extends the one used for subterm convergent theories: public
contexts may also use `enc(·, t)` when a fact `[enc(x, t) | x]` is in the knowledge base.
-/

namespace CK

variable {F : Type}

open Classical

theorem Term.vars_subst {t : Term F} {σ : Nat → Term F} {z : Nat} :
    (t.subst σ).vars z ↔ ∃ v, t.vars v ∧ (σ v).vars z := by
  unfold Term.vars Term.subst
  rw [Term.occ_bind]
  constructor
  · rintro ⟨b, hb, hz⟩
    cases b with
    | var v => exact ⟨v, hb, hz⟩
    | name n => simp at hz
    | param w => simp at hz
  · rintro ⟨v, hv, hz⟩; exact ⟨_, hv, hz⟩

/-- Solving `X ▷ g(a, b)` with a fact `[g(x', u) | x']` (`u` ground) decreases the measure. -/
theorem measure_type3 {pre post : Side F} {X : Nat} {t₁ : Term F} {σ : Nat → Term F} {g : F}
    {x' : Nat} {u : Term F} (hu : u.Ground)
    (hdisj : ¬ listVars (t₁ :: (pre ++ post).map Prod.snd) x')
    (hσ : IsMGU σ (.app g [.var x', u]) t₁) (ht : ∀ x, t₁ ≠ .var x) {Δ₂ : Side F}
    (hΔ₂ : Δ₂.map Prod.snd = [.var x']) :
    LexLt (sideMeasure (Side.subst σ (pre ++ post) ++ Δ₂.subst σ))
      (sideMeasure (pre ++ (X, t₁) :: post)) := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, t₁ = .app g [a, b] := by
    have h1 := hσ.1
    cases t₁ with
    | atom q => cases q with
      | var x => exact absurd rfl (ht x)
      | name n => simp at h1
      | param w => simp at h1
    | app h ts =>
      simp only [Term.subst_app, Term.app.injEq] at h1
      obtain ⟨rfl, h2⟩ := h1
      rcases ts with _ | ⟨a, _ | ⟨b, _ | ⟨c, ts⟩⟩⟩
      · simp at h2
      · simp at h2
      · exact ⟨a, b, rfl⟩
      · simp at h2
  rw [sideMeasure_split]
  obtain ⟨P, hP⟩ : ∃ P, P = (pre ++ post).map Prod.snd := ⟨_, rfl⟩
  rw [← hP] at hdisj ⊢
  have hxa : ¬ a.vars x' := fun h =>
    hdisj ⟨_, List.mem_cons_self .., Term.occ_app.2 ⟨a, by simp, h⟩⟩
  have hxb : ¬ b.vars x' := fun h =>
    hdisj ⟨_, List.mem_cons_self .., Term.occ_app.2 ⟨b, by simp, h⟩⟩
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
      listVars (.app g [a, b] :: P) z ∧ ¬ b.vars z := by
    intro z ⟨t, ht, hz⟩
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨t, htP, rfl⟩ := List.mem_map.1 ht
      exact ⟨⟨t, List.mem_cons_of_mem _ htP, (hτvars t z hz).1⟩, (hτvars t z hz).2⟩
    · rw [List.mem_singleton] at ht; subst ht
      exact ⟨⟨_, List.mem_cons_self .., Term.occ_app.2 ⟨a, by simp, (hτvars a z hz).1⟩⟩,
        (hτvars a z hz).2⟩
  by_cases hex : ∃ v, b.vars v
  · obtain ⟨v, hv⟩ := hex
    left
    exact varCount_lt (fun z hz => (hsub z hz).1)
      ⟨_, List.mem_cons_self .., Term.occ_app.2 ⟨b, by simp, hv⟩⟩ fun h => (hsub v h).2 hv
  · have hτid : ∀ t : Term F, t.subst τ = t := fun t =>
      (Term.subst_congr fun v _ => hτout v fun h => hex ⟨v, h⟩).trans (Term.subst_id t)
    have hle := varCount_le (fun z hz => (hsub z hz).1)
    have hPτ : P.map (Term.subst τ) = P := by
      conv => rhs; rw [← List.map_id P]
      exact List.map_congr_left fun t _ => hτid t
    have hsz : sizeSum (P.map (Term.subst τ) ++ [a.subst τ]) <
        (Term.app g [a, b]).size + sizeSum P := by
      rw [hPτ, hτid a]
      simp only [sizeSum, List.map_append, List.sum_append, Term.size]
      simp; omega
    rcases Nat.lt_or_eq_of_le hle with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hsz⟩

theorem side_singleton {Δ : Side F} {t : Term F} (h : Δ.map Prod.snd = [t]) :
    ∃ X, Δ = [(X, t)] := by
  rcases Δ with _ | ⟨⟨X, t'⟩, _ | ⟨q, Δ⟩⟩
  · simp at h
  · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    exact ⟨X, by rw [h]⟩
  · simp at h

theorem list_eq_singleton {l : List (Nat × Term F)} {p : Nat × Term F}
    (hd : (l.map Prod.fst).Nodup) (hp : p ∈ l) (hall : ∀ q ∈ l, q = p) : l = [p] := by
  rcases l with _ | ⟨q, _ | ⟨q', l⟩⟩
  · simp at hp
  · rw [hall q (by simp)]
  · exfalso
    have h1 := hall q (by simp)
    have h2 := hall q' (by simp)
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, List.mem_map] at hd
    exact hd.1 (Or.inl (by rw [h1, h2]))

theorem var_of_subst_var {t : Term F} {θ : Nat → Term F} {v : Nat}
    (h : t.subst θ = .var v) : ∃ z, t = .var z := by
  cases t with
  | atom q => cases q with
    | var z => exact ⟨z, rfl⟩
    | name n => simp at h
    | param w => simp at h
  | app g ts => simp at h

theorem solved_of_snd {Δ : Side F} {x : Nat} (h : Δ.map Prod.snd = [.var x]) : Δ.Solved := by
  obtain ⟨X, rfl⟩ := side_singleton h
  intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact ⟨x, rfl⟩

end CK

namespace CK.Examples

open CK

/-! ### `R_mal` terminates -/

theorem size_fill_lt (C : Ctx Mal) {u v : Term Mal} (h : v.size < u.size) :
    (C.fill v).size < (C.fill u).size := by
  induction C with
  | hole => exact h
  | app f pre C post ih =>
    simp only [Ctx.fill, Term.size, List.map_append, List.map_cons, List.sum_append,
      List.sum_cons]
    omega

theorem step_size {u v : Term Mal} (h : Step Rmal u v) : v.size < u.size := by
  cases h with
  | mk C l r σ hlr =>
    apply size_fill_lt
    simp only [Rmal, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlr
    rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [dec, enc, Term.size]; omega
    · simp [mal, enc, Term.size]; omega

theorem Rmal_terminating : Terminating Rmal :=
  Subrelation.wf (fun h => step_size h) (InvImage.wf Term.size Nat.lt_wfRel.wf)

/-! ### Public contexts with `enc(·, t)` -/

variable (sig : Signature Mal) (ϕ : Frame Mal)

/-- `f` is a fact of type 3: `[enc(x, u) | x]` with `enc(t', u) ∈ st_{R_E}(ϕ)`. -/
def T3 (f : DFact Mal) (u : Term Mal) : Prop :=
  ∃ x, f.t = enc (.var x) u ∧ f.side.map Prod.snd = [.var x] ∧
    ∃ t', ExtSubtermFrame Rmal ϕ (enc t' u)

/-- `[enc(x, u) | x]` is in `Fs`. -/
def E3 (Fs : List (DFact Mal)) (u : Term Mal) : Prop := ∃ f ∈ Fs, T3 ϕ f u

/-- `D[t₁, …, tₙ]` for a public context `D` that may also use `enc(·, u)` for `u ∈ E`. -/
inductive BuiltM (T E : Term Mal → Prop) : Term Mal → Prop
  | base {t : Term Mal} : T t → BuiltM T E t
  | app (g : Mal) (ts : List (Term Mal)) : g ∈ sig.syms → ts.length = sig.ar g →
      (∀ t ∈ ts, BuiltM T E t) → BuiltM T E (.app g ts)
  | enc3 {s u : Term Mal} : E u → BuiltM T E s → BuiltM T E (enc s u)

variable {sig ϕ}

theorem BuiltM.mono {T T' E E' : Term Mal → Prop} (hT : ∀ t, T t → T' t) (hE : ∀ u, E u → E' u)
    {v : Term Mal} (hv : BuiltM sig T E v) : BuiltM sig T' E' v := by
  induction hv with
  | base ht => exact .base (hT _ ht)
  | app g ts hg hl _ ih => exact .app g ts hg hl ih
  | enc3 hu _ ih => exact .enc3 (hE _ hu) ih

theorem BuiltM.subst {T T' E : Term Mal → Prop} {σ : Nat → Term Mal}
    (h : ∀ t, T t → BuiltM sig T' E (t.subst σ)) (hE : ∀ u, E u → u.Ground) {v : Term Mal}
    (hv : BuiltM sig T E v) : BuiltM sig T' E (v.subst σ) := by
  induction hv with
  | base ht => exact h _ ht
  | app g ts hg hl _ ih =>
    rw [Term.subst_app]
    exact .app g _ hg (by simpa using hl) fun t ht => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht; exact ih u hu
  | @enc3 s u hu _ ih =>
    have : (enc s u).subst σ = enc (s.subst σ) u := by
      simp [enc, Term.subst_ground (hE u hu)]
    rw [this]; exact .enc3 hu ih

theorem BuiltM.sub {T E : Term Mal → Prop} {v w : Term Mal} (hw : BuiltM sig T E w)
    (h : Sub v w) : BuiltM sig T E v ∨ ∃ τ, (T τ ∨ E τ) ∧ Sub v τ := by
  induction hw with
  | base ht => exact Or.inr ⟨_, Or.inl ht, h⟩
  | app g ts hg hl hts ih =>
    rcases h.cases with rfl | ⟨t, ht, hs⟩
    · exact Or.inl (.app g ts hg hl hts)
    · exact ih t ht hs
  | @enc3 s u hu hs ih =>
    rcases Sub.cases (f := Mal.enc) (ts := [s, u]) h with e | ⟨t, ht, hst⟩
    · exact Or.inl (e ▸ .enc3 hu hs)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact ih hst
      · exact Or.inr ⟨_, Or.inr hu, hst⟩

theorem T3.ground {f : DFact Mal} {u : Term Mal} (h : T3 ϕ f u) : u.Ground := by
  obtain ⟨_, _, _, t', ht'⟩ := h
  exact ht'.ground.sub (Sub.arg (f := Mal.enc) (ts := [t', u]) (by simp))

theorem T3.ext {f : DFact Mal} {u : Term Mal} (h : T3 ϕ f u) : ExtSubtermFrame Rmal ϕ u := by
  obtain ⟨_, _, _, t', ht'⟩ := h
  exact ht'.sub (Sub.arg (f := Mal.enc) (ts := [t', u]) (by simp))

theorem E3.ground {Fs : List (DFact Mal)} {u : Term Mal} (h : E3 ϕ Fs u) : u.Ground :=
  let ⟨_, _, h⟩ := h; h.ground

theorem E3.mono {Fs Fs' : List (DFact Mal)} (hsub : ∀ f ∈ Fs, f ∈ Fs') {u : Term Mal}
    (h : E3 ϕ Fs u) : E3 ϕ Fs' u :=
  let ⟨f, hf, h⟩ := h; ⟨f, hsub f hf, h⟩

/-- With a fact `[enc(x, u) | x]`, `enc(s, u)` is generated when `s` is. -/
theorem gen_enc3 {Fs : List (DFact Mal)} {u s : Term Mal} (h : E3 ϕ Fs u)
    (hs : Generated Fs s) : Generated Fs (enc s u) := by
  obtain ⟨f, hf, h3⟩ := h
  have hu := h3.ground
  obtain ⟨x, ht, hside, _⟩ := h3
  obtain ⟨X, hX⟩ := side_singleton hside
  obtain ⟨N, hN⟩ := hs
  have hsol : f.Solved := by rw [DFact.Solved, hX]; intro p hp; simp at hp; subst hp; exact ⟨x, rfl⟩
  have := Gen.fact f hf hsol (fun v => if v = x then s else .var v)
    (fun Y => if Y = X then N else .var Y) Term.idS (fun Y hY => by
      have : Y ≠ X := fun e => hY (X, .var x) (by rw [hX]; simp) e.symm
      simp only [this, if_false]; exact Gen.var Y)
    (fun p hp => by
      rw [hX] at hp; simp only [List.mem_singleton] at hp; subst hp
      simpa using hN)
  rw [ht] at this
  have e : (enc (Term.var x) u).subst (fun v => if v = x then s else .var v) = enc s u := by
    simp [enc, Term.subst_ground hu]
  rw [e] at this
  exact ⟨_, this⟩

theorem gen_builtM {kb : KB Mal} (hcov : ∀ f ∈ initFacts sig ϕ, Covered kb f)
    {T : Term Mal → Prop} (hT : ∀ τ, T τ → Generated kb.facts τ) {v : Term Mal}
    (hv : BuiltM sig T (E3 ϕ kb.facts) v) : Generated kb.facts v := by
  induction hv with
  | base ht => exact hT _ ht
  | app f ts hf hl _ ih => exact gen_app hcov hf hl ih
  | enc3 hu _ ih => exact gen_enc3 hu ih

/-! ### The invariant of Lemma 11 -/

variable (sig ϕ)

/-- Type 5: `[enc(z, y) | enc(x, y), z]`. -/
def T5 (f : DFact Mal) : Prop :=
  ∃ x y z : Nat, x ≠ y ∧ z ≠ x ∧ z ≠ y ∧ f.t = enc (.var z) (.var y) ∧
    f.side.map Prod.snd = [enc (.var x) (.var y), .var z]

/-- The invariant on unsolved facts. -/
def UInv (Fs : List (DFact Mal)) (f : DFact Mal) : Prop :=
  (∃ w, BuiltM sig (Leaf Rmal ϕ Fs (f.side.map Prod.snd)) (E3 ϕ Fs) w ∧ Sub f.t w) ∨
  ExtSubtermFrame Rmal ϕ f.t ∨ T5 f

/-- The invariant of Lemma 11: solved facts have type 1, 2 or 3. -/
def MInv (Fs : List (DFact Mal)) : Prop :=
  (∀ f ∈ Fs, f.Solved → (f.side = [] ∧ ExtSubtermFrame Rmal ϕ f.t) ∨
      (∃ g ∈ sig.syms, Proj.Equiv (symProj g (sig.ar g)) f.proj) ∨ ∃ u, T3 ϕ f u) ∧
  (∀ f ∈ Fs, ¬ f.Solved → UInv sig ϕ Fs f)

/-- What we show of a fact produced by Narrowing or F-Solving. -/
def GoodM (Fs : List (DFact Mal)) (f₀ : DFact Mal) : Prop :=
  (f₀.Solved → Generated Fs f₀.t ∨ ExtSubtermFrame Rmal ϕ f₀.t ∨
      ∃ x u, f₀.t = enc (.var x) u ∧ ∃ t', ExtSubtermFrame Rmal ϕ (enc t' u)) ∧
  (¬ f₀.Solved → UInv sig ϕ Fs f₀)

variable {sig ϕ}

theorem UInv.mono {Fs Fs' : List (DFact Mal)} (hsub : ∀ f ∈ Fs, f ∈ Fs') {f : DFact Mal}
    (h : UInv sig ϕ Fs f) : UInv sig ϕ Fs' f := by
  rcases h with ⟨w, hw, hs⟩ | h | h
  · exact Or.inl ⟨w, hw.mono (fun τ hτ => hτ.mono hsub) (fun u hu => hu.mono hsub), hs⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem goodM_of_pre {kb : KB Mal} (hcov : ∀ f ∈ initFacts sig ϕ, Covered kb f) {f₀ : DFact Mal}
    (h : ∃ w, BuiltM sig (Leaf Rmal ϕ kb.facts (f₀.side.map Prod.snd)) (E3 ϕ kb.facts) w ∧
      Sub f₀.t w) :
    GoodM sig ϕ kb.facts f₀ := by
  refine ⟨fun hs => ?_, fun _ => Or.inl h⟩
  obtain ⟨w, hw, hsub⟩ := h
  have hleaf : ∀ τ, Leaf Rmal ϕ kb.facts (f₀.side.map Prod.snd) τ →
      (∃ x, τ = .var x) ∨ (ExtSubtermFrame Rmal ϕ τ ∧ Generated kb.facts τ) := by
    rintro τ (hτ | hτ)
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hτ; exact Or.inl (hs p hp)
    · exact Or.inr hτ
  rcases hw.sub hsub with hb | ⟨τ, hτ | hτ, hs'⟩
  · left
    refine gen_builtM hcov (fun τ hτ => ?_) hb
    rcases hleaf τ hτ with ⟨x, rfl⟩ | ⟨_, hg⟩
    · exact ⟨_, .var x⟩
    · exact hg
  · rcases hleaf τ hτ with ⟨x, rfl⟩ | ⟨he, _⟩
    · left; rw [Sub.atom hs']; exact ⟨_, .var x⟩
    · right; left; exact he.sub hs'
  · right; left
    obtain ⟨_, _, h3⟩ := hτ
    exact h3.ext.sub hs'

theorem goodM_of_ext {Fs : List (DFact Mal)} {f₀ : DFact Mal}
    (h : ExtSubtermFrame Rmal ϕ f₀.t) : GoodM sig ϕ Fs f₀ :=
  ⟨fun _ => Or.inr (Or.inl h), fun _ => Or.inr (Or.inl h)⟩

theorem inv_updateM {ch : RecipeChoice Mal} {kb kb' : KB Mal} {f₀ : DFact Mal}
    (hinv : MInv sig ϕ kb.facts) (hu : Update ch kb f₀ kb') (hwf : kb'.WF)
    (hvk : kb'.VarsOK) (hg : GoodM sig ϕ kb.facts f₀) : MInv sig ϕ kb'.facts := by
  have hle := hu.le
  have mono : ∀ f ∈ kb.facts, ¬ f.Solved → UInv sig ϕ kb'.facts f := fun f hf hs =>
    (hinv.2 f hf hs).mono hle.1
  cases hu with
  | useful hs hng f' hc =>
    refine ⟨fun f hf hfs => ?_, fun f hf hfs => ?_⟩
    · rcases List.mem_cons.1 hf with rfl | hf
      · have ht : f.t = f₀.t := Star.canon_t hc.1
        have hcan := hwf.canon f (List.mem_cons_self ..) hfs
        rcases (hg.1 hs).resolve_left hng with he | ⟨x, u, hxu, t', he⟩
        · left
          refine ⟨?_, ht ▸ he⟩
          cases hside : f.side with
          | nil => rfl
          | cons p rest =>
            obtain ⟨x, _, hxt⟩ := hcan.2.1 p (by rw [hside]; exact List.mem_cons_self ..)
            rw [ht] at hxt
            obtain ⟨n, hn⟩ := he.ground _ hxt; cases hn
        · right; right
          have hug : u.Ground := he.ground.sub (Sub.arg (f := Mal.enc) (ts := [t', u]) (by simp))
          rw [hxu] at ht
          have htv : ∀ z, f.t.vars z → z = x := by
            intro z hz
            rw [ht] at hz
            simp only [enc, Term.vars, Term.occ_app, List.mem_cons, List.not_mem_nil,
              or_false] at hz
            obtain ⟨t, rfl | rfl, hz⟩ := hz
            · simpa using hz
            · exact absurd hz (Term.ground_noVars hug z)
          obtain ⟨p, hp, hpx⟩ := hvk f (List.mem_cons_self ..) x (by
            rw [ht]; exact Term.occ_app.2 ⟨_, by simp, .here⟩)
          obtain ⟨y, hy, _⟩ := hcan.2.1 p hp
          rw [hy] at hpx
          simp only [Term.vars, Term.occ_atom, Atom.var.injEq] at hpx
          subst hpx
          have hall : ∀ q ∈ f.side, q = p := by
            intro q hq
            obtain ⟨z, hz, hzt⟩ := hcan.2.1 q hq
            have := htv z hzt; subst this
            have h1 := hcan.2.2 q hq p hp (by rw [hz, hy])
            exact Prod.ext h1 (by rw [hz, hy])
          have hsingle := list_eq_singleton (hwf.distinct f (List.mem_cons_self ..)) hp hall
          exact ⟨u, x, ht, by rw [hsingle, List.map_singleton, hy], t', he⟩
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

/-- The shape of a solved fact (of type 1, 2 or 3). -/
theorem solved_shapeM {Fs : List (DFact Mal)} (hinv : MInv sig ϕ Fs) {f : DFact Mal}
    (hf : MemRen f Fs) (hs : f.Solved) :
    (f.side = [] ∧ ExtSubtermFrame Rmal ϕ f.t ∧ Generated Fs f.t) ∨
    (∃ g ∈ sig.syms, ∃ ys : List Nat, ys.Nodup ∧ ys.length = sig.ar g ∧
      f.t = .app g (ys.map Term.var) ∧ f.side.map Prod.snd = ys.map Term.var) ∨
    ∃ x u, f.t = enc (.var x) u ∧ f.side.map Prod.snd = [.var x] ∧ u.Ground ∧
      ExtSubtermFrame Rmal ϕ u ∧ E3 ϕ Fs u := by
  obtain ⟨x, hx, β, hβ, rfl⟩ := hf
  have hxs : x.Solved := Side.solved_rename hs
  rcases hinv.1 x hx hxs with ⟨h1, h2⟩ | ⟨g, hg, hq⟩ | ⟨u, h3⟩
  · left
    have ht : (x.rename β).t = x.t := Term.subst_ground h2.ground _
    refine ⟨by simp [DFact.rename, Side.rename, h1], ht ▸ h2, ht ▸ ⟨x.R.subst Term.idS, ?_⟩⟩
    have := Gen.fact x hx hxs Term.idS Term.idS Term.idS (fun X _ => Gen.var X) (by simp [h1])
    simpa only [Term.subst_id] using this
  · right; left
    obtain ⟨ys, h1, h2, h3, h4⟩ := symProj_equiv (hq.trans (proj_rename hβ x))
    exact ⟨g, hg, ys, h1, h2, h3, h4⟩
  · right; right
    have hug := h3.ground
    have hue := h3.ext
    have h3' := h3
    obtain ⟨z, ht, hside, _⟩ := h3
    refine ⟨β z, u, ?_, ?_, hug, hue, x, hx, h3'⟩
    · show x.t.subst (Term.ren β) = _
      rw [ht]; simp [enc, Term.subst_ground hug, Term.ren]
    · show (x.side.rename β).map Prod.snd = _
      have : (x.side.rename β).map Prod.snd = (x.side.map Prod.snd).map (Term.subst (Term.ren β)) := by
        simp [Side.rename]
      rw [this, hside]; simp [Term.ren]

theorem T5.rename {f : DFact Mal} (h : T5 f) {α : Nat → Nat} (hα : Bijective α) :
    T5 (f.rename α) := by
  obtain ⟨x, y, z, h1, h2, h3, ht, hs⟩ := h
  refine ⟨α x, α y, α z, fun e => h1 (hα.injective e), fun e => h2 (hα.injective e),
    fun e => h3 (hα.injective e), ?_, ?_⟩
  · show f.t.subst (Term.ren α) = _
    rw [ht]; simp [enc, Term.ren]
  · have : (f.side.rename α).map Prod.snd =
        (f.side.map Prod.snd).map (Term.subst (Term.ren α)) := by simp [Side.rename]
    show (f.side.rename α).map Prod.snd = _
    rw [this, hs]; simp [enc, Term.ren]

theorem goodM_narrowing {kb : KB Mal} (hinv : MInv sig ϕ kb.facts)
    (hcov : ∀ f ∈ initFacts sig ϕ, Covered kb f) {f : DFact Mal} (hf : MemRen f kb.facts)
    (hs : f.Solved) {C : Ctx Mal} {t : Term Mal} (hft : f.t = C.fill t)
    (htv : ∀ x, t ≠ .var x) {l r : Term Mal} (hlr : (l, r) ∈ Rmal.rules) {σ : Nat → Term Mal}
    (hσ : IsMGU σ l t) (hdisj : ∀ x, f.Vars x → ¬ l.vars x) :
    GoodM sig ϕ kb.facts ⟨f.R, (C.fill r).subst σ, f.side.subst σ⟩ := by
  rcases solved_shapeM hinv hf hs with ⟨_, h2, _⟩ | ⟨g, hg, ys, hnd, _, h3, h4⟩ |
    ⟨x, u, h3, h4, hug, _, hE3⟩
  · -- type 1: a rewriting step on an extended subterm
    have hgr : (C.fill t).Ground := hft ▸ h2.ground
    have htg : t.Ground := hgr.sub ⟨C, rfl⟩
    have e : l.subst σ = t := hσ.1.trans (Term.subst_ground htg σ)
    have hstep : Step Rmal f.t ((C.fill r).subst σ) := by
      rw [Ctx.subst_fill, Ctx.subst_ground hgr σ, hft]
      have := Step.mk C l r σ hlr
      rwa [e] at this
    apply goodM_of_ext
    obtain ⟨w, hw, he⟩ := h2; exact ⟨w, hw, .step he hstep⟩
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
    simp only [Rmal, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlr
    rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- `dec(enc(x, y), y) → x`: the result is a subterm of a side term
      apply goodM_of_pre hcov
      rw [dec, Term.subst_app, Term.subst_app] at e1
      obtain ⟨-, e2⟩ := Term.app.inj e1
      refine ⟨(enc (.var 0) (.var 1)).subst σ, .base (Or.inl ?_),
        (Sub.arg (f := Mal.enc) (ts := [.var 0, .var 1]) (by simp)).subst σ⟩
      show _ ∈ (f.side.subst σ).map Prod.snd
      rw [hS, ← e2]; simp
    · -- `mal(enc(x, y), z) → enc(z, y)`: a fact of type 5
      rw [mal, Term.subst_app, Term.subst_app] at e1
      obtain ⟨hgm, e2⟩ := Term.app.inj e1
      obtain ⟨y1, y2, rfl⟩ : ∃ y1 y2, ys = [y1, y2] := by
        have := congrArg List.length e2
        simp only [List.length_map, List.length_cons, List.length_nil] at this
        rcases ys with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, ys⟩⟩⟩
        · simp at this
        · simp at this
        · exact ⟨y1, y2, rfl⟩
        · simp at this
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e2
      have hy1 : σ y1 = enc (σ 0) (σ 1) := by
        rw [← Term.subst_var σ y1, ← e2.1]; simp [enc]
      have hy2 : σ y2 = σ 2 := by rw [← Term.subst_var σ y2, ← e2.2]; simp
      have hlv : ∀ v, (mal (enc (.var 0) (.var 1)) (.var 2)).vars v → v = 0 ∨ v = 1 ∨ v = 2 := by
        intro v hv; simp [mal, enc, Term.vars] at hv; omega
      have hl1 : ∀ v, v = 0 ∨ v = 1 ∨ v = 2 → (mal (enc (.var 0) (.var 1)) (.var 2)).vars v := by
        intro v hv
        rcases hv with rfl | rfl | rfl <;> simp [mal, enc, Term.vars]
      have hy1n : y1 ≠ 0 ∧ y1 ≠ 1 ∧ y1 ≠ 2 := by
        have := hyl y1 (by simp)
        refine ⟨fun e => this (hl1 _ (by omega)), fun e => this (hl1 _ (by omega)),
          fun e => this (hl1 _ (by omega))⟩
      have hy2n : y2 ≠ 0 ∧ y2 ≠ 1 ∧ y2 ≠ 2 := by
        have := hyl y2 (by simp)
        refine ⟨fun e => this (hl1 _ (by omega)), fun e => this (hl1 _ (by omega)),
          fun e => this (hl1 _ (by omega))⟩
      have h12 : y1 ≠ y2 := by
        have := hnd; simp at this; exact this
      -- the most general unifier renames `x, y, z` to distinct variables
      let θ : Nat → Term Mal := fun v =>
        if v = y1 then enc (.var 0) (.var 1) else if v = y2 then .var 2 else .var v
      have hθ : (mal (enc (.var 0) (.var 1)) (.var 2)).subst θ =
          (Term.app g ([y1, y2].map Term.var)).subst θ := by
        subst hgm
        have a0 : (0 : Nat) ≠ y1 := fun e => hy1n.1 e.symm
        have a1 : (1 : Nat) ≠ y1 := fun e => hy1n.2.1 e.symm
        have a2 : (2 : Nat) ≠ y1 := fun e => hy1n.2.2 e.symm
        have b0 : (0 : Nat) ≠ y2 := fun e => hy2n.1 e.symm
        have b1 : (1 : Nat) ≠ y2 := fun e => hy2n.2.1 e.symm
        have b2 : (2 : Nat) ≠ y2 := fun e => hy2n.2.2 e.symm
        simp [θ, mal, enc, a0, a1, a2, b0, b1, b2, Ne.symm h12]
      obtain ⟨θ', hθ'⟩ := hσ.2.1 θ (by rw [hθ, ← hft, h3])
      have hθi : ∀ i, i = 0 ∨ i = 1 ∨ i = 2 → θ i = .var i := by
        intro i hi
        have n1 : i ≠ y1 := by rcases hi with rfl | rfl | rfl <;> omega
        have n2 : i ≠ y2 := by rcases hi with rfl | rfl | rfl <;> omega
        show (if i = y1 then _ else if i = y2 then _ else _) = _
        rw [if_neg n1, if_neg n2]
      have hvar : ∀ i, i = 0 ∨ i = 1 ∨ i = 2 → ∃ z, σ i = .var z := fun i hi =>
        var_of_subst_var ((hθ' i).symm.trans (hθi i hi))
      obtain ⟨z0, hz0⟩ := hvar 0 (by omega)
      obtain ⟨z1, hz1⟩ := hvar 1 (by omega)
      obtain ⟨z2, hz2⟩ := hvar 2 (by omega)
      have hne : ∀ i j, i = 0 ∨ i = 1 ∨ i = 2 → j = 0 ∨ j = 1 ∨ j = 2 → σ i = σ j → i = j := by
        intro i j hi hj e
        have := (hθ' i).trans ((congrArg (Term.subst θ') e).trans (hθ' j).symm)
        rw [hθi i hi, hθi j hj] at this
        simpa using this
      have d01 : z0 ≠ z1 := fun e => absurd (hne 0 1 (by omega) (by omega) (by rw [hz0, hz1, e]))
        (by omega)
      have d20 : z2 ≠ z0 := fun e => absurd (hne 2 0 (by omega) (by omega) (by rw [hz0, hz2, e]))
        (by omega)
      have d21 : z2 ≠ z1 := fun e => absurd (hne 2 1 (by omega) (by omega) (by rw [hz1, hz2, e]))
        (by omega)
      have hside : (f.side.subst σ).map Prod.snd = [enc (.var z0) (.var z1), .var z2] := by
        rw [hS]; simp [hy1, hy2, hz0, hz1, hz2]
      refine ⟨fun hsol => ?_, fun _ => Or.inr (Or.inr ⟨z0, z1, z2, d01, d20, d21, ?_, hside⟩)⟩
      · exfalso
        have hm : enc (.var z0) (.var z1) ∈ (f.side.subst σ).map Prod.snd := by rw [hside]; simp
        obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hm
        obtain ⟨v, hv⟩ := hsol p hp
        rw [hv] at hpe; simp [enc] at hpe
      · show (enc (.var 2) (.var 1)).subst σ = _
        simp [enc, hz1, hz2]
  · -- type 3: narrowing inside `u`
    obtain ⟨_, _, _, _, _, t', ht'⟩ := hE3
    rw [h3] at hft
    cases C with
    | hole =>
      exfalso
      simp only [Ctx.fill] at hft
      have e1 := hσ.1
      rw [← hft] at e1
      simp only [Rmal, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlr
      rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [dec, mal, enc] at e1
    | app g pre C' post =>
      simp only [Ctx.fill, enc, Term.app.injEq] at hft
      obtain ⟨rfl, hl⟩ := hft
      rcases pre with _ | ⟨p0, _ | ⟨p1, pre⟩⟩
      · simp only [List.nil_append, List.cons.injEq] at hl
        exact absurd (Sub.atom (show Sub t (Term.var x) from ⟨C', hl.1⟩)) (htv x)
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hl
        obtain ⟨rfl, rfl, hpost⟩ := hl
        have hpost' : post = [] := by
          cases post with
          | nil => rfl
          | cons _ _ => simp at hpost
        subst hpost'
        have htg : t.Ground := hug.sub ⟨C', rfl⟩
        have e : l.subst σ = t := hσ.1.trans (Term.subst_ground htg σ)
        have hσx : σ x = .var x := hσ.2.2.1 x
          (hdisj x (Or.inr (Or.inl (by rw [h3]; exact Term.occ_app.2 ⟨_, by simp [enc], .here⟩))))
          (Term.ground_noVars htg x)
        have hC' : C'.subst σ = C' := Ctx.subst_ground hug σ
        have hstep : Step Rmal (enc t' (C'.fill t)) (enc t' (C'.fill (r.subst σ))) := by
          have := Step.mk (.app Mal.enc [t'] C' []) l r σ hlr
          rw [e] at this
          simpa [Ctx.fill, enc] using this
        have hnew : ((Ctx.app Mal.enc [Term.var x] C' []).fill r).subst σ =
            enc (.var x) (C'.fill (r.subst σ)) := by
          simp only [Ctx.fill, List.cons_append, List.nil_append, Term.subst_app,
            List.map_cons, List.map_nil, Term.subst_var, hσx, Ctx.subst_fill, hC', enc]
        refine ⟨fun _ => Or.inr (Or.inr ⟨x, _, hnew, t', ?_⟩), fun hns => absurd ?_ hns⟩
        · obtain ⟨w, hw, he⟩ := ht'; exact ⟨w, hw, .step he hstep⟩
        · exact solved_of_snd (x := x) (by rw [side_subst_snd, h4]; simp [hσx])
      · simp at hl

theorem goodM_fSolving {kb : KB Mal} (hinv : MInv sig ϕ kb.facts)
    (hcov : ∀ f ∈ initFacts sig ϕ, Covered kb f) {f₁ f₂ : DFact Mal}
    (h₁ : MemRen f₁ kb.facts) (h₂ : MemRen f₂ kb.facts) (hs₂ : f₂.Solved)
    {pre post : Side Mal} {X : Nat} {u : Term Mal} (hside : f₁.side = pre ++ (X, u) :: post)
    (huv : ∀ x, u ≠ .var x) {σ : Nat → Term Mal} (hσ : IsMGU σ f₂.t u)
    (hdisj : ∀ x, f₁.Vars x → ¬ f₂.Vars x) :
    GoodM sig ϕ kb.facts ⟨f₁.R.subst (Term.upd Term.idS X f₂.R), f₁.t.subst σ,
      Side.subst σ (pre ++ post) ++ f₂.side.subst σ⟩ := by
  obtain ⟨x, hx, α, hα, rfl⟩ := h₁
  have hxs : ¬ x.Solved := fun h => by
    obtain ⟨y, hy⟩ := Side.solved_rename' h α (X, u) (by
      rw [show (x.rename α).side = x.side.rename α from rfl] at hside; rw [hside]; simp)
    exact huv y hy
  have hS₀ : ∀ τ, τ ∈ (pre ++ post).map Prod.snd → τ.subst σ ∈
      (Side.subst σ (pre ++ post) ++ f₂.side.subst σ).map Prod.snd := fun τ hτ => by
    rw [List.map_append, side_subst_snd]
    exact List.mem_append_left _ (List.mem_map_of_mem hτ)
  have hS₂ : ∀ τ, τ ∈ f₂.side.map Prod.snd → τ.subst σ ∈
      (Side.subst σ (pre ++ post) ++ f₂.side.subst σ).map Prod.snd := fun τ hτ => by
    rw [List.map_append, side_subst_snd, side_subst_snd]
    exact List.mem_append_right _ (List.mem_map_of_mem hτ)
  rcases hinv.2 x hx hxs with ⟨w, hw, hsub⟩ | he | h5
  · apply goodM_of_pre hcov
    let θ : Nat → Term Mal := Term.comp (Term.ren α) σ
    have key : ∀ v : Term Mal, (v.subst (Term.ren α)).subst σ = v.subst θ :=
      fun v => Term.subst_subst _ _ v
    refine ⟨w.subst θ, hw.subst (fun τ hτ => ?_) (fun u hu => hu.ground), ?_⟩
    · rcases hτ with hτ | ⟨he, hgen⟩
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
          rcases solved_shapeM hinv h₂ hs₂ with ⟨_, h2, h3⟩ | ⟨g, hg, ys, _, hl, h3, h4⟩ |
            ⟨x', u₂, h3, h4, hug, _, hE3⟩
          · rw [Term.subst_ground h2.ground]; exact .base (Or.inr ⟨h2, h3⟩)
          · rw [h3, Term.subst_app]
            refine .app g _ hg (by simp [hl]) fun t ht => .base (Or.inl ?_)
            obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ht
            exact hS₂ v (by rw [h4]; exact hv)
          · rw [h3]
            have : (enc (.var x') u₂).subst σ = enc (σ x') u₂ := by
              simp [enc, Term.subst_ground hug]
            rw [this]
            exact .enc3 hE3 (.base (Or.inl (by
              have := hS₂ (.var x') (by rw [h4]; simp); simpa using this)))
        · exact .base (Or.inl (hS₀ _ (List.mem_map_of_mem (f := Prod.snd) hq)))
      · rw [Term.subst_ground he.ground]; exact .base (Or.inr ⟨he, hgen⟩)
    · rw [show (x.rename α).t = x.t.subst (Term.ren α) from rfl, key]
      exact hsub.subst θ
  · apply goodM_of_ext
    show ExtSubtermFrame Rmal ϕ ((x.t.subst (Term.ren α)).subst σ)
    rw [Term.subst_ground he.ground, Term.subst_ground he.ground]; exact he
  · -- type 5
    obtain ⟨a', y, z, hay, hza, hzy, ht, hs5⟩ := h5.rename hα
    generalize x.rename α = f₁ at *
    rw [hside] at hs5
    rcases pre with _ | ⟨p0, _ | ⟨p1, pre⟩⟩
    · simp only [List.nil_append, List.map_cons, List.cons.injEq] at hs5
      obtain ⟨rfl, hpost⟩ := hs5
      have hz₁ : f₁.Vars z := by
        obtain ⟨Z, hZ⟩ := side_singleton hpost
        exact Or.inr (Or.inr ⟨(Z, .var z), by rw [hside, hZ]; simp, Or.inr .here⟩)
      have hσz : σ z = .var z := hσ.2.2.1 z (fun h => hdisj z hz₁ (Or.inr (Or.inl h)))
        (by simp [enc, Term.vars]; omega)
      have hzS : Term.var z ∈ (Side.subst σ ([] ++ post) ++ f₂.side.subst σ).map Prod.snd := by
        have := hS₀ (.var z) (by simp [hpost]); simpa [hσz] using this
      have hu1 : f₂.t.subst σ = enc (σ a') (σ y) := by rw [hσ.1]; simp [enc]
      have ht0 : f₁.t.subst σ = enc (.var z) (σ y) := by rw [ht]; simp [enc, hσz]
      rcases solved_shapeM hinv h₂ hs₂ with ⟨h1, h2, _⟩ | ⟨g, hg, ys, _, hl, h3, h4⟩ |
        ⟨x', u₂, h3, h4, hug, _, hE3⟩
      · rw [Term.subst_ground h2.ground] at hu1
        refine ⟨fun _ => Or.inr (Or.inr ⟨z, σ y, ht0, σ a', hu1 ▸ h2⟩),
          fun hns => absurd ?_ hns⟩
        refine solved_of_snd (x := z) ?_
        rw [h1, List.map_append, side_subst_snd, side_subst_snd, List.nil_append, hpost]
        simp [hσz]
      · rw [h3, Term.subst_app] at hu1
        simp only [enc, Term.app.injEq] at hu1
        obtain ⟨rfl, hu2⟩ := hu1
        apply goodM_of_pre hcov
        refine ⟨enc (.var z) (σ y), .app Mal.enc _ hg ?_ fun t ht => .base (Or.inl ?_), ?_⟩
        · rw [← hl]
          have := congrArg List.length hu2
          simp only [List.length_map, List.length_cons, List.length_nil] at this ⊢
          omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact hzS
          · have hm : σ y ∈ (ys.map Term.var).map (Term.subst σ) := by rw [hu2]; simp
            obtain ⟨v, hv, e⟩ := List.mem_map.1 hm
            rw [← e]; exact hS₂ v (by rw [h4]; exact hv)
        · rw [ht0]; exact .refl _
      · rw [h3] at hu1
        simp only [enc, Term.subst_app, List.map_cons, List.map_nil, Term.app.injEq,
          List.cons.injEq, and_true, true_and, Term.subst_ground hug] at hu1
        apply goodM_of_pre hcov
        refine ⟨enc (.var z) u₂, .enc3 hE3 (.base (Or.inl hzS)), ?_⟩
        rw [ht0, ← hu1.2]; exact .refl _
    · simp only [List.cons_append, List.nil_append, List.map_cons, List.cons.injEq] at hs5
      exact absurd hs5.2.1 (huv z)
    · simp at hs5

theorem BuiltM.of_built {T E : Term Mal → Prop} {v : Term Mal} (h : Built sig T v) :
    BuiltM sig T E v := by
  induction h with
  | base ht => exact .base ht
  | app g ts hg hl _ ih => exact .app g ts hg hl ih

theorem inv_initM {ch : RecipeChoice Mal} {kb₀ : KB Mal} (hinit : Init ch sig ϕ kb₀) :
    MInv sig ϕ kb₀.facts := by
  have h := inv_init (R := Rmal) hinit
  refine ⟨fun f hf hs => ?_, fun f hf hs => ?_⟩
  · rcases h.1 f hf hs with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · obtain ⟨w, hw, hsub⟩ := h.2 f hf hs
    exact Or.inl ⟨w, BuiltM.of_built hw, hsub⟩

theorem inv_reachM {ch : RecipeChoice Mal} {kb₀ kb : KB Mal} (hinit : Init ch sig ϕ kb₀)
    (hsat : SatStar Rmal ch kb₀ kb) : MInv sig ϕ kb.facts := by
  induction hsat with
  | refl => exact inv_initM hinit
  | tail a hs ih =>
    have hwf := reachable_wf hinit (.tail a hs)
    have hvk := reachable_varsOK hinit (.tail a hs)
    have hcov := reachable_covered hinit a
    cases hs with
    | narrowing f hf hs C t hft htv l r hlr σ hσ hd hu =>
      exact inv_updateM ih hu hwf hvk (goodM_narrowing ih hcov hf hs hft htv hlr hσ hd)
    | fSolving f₁ f₂ h₁ h₂ hs₂ pre post X u hside _ huv σ hσ hd hu =>
      exact inv_updateM ih hu hwf hvk (goodM_fSolving ih hcov h₁ h₂ hs₂ hside huv hσ hd)
    | unifying => exact ih
    | eSolving => exact ih

/-- Solving a side condition with a solved fact (of type 1, 2 or 3) decreases the measure. -/
theorem measure_solveM {Fs : List (DFact Mal)} (hinv : MInv sig ϕ Fs) {f : DFact Mal}
    (hf : MemRen f Fs) (hs : f.Solved) {pre post : Side Mal} {X : Nat} {u : Term Mal}
    {σ : Nat → Term Mal} (hσ : IsMGU σ f.t u) (hu : ∀ x, u ≠ .var x)
    (hdisj : ∀ y, f.Vars y → ¬ listVars (u :: (pre ++ post).map Prod.snd) y) :
    LexLt (sideMeasure (Side.subst σ (pre ++ post) ++ f.side.subst σ))
      (sideMeasure (pre ++ (X, u) :: post)) := by
  rcases solved_shapeM hinv hf hs with ⟨h1, h2, _⟩ | ⟨g, _, ys, hnd, _, h3, h4⟩ |
    ⟨x', u₂, h3, h4, hug, _, _⟩
  · rw [h1]
    simpa [Side.subst] using measure_type1 (pre := pre) (post := post) (X := X) h2.ground hσ hu
  · rw [h3] at hσ
    refine measure_type2 hnd (fun y hy => hdisj y (Or.inr (Or.inl ?_))) hσ hu h4
    rw [h3]; exact Term.occ_app.2 ⟨_, List.mem_map_of_mem hy, .here⟩
  · rw [h3, enc] at hσ
    refine measure_type3 hug (hdisj x' (Or.inr (Or.inl ?_))) hσ hu h4
    rw [h3]; exact Term.occ_app.2 ⟨_, by simp, .here⟩

/-- `Q(ϕ)` for `E_mal`: the projections of types 1, 2 and 3. -/
noncomputable def QMal (sig : Signature Mal) (ϕ : Frame Mal) : List (Proj Mal) :=
  let L := Classical.choose (extSubtermFrame_finite Rmal_terminating ϕ)
  L.map (fun t => ⟨t, []⟩) ++ sig.syms.map (fun g => symProj g (sig.ar g)) ++
    L.map (fun u => ⟨enc (.var 0) u, [.var 0]⟩)

/-- **Section 5.2.2** (Lemma 11 and Proposition 3): the saturation terminates for malleable
encryption. -/
theorem mal_terminates (sig : Signature Mal) (ch : RecipeChoice Mal) (huni : Uniform ch) :
    SatTerminates Rmal ch sig := by
  have hL : ∀ ϕ : Frame Mal, ∀ v, ExtSubtermFrame Rmal ϕ v →
      v ∈ Classical.choose (extSubtermFrame_finite Rmal_terminating ϕ) := fun ϕ =>
    Classical.choose_spec (extSubtermFrame_finite Rmal_terminating ϕ)
  refine proposition3 Rmal ch sig huni (fun ϕ => QMal sig ϕ) (fun f => sideMeasure f.side)
    (fun e => sideMeasure e.side) LexLt LexLt lexLt_wf lexLt_wf
    (fun f π hπ => sideMeasure_rename hπ f.side) (fun e π hπ => sideMeasure_rename hπ e.side)
    ?_ ?_ ?_
  · intro ϕ kb₀ kb hinit hsat f hf hs
    rcases (inv_reachM hinit hsat).1 f hf hs with ⟨h1, h2⟩ | ⟨g, hg, hq⟩ | ⟨u, h3⟩
    · refine ⟨⟨f.t, []⟩, List.mem_append_left _ (List.mem_append_left _
        (List.mem_map_of_mem (hL ϕ _ h2))), ?_⟩
      have : f.proj = ⟨f.t, []⟩ := by simp [DFact.proj, h1]
      rw [this]; exact Proj.Equiv.refl _
    · exact ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hg)), hq⟩
    · have hue := h3.ext
      have hug := h3.ground
      obtain ⟨x, ht, hside, _⟩ := h3
      refine ⟨⟨enc (.var 0) u, [.var 0]⟩, List.mem_append_right _
        (List.mem_map_of_mem (f := fun u => (⟨enc (.var 0) u, [.var 0]⟩ : Proj Mal))
          (hL ϕ _ hue)), swap 0 x, swap_bij 0 x, ?_⟩
      have : f.proj = ⟨enc (.var x) u, [.var x]⟩ := by simp [DFact.proj, ht, hside]
      rw [this]
      simp [enc, Term.subst_ground hug, Term.ren, swap]
  · intro ϕ kb₀ kb hinit hsat f₁ f₀ hi
    obtain ⟨f₂, pre, post, X, u, σ, _, h₂, hs₂, hside, _, hu, hσ, hd, rfl⟩ := hi
    show LexLt (sideMeasure _) (sideMeasure f₁.side)
    rw [hside]
    exact measure_solveM (inv_reachM hinit hsat) h₂ hs₂ hσ hu fun y hy hl =>
      hd y (by
        obtain ⟨p, hp, h⟩ := side_vars_of_listVars hside hl
        exact Or.inr (Or.inr ⟨p, hp, Or.inr h⟩)) hy
  · intro ϕ kb₀ kb hinit hsat e₁ e₀ hi
    obtain ⟨f, pre, post, Y, s, σ, _, hf, hs, hside, _, hsv, hσ, hd, rfl⟩ := hi
    show LexLt (sideMeasure _) (sideMeasure e₁.side)
    rw [hside]
    exact measure_solveM (inv_reachM hinit hsat) hf hs hσ.symm hsv fun y hy hl =>
      hd y (by
        obtain ⟨p, hp, h⟩ := side_vars_of_listVars hside hl
        exact Or.inr (Or.inr ⟨p, hp, Or.inr h⟩)) hy

end CK.Examples
