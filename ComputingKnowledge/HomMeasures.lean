import ComputingKnowledge.HomInvariant

/-!
# Section 5.3 — the measures `m_f`, `m_e` for `E_hom` (Lemma 15)

Hypotheses 2 and 3 of `proposition3_fair` for `R_hom`:

* `m_f(f) = (#{side terms that are neither variables nor ground}, Σ tsz(side terms))`
  decreases along F-Solving (`measure_fH`): solving a fact of type 8–12 leaves only side terms
  that are variables or ground terms, and solving a ground side term `u` of a context fact
  replaces it by strict subterms of `u`;
* `m_e(e) = (#var(side terms), Σ tsz(side terms))` decreases along E-Solving
  (`measure_eH`), using the invariant that every side term of an equational fact is a
  variable or a context term (`EInv`).
-/

namespace CK.HomT

open CK

/-! ### Generic lemmas -/

theorem tsz_ren (π : Nat → Nat) (t : Tm) : tsz (t.subst (Term.ren π)) = tsz t := by
  induction t using Term.ind with
  | ha a => cases a <;> simp [tsz, Term.ren]
  | happ g ts ih =>
    rw [tsz_subst_app, tsz_app]
    congr 2
    exact List.map_congr_left fun t ht => ih t ht

/-- A substitution mapping the variables of `t` to variables keeps its size. -/
theorem tsz_subst_vars {t : Tm} {σ : Nat → Tm} (h : ∀ x, t.vars x → ∃ y, σ x = .var y) :
    tsz (t.subst σ) = tsz t := by
  induction t using Term.ind with
  | ha a =>
    cases a with
    | var x => obtain ⟨y, hy⟩ := h x .here; simp [hy, tsz]
    | name n => simp [tsz]
    | param w => simp [tsz]
  | happ g ts ih =>
    rw [tsz_subst_app, tsz_app]
    congr 2
    exact List.map_congr_left fun t ht =>
      ih t ht fun x hx => h x (Term.occ_app.2 ⟨t, ht, hx⟩)

theorem ground_of_ren {t : Tm} {π : Nat → Nat} (h : (t.subst (Term.ren π)).Ground) :
    t.Ground := by
  intro a ha
  cases a with
  | var x =>
    obtain ⟨n, hn⟩ := h (.var (π x)) (Term.occ_bind.2 ⟨.var x, ha, by simp [Term.ren]⟩)
    cases hn
  | name n => exact ⟨n, rfl⟩
  | param w =>
    obtain ⟨n, hn⟩ := h (.param w) (Term.occ_bind.2 ⟨.param w, ha, by simp⟩)
    cases hn

theorem key_ren_iff (π : Nat → Nat) (t : Tm) : Key (t.subst (Term.ren π)) ↔ Key t := by
  constructor
  · rintro (h | h)
    · exact Or.inl ((Term.ren_var_iff π t).1 h)
    · exact Or.inr (ground_of_ren h)
  · intro h; exact h.rename π

theorem not_key {u : Tm} (hu : ∀ x, u ≠ .var x) {a : Nat} (ha : u.vars a) : ¬ Key u := by
  rintro (⟨x, hx⟩ | hg)
  · exact hu x hx
  · exact Term.ground_noVars hg a ha

/-! ### The measure `m_f` -/

open Classical in
/-- The number of terms that are neither variables nor ground. -/
noncomputable def nk (L : List Tm) : Nat := (L.filter fun t => decide (¬ Key t)).length

theorem nk_eq_zero {L : List Tm} (h : ∀ t ∈ L, Key t) : nk L = 0 := by
  unfold nk
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro t ht; simpa using h t ht

theorem nk_pos {L : List Tm} {t : Tm} (ht : t ∈ L) (hk : ¬ Key t) : 0 < nk L :=
  List.length_pos_of_mem (List.mem_filter.2 ⟨ht, by simpa using hk⟩)

theorem nk_ren (π : Nat → Nat) (L : List Tm) : nk (L.map (Term.subst (Term.ren π))) = nk L := by
  unfold nk
  rw [List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro t _
  simp [key_ren_iff]

/-- The sum of the sizes (variables counted as 1). -/
def tszSum (L : List Tm) : Nat := (L.map tsz).sum

theorem tszSum_ren (π : Nat → Nat) (L : List Tm) :
    tszSum (L.map (Term.subst (Term.ren π))) = tszSum L := by
  simp only [tszSum, List.map_map]
  congr 1
  exact List.map_congr_left fun t _ => tsz_ren π t

/-- `m_f`. -/
noncomputable def mfH (f : DFact Hom) : Nat × Nat :=
  (nk (f.side.map Prod.snd), tszSum (f.side.map Prod.snd))

theorem mfH_rename (f : DFact Hom) (π : Nat → Nat) (_ : Bijective π) :
    mfH (f.rename π) = mfH f := by
  simp only [mfH]
  rw [rename_snd', nk_ren, tszSum_ren]

/-- A solved fact of a well-formed knowledge base, up to renaming, is in canonical form. -/
theorem MemRen.canon {kb : KB Hom} (hwf : kb.WF) {f : DFact Hom} (h : MemRen f kb.facts)
    (hs : f.Solved) : f.Canon := by
  obtain ⟨g, hg, π, hπ, rfl⟩ := h
  exact DFact.canon_rename (hwf.canon g hg (Side.solved_rename hs)) hπ

/-- **Hypothesis 2 of Proposition 3** for `E_hom`: `m_f` decreases along F-Solving. -/
theorem measure_fH {ch : RecipeChoice Hom} (ϕ : Frame Hom) (kb₀ kb : KB Hom)
    (hinit : Init ch sigHom ϕ kb₀) (hsat : SatStar Rhom ch kb₀ kb) (f₁ f₀ : DFact Hom)
    (hi : FSolvingInstance kb f₁ f₀) : LexLt (mfH f₀) (mfH f₁) := by
  obtain ⟨f₂, pre, post, X, u, σ, h₁, h₂, hs₂, hside, _, huv, hσ, hd, rfl⟩ := hi
  have hinv := inv_reachH hinit hsat
  have hwf := reachable_wf hinit hsat
  have hcov := reachable_covered hinit hsat
  -- the new side terms are variables or ground terms
  have hnew : nk ((Side.subst σ (pre ++ post) ++ f₂.side.subst σ).map Prod.snd) = 0 := by
    apply nk_eq_zero
    intro t ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
    rcases fres_fSolving hinv hcov h₁ h₂ hs₂ hside huv hσ hd with ⟨_, hk⟩ | ⟨hs, _⟩
    · exact hk p hp
    · obtain ⟨x, hx⟩ := hs p hp; exact Or.inl ⟨x, hx⟩
  have hu : u ∈ f₁.side.map Prod.snd := List.mem_map.2 ⟨(X, u), by rw [hside]; simp, rfl⟩
  simp only [mfH]
  rw [hnew]
  cases hinv.memRen h₁ with
  | ctx hct hk =>
    right
    refine ⟨(nk_eq_zero fun t ht => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht; exact hk p hp).symm, ?_⟩
    -- `u` is ground
    have hug : u.Ground := by
      rcases hk (X, u) (by rw [hside]; simp) with ⟨x, hx⟩ | hg
      · exact absurd hx (huv x)
      · exact hg
    -- the other side terms of `f₁` are unchanged
    have hfix : ∀ q ∈ pre ++ post, q.2.subst σ = q.2 := by
      intro q hq
      apply subst_fix
      intro x hx
      have hq' : q ∈ f₁.side := by
        rw [hside]; simp only [List.mem_append, List.mem_cons] at hq ⊢
        rcases hq with h | h <;> simp [h]
      refine hσ.2.2.1 x (fun h => hd x (Or.inr (Or.inr ⟨q, hq', Or.inr hx⟩))
        (Or.inr (Or.inl h))) (Term.ground_noVars hug x)
    have e1 : (Side.subst σ (pre ++ post)).map Prod.snd = (pre ++ post).map Prod.snd := by
      simp only [Side.subst, List.map_map]
      exact List.map_congr_left fun q hq => hfix q hq
    -- the new side terms of `f₂` are strict subterms of `u`
    have hlt := side_sum_lt (MemRen.canon hwf h₂ hs₂) (MemRen.wf hwf h₂).1 σ
    rw [hσ.1, Term.subst_ground hug] at hlt
    rw [hside, List.map_append, e1]
    simp only [tszSum, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
      Side.subst, List.map_map] at hlt ⊢
    have : (f₂.side.map fun p => tsz (p.2.subst σ)) =
        f₂.side.map (tsz ∘ Prod.snd ∘ fun p => (p.1, p.2.subst σ)) := rfl
    rw [← this]
    omega
  | sym g ys _ _ _ hsd =>
    rw [hsd] at hu
    obtain ⟨y, _, hy⟩ := List.mem_map.1 hu
    exact absurd hy.symm (huv y)
  | tpair a b _ _ hsd =>
    left
    rw [hsd] at hu
    simp at hu; subst hu
    exact nk_pos (by rw [hsd]; simp) (not_key huv (a := a) (by simp [Term.vars, Term.occ_app]))
  | tenc a b _ _ hsd =>
    left
    rw [hsd] at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact nk_pos (by rw [hsd]; simp) (not_key huv (a := a) (by simp [Term.vars, Term.occ_app]))
    · exact absurd rfl (huv b)
  | tk g a b c _ _ _ _ _ hsd =>
    left
    rw [hsd] at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact nk_pos (by rw [hsd]; simp) (not_key huv (a := a) (by simp [Term.vars, Term.occ_app]))
    · exact absurd rfl (huv c)


/-! ### Unifying two context terms -/

/-- `η` factors through `θ`: `η = θη'`. -/
def Fac (η θ η' : Nat → Tm) : Prop := ∀ x, η x = (θ x).subst η'

/-- `θ` maps every variable to a variable or a ground term. -/
def KeyS (θ : Nat → Tm) : Prop := ∀ x, Key (θ x)

theorem Fac.comp {η θ₁ η₁ θ₂ η₂ : Nat → Tm} (h₁ : Fac η θ₁ η₁) (h₂ : Fac η₁ θ₂ η₂) :
    Fac η (Term.comp θ₁ θ₂) η₂ := fun x => by
  rw [h₁ x, Term.comp, Term.subst_subst]
  exact Term.subst_congr fun y _ => h₂ y

theorem KeyS.comp {θ₁ θ₂ : Nat → Tm} (h₁ : KeyS θ₁) (h₂ : KeyS θ₂) :
    KeyS (Term.comp θ₁ θ₂) := fun x => (h₁ x).subst fun y _ => h₂ y

theorem Fac.subst {η θ η' : Nat → Tm} (h : Fac η θ η') (t : Tm) :
    t.subst η = (t.subst θ).subst η' := by
  rw [Term.subst_subst]; exact Term.subst_congr fun y _ => h y

theorem keyS_id : KeyS Term.idS := fun x => Or.inl ⟨x, rfl⟩

/-- Unifying two keys. -/
theorem key_unif {a b : Tm} (ha : Key a) (hb : Key b) {η : Nat → Tm}
    (h : a.subst η = b.subst η) : ∃ ρ, KeyS ρ ∧ a.subst ρ = b.subst ρ ∧ Fac η ρ η := by
  have upd : ∀ (x : Nat) (w : Tm), Key w → KeyS (Term.upd Term.idS x w) := fun x w hw y => by
    by_cases hy : y = x
    · subst hy; simpa using hw
    · rw [Term.upd_other _ _ hy]; exact keyS_id y
  rcases ha with ⟨x, rfl⟩ | hga <;> rcases hb with ⟨y, rfl⟩ | hgb
  · refine ⟨Term.upd Term.idS x (.var y), upd x _ (Or.inl ⟨y, rfl⟩), ?_, fun z => ?_⟩
    · by_cases hyx : y = x <;> simp [Term.upd, hyx, Term.idS]
    · by_cases hz : z = x
      · subst hz; simpa [Term.upd] using h
      · simp [Term.upd, hz, Term.idS]
  · refine ⟨Term.upd Term.idS x b, upd x _ (Or.inr hgb), ?_, fun z => ?_⟩
    · simp [Term.upd, Term.subst_ground hgb]
    · by_cases hz : z = x
      · subst hz; simp only [Term.subst_var] at h; simp [Term.upd, h, Term.subst_ground hgb]
      · simp [Term.upd, hz, Term.idS]
  · refine ⟨Term.upd Term.idS y a, upd y _ (Or.inr hga), ?_, fun z => ?_⟩
    · simp [Term.upd, Term.subst_ground hga]
    · by_cases hz : z = y
      · subst hz; simp only [Term.subst_var] at h; simp [Term.upd, ← h, Term.subst_ground hga]
      · simp [Term.upd, hz, Term.idS]
  · refine ⟨Term.idS, keyS_id, ?_, fun z => by simp [Term.idS]⟩
    rw [Term.subst_ground hga, Term.subst_ground hgb] at h ⊢; exact h

/-- Unifying with a ground term. -/
theorem ground_unif {w u : Tm} (hu : u.Ground) {η : Nat → Tm} (h : w.subst η = u) :
    ∃ θ, KeyS θ ∧ w.subst θ = u ∧ Fac η θ η := by
  classical
  let θ : Nat → Tm := fun x => if w.vars x then η x else .var x
  have hg : ∀ x, w.vars x → (η x).Ground := fun x hx a ha =>
    hu a (h ▸ Term.occ_bind.2 ⟨.var x, hx, ha⟩)
  refine ⟨θ, fun x => ?_, ?_, fun x => ?_⟩
  · by_cases hx : w.vars x
    · simp only [θ, hx, ite_true]; exact Or.inr (hg x hx)
    · simp only [θ, hx, ite_false]; exact Or.inl ⟨x, rfl⟩
  · rw [← h]; exact Term.subst_congr fun x hx => by simp [θ, hx]
  · by_cases hx : w.vars x
    · simp only [θ, hx, ite_true]; rw [Term.subst_ground (hg x hx)]
    · simp [θ, hx]

/-- Every unifier of two context terms (`s` after a substitution `ρ` mapping variables to
variables or ground terms) factors through a unifier mapping variables to variables or
ground terms. -/
theorem ctxt_unif {s : Tm} (hs : Ctxt s) : ∀ {ρ : Nat → Tm}, KeyS ρ → ∀ {t : Tm}, Ctxt t →
    ∀ {η : Nat → Tm}, (s.subst ρ).subst η = t.subst η →
    ∃ θ η', KeyS θ ∧ (s.subst ρ).subst θ = t.subst θ ∧ Fac η θ η' := by
  -- unifying with a ground `t`
  have gr : ∀ {w t : Tm} {η : Nat → Tm}, t.Ground → w.subst η = t.subst η →
      ∃ θ η', KeyS θ ∧ w.subst θ = t.subst θ ∧ Fac η θ η' := by
    intro w t η ht h
    rw [Term.subst_ground ht] at h
    obtain ⟨θ, h1, h2, h3⟩ := ground_unif ht h
    exact ⟨θ, η, h1, by rw [h2, Term.subst_ground ht], h3⟩
  induction hs with
  | leaf hg =>
    intro ρ _ t _ η h
    rw [Term.subst_ground hg] at h ⊢
    obtain ⟨θ, η', h1, h2, h3⟩ := gr hg h.symm
    exact ⟨θ, η', h1, h2.symm, h3⟩
  | @enc c k hc hk ih | @dec c k hc hk ih =>
    intro ρ hρ t ht η h
    cases ht with
    | leaf hg => exact gr hg h
    | pair => simp at h
    | @enc c' k' hc' hk' | @dec c' k' hc' hk' =>
      simp only [Term.subst_app, List.map_cons, List.map_nil] at h
      obtain ⟨hgg, h⟩ := Term.app.inj h
      cases hgg
      all_goals
        simp only [List.cons.injEq, and_true] at h
        obtain ⟨h1, h2⟩ := h
        obtain ⟨θ₁, η₁, k1, e1, f1⟩ := ih hρ hc' h1
        have hk1 : Key ((k.subst ρ).subst θ₁) :=
          ((hk.subst fun x _ => hρ x)).subst fun x _ => k1 x
        have hk1' : Key (k'.subst θ₁) := hk'.subst fun x _ => k1 x
        obtain ⟨θ₂, k2, e2, f2⟩ := key_unif hk1 hk1' (by rw [← f1.subst, ← f1.subst]; exact h2)
        refine ⟨Term.comp θ₁ θ₂, η₁, k1.comp k2, ?_, f1.comp f2⟩
        simp only [Term.subst_app, List.map_cons, List.map_nil, ← Term.subst_subst, e1, e2]
  | @pair a b ha hb iha ihb =>
    intro ρ hρ t ht η h
    cases ht with
    | leaf hg => exact gr hg h
    | enc => simp at h
    | dec => simp at h
    | @pair a' b' ha' hb' =>
      simp only [Term.subst_app, List.map_cons, List.map_nil, Term.app.injEq, List.cons.injEq,
        and_true, true_and] at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨θ₁, η₁, k1, e1, f1⟩ := iha hρ ha' h1
      obtain ⟨θ₂, η₂, k2, e2, f2⟩ := ihb (ρ := Term.comp ρ θ₁) (hρ.comp k1)
        (hb'.subst fun x _ => k1 x) (η := η₁) (by
          rw [← Term.subst_subst, ← f1.subst, ← f1.subst]; exact h2)
      refine ⟨Term.comp θ₁ θ₂, η₂, k1.comp k2, ?_, f1.comp f2⟩
      simp only [← Term.subst_subst] at e2
      simp only [Term.subst_app, List.map_cons, List.map_nil, ← Term.subst_subst, e1, e2]

/-- A most general unifier of two context terms maps every variable to a variable or a ground
term. -/
theorem key_mgu2 {s t : Tm} (hs : Ctxt s) (ht : Ctxt t) {σ : Nat → Tm} (hσ : IsMGU σ s t) :
    KeyS σ := by
  obtain ⟨θ, η', k, e, f⟩ := ctxt_unif hs keyS_id ht (η := σ) (by rw [Term.subst_id]; exact hσ.1)
  rw [Term.subst_id] at e
  intro x
  rcases k x with ⟨v, hv⟩ | hg
  · obtain ⟨z, hz⟩ := mgu_var hσ e hv
    exact Or.inl ⟨z, hz⟩
  · rw [f x, Term.subst_ground hg]; exact Or.inr hg


/-! ### The equational facts -/

/-- A side term of an equational fact: a variable or a context term. -/
def ESide (t : Tm) : Prop := (∃ x, t = .var x) ∨ Ctxt t

/-- Every side term of every equational fact is a variable or a context term. -/
def EInv (Es : List (EFact Hom)) : Prop := ∀ e ∈ Es, ∀ p ∈ e.side, ESide p.2

theorem Key.eside {k : Tm} (h : Key k) : ESide k := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (.leaf h)

theorem ESide.subst {t : Tm} (h : ESide t) {σ : Nat → Tm} (hσ : ∀ x, t.vars x → Key (σ x)) :
    ESide (t.subst σ) := by
  rcases h with ⟨x, rfl⟩ | h
  · rw [Term.subst_var]; exact (hσ x .here).eside
  · exact Or.inr (h.subst hσ)

theorem ESide.rename {t : Tm} (h : ESide t) (π : Nat → Nat) : ESide (t.subst (Term.ren π)) :=
  h.subst fun x _ => key_ren π x

theorem EInv.memRen {Es : List (EFact Hom)} (h : EInv Es) {e : EFact Hom} (he : EMemRen e Es) :
    ∀ p ∈ e.side, ESide p.2 := by
  obtain ⟨g, hg, π, _, rfl⟩ := he
  intro p hp
  simp only [EFact.rename, Side.rename, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact (h g hg q hq).rename π

/-- The arguments of a context term are side terms. -/
theorem Ctxt.args_eside {g : Hom} {cs : List Tm} (h : Ctxt (.app g cs)) : ∀ c ∈ cs, ESide c := by
  generalize hu : Term.app g cs = u at h
  cases h with
  | leaf hg => subst hu; exact fun c hc => (Or.inr (.leaf (ground_app.1 hg c hc)) : ESide c)
  | enc hc hk | dec hc hk =>
    simp at hu; obtain ⟨-, rfl⟩ := hu
    intro c h; simp at h; rcases h with rfl | rfl
    · exact Or.inr hc
    · exact hk.eside
  | pair ha hb =>
    simp at hu; obtain ⟨-, rfl⟩ := hu
    intro c h; simp at h; rcases h with rfl | rfl
    · exact Or.inr ha
    · exact Or.inr hb

theorem app_of_subst {c : Tm} {g : Hom} {L : List Tm} {σ : Nat → Tm} (hc : ∀ x, c ≠ .var x)
    (h : c.subst σ = .app g L) : ∃ cs, c = .app g cs ∧ cs.map (Term.subst σ) = L := by
  cases c with
  | atom q => cases q with
    | var x => exact absurd rfl (hc x)
    | name => simp at h
    | param => simp at h
  | app g' cs =>
    simp only [Term.subst_app, Term.app.injEq] at h
    obtain ⟨rfl, h⟩ := h
    exact ⟨cs, rfl, h⟩

/-- Unifying a symbol fact `g(y₁, …, yₖ)` with `g(c₁, …, cₖ)` (disjoint variables):
the variables other than the `yᵢ` are mapped to variables, and `yᵢσ = cᵢσ`. -/
theorem sym_unif {σ : Nat → Tm} {g : Hom} {ys : List Nat} {cs : List Tm} (hnd : ys.Nodup)
    (hd : ∀ y ∈ ys, ∀ c ∈ cs, ¬ c.vars y)
    (hσ : IsMGU σ (.app g (ys.map Term.var)) (.app g cs)) :
    (∀ v, v ∉ ys → ∃ z, σ v = .var z) ∧
      (ys.map Term.var).map (Term.subst σ) = cs.map (Term.subst σ) := by
  have e := hσ.1
  simp only [Term.subst_app, Term.app.injEq, true_and] at e
  have hl : ys.length = cs.length := by
    have := congrArg List.length e; simpa using this
  obtain ⟨θ', hθ⟩ := mgu_zip_fix hnd hl hd hσ
  exact ⟨fun v hv => ⟨_, (var_of_subst_var (hθ v hv)).choose_spec⟩, e⟩

/-- Every side term of a solved fact (up to renaming) is mapped to a side term by a most general
unifier with another solved fact. -/
theorem unif_side {kb : KB Hom} (hinv : HInv kb.facts) {f₁ f₂ : DFact Hom}
    (h₁ : MemRen f₁ kb.facts) (h₂ : MemRen f₂ kb.facts) (hs₁ : f₁.Solved) (hs₂ : f₂.Solved)
    {σ : Nat → Tm} (hσ : IsMGU σ f₂.t f₁.t) (hdisj : ∀ x, f₁.Vars x → ¬ f₂.Vars x) :
    (∀ p ∈ f₁.side, ESide (p.2.subst σ)) ∧ (∀ p ∈ f₂.side, ESide (p.2.subst σ)) := by
  -- a side term `y` of a symbol fact `g(ȳ)` unified with `g(c̄)`
  have symside : ∀ {g : Hom} {ys : List Nat} {cs : List Tm} {τ : Nat → Tm}, ys.Nodup →
      (∀ y ∈ ys, ∀ c ∈ cs, ¬ c.vars y) → (∀ c ∈ cs, ESide c) →
      IsMGU τ (.app g (ys.map Term.var)) (.app g cs) →
      (∀ v, v ∉ ys → ∃ z, τ v = .var z) ∧ ∀ y ∈ ys, ESide (τ y) := by
    intro g ys cs τ hnd hd hcs hτ
    obtain ⟨hv, e⟩ := sym_unif hnd hd hτ
    refine ⟨hv, fun y hy => ?_⟩
    have : τ y ∈ cs.map (Term.subst τ) := by
      rw [← e]; exact List.mem_map.2 ⟨_, List.mem_map_of_mem hy, Term.subst_var τ y⟩
    obtain ⟨c, hc, hcy⟩ := List.mem_map.1 this
    rw [← hcy]
    exact (hcs c hc).subst fun x hx => by
      obtain ⟨z, hz⟩ := hv x (fun h => hd x h c hc hx)
      exact Or.inl ⟨z, hz⟩
  have svar : ∀ {f : DFact Hom}, f.Solved → ∀ p ∈ f.side, ∃ x, p.2 = .var x ∧ f.Vars x :=
    fun hs p hp => by
      obtain ⟨x, hx⟩ := hs p hp
      exact ⟨x, hx, Or.inr (Or.inr ⟨p, hp, Or.inr (by rw [hx]; exact .here)⟩)⟩
  -- the general shape: a variable condition on `σ`
  suffices h : ∀ x, (f₁.Vars x ∨ f₂.Vars x) → ESide (σ x) by
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨x, hx, hv⟩ := svar hs₁ p hp; rw [hx, Term.subst_var]; exact h x (Or.inl hv)
    · obtain ⟨x, hx, hv⟩ := svar hs₂ p hp; rw [hx, Term.subst_var]; exact h x (Or.inr hv)
  rcases (hinv.memRen h₁).solved hs₁ with ⟨hc1, _⟩ | ⟨g₁, ys₁, hnd₁, _, h31, _⟩ <;>
    rcases (hinv.memRen h₂).solved hs₂ with ⟨hc2, _⟩ | ⟨g₂, ys₂, hnd₂, _, h32, _⟩
  · exact fun x _ => (key_mgu2 hc2 hc1 hσ x).eside
  · -- `f₂` is a symbol fact, `f₁` a context fact
    have e := hσ.1
    rw [h32, Term.subst_app] at e
    obtain ⟨cs, hcs, -⟩ := app_of_subst hc1.not_var e.symm
    have hyd : ∀ y ∈ ys₂, ∀ c ∈ cs, ¬ c.vars y := fun y hy c hc hcy =>
      hdisj y (Or.inr (Or.inl (by rw [hcs]; exact Term.occ_app.2 ⟨c, hc, hcy⟩)))
        (Or.inr (Or.inl (by rw [h32]; exact Term.occ_app.2 ⟨_, List.mem_map_of_mem hy, .here⟩)))
    rw [h32, hcs] at hσ
    obtain ⟨hv, hy⟩ := symside hnd₂ hyd (hcs ▸ hc1).args_eside hσ
    intro x _
    by_cases hx : x ∈ ys₂
    · exact hy x hx
    · obtain ⟨z, hz⟩ := hv x hx; exact Or.inl ⟨z, hz⟩
  · -- `f₁` is a symbol fact, `f₂` a context fact
    have e := hσ.1
    rw [h31, Term.subst_app] at e
    obtain ⟨cs, hcs, -⟩ := app_of_subst hc2.not_var e
    have hyd : ∀ y ∈ ys₁, ∀ c ∈ cs, ¬ c.vars y := fun y hy c hc hcy =>
      hdisj y (Or.inr (Or.inl (by rw [h31]; exact Term.occ_app.2 ⟨_, List.mem_map_of_mem hy, .here⟩)))
        (Or.inr (Or.inl (by rw [hcs]; exact Term.occ_app.2 ⟨c, hc, hcy⟩)))
    rw [h31, hcs] at hσ
    obtain ⟨hv, hy⟩ := symside hnd₁ hyd (hcs ▸ hc2).args_eside hσ.symm
    intro x _
    by_cases hx : x ∈ ys₁
    · exact hy x hx
    · obtain ⟨z, hz⟩ := hv x hx; exact Or.inl ⟨z, hz⟩
  · -- two symbol facts
    have e := hσ.1
    rw [h31, h32, Term.subst_app, Term.subst_app] at e
    obtain ⟨rfl, -⟩ := Term.app.inj e
    have hyd : ∀ y ∈ ys₁, ∀ c ∈ ys₂.map Term.var, ¬ (c : Tm).vars y := by
      intro y hy c hc hcy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hc
      simp only [Term.vars, Term.occ_atom, Atom.var.injEq] at hcy
      subst hcy
      exact hdisj y (Or.inr (Or.inl (by rw [h31]; exact Term.occ_app.2 ⟨_, List.mem_map_of_mem hy, .here⟩)))
        (Or.inr (Or.inl (by rw [h32]; exact Term.occ_app.2 ⟨_, List.mem_map_of_mem hz, .here⟩)))
    rw [h31, h32] at hσ
    obtain ⟨hv, hy⟩ := symside hnd₁ hyd (fun c hc => by
      obtain ⟨z, _, rfl⟩ := List.mem_map.1 hc; exact Or.inl ⟨z, rfl⟩) hσ.symm
    intro x _
    by_cases hx : x ∈ ys₁
    · exact hy x hx
    · obtain ⟨z, hz⟩ := hv x hx; exact Or.inl ⟨z, hz⟩


theorem sym_side {g : Hom} {ys : List Nat} {cs : List Tm} {τ : Nat → Tm} (hnd : ys.Nodup)
    (hd : ∀ y ∈ ys, ∀ c ∈ cs, ¬ c.vars y) (hcs : ∀ c ∈ cs, ESide c)
    (hτ : IsMGU τ (.app g (ys.map Term.var)) (.app g cs)) :
    (∀ v, v ∉ ys → ∃ z, τ v = .var z) ∧ ∀ y ∈ ys, ESide (τ y) := by
  obtain ⟨hv, e⟩ := sym_unif hnd hd hτ
  refine ⟨hv, fun y hy => ?_⟩
  have : τ y ∈ cs.map (Term.subst τ) := by
    rw [← e]; exact List.mem_map.2 ⟨_, List.mem_map_of_mem hy, Term.subst_var τ y⟩
  obtain ⟨c, hc, hcy⟩ := List.mem_map.1 this
  rw [← hcy]
  exact (hcs c hc).subst fun x hx => by
    obtain ⟨z, hz⟩ := hv x (fun h => hd x h c hc hx)
    exact Or.inl ⟨z, hz⟩

/-- E-Solving `Y ▷ s` with a solved fact `f`: the shape of `σ = mgu(s, f.t)`. -/
theorem esolve_cases {kb : KB Hom} (hinv : HInv kb.facts) {e : EFact Hom} (he : ∀ p ∈ e.side, ESide p.2)
    {f : DFact Hom} (hf : MemRen f kb.facts) (hs : f.Solved) {pre post : Side Hom} {Y : Nat}
    {s : Tm} (hside : e.side = pre ++ (Y, s) :: post) (hsv : ∀ x, s ≠ .var x) {σ : Nat → Tm}
    (hσ : IsMGU σ s f.t) (hdisj : ∀ x, e.Vars x → ¬ f.Vars x) :
    (Ctxt s ∧ Ctxt f.t ∧ (∀ p ∈ f.side, Key p.2) ∧ KeyS σ) ∨
    ∃ (g : Hom) (ys : List Nat) (cs : List Tm), ys.Nodup ∧ s = .app g cs ∧
      f.t = .app g (ys.map Term.var) ∧ f.side.map Prod.snd = ys.map Term.var ∧
      (∀ c ∈ cs, ESide c) ∧ (∀ v, v ∉ ys → ∃ z, σ v = .var z) ∧
      (∀ y ∈ ys, ESide (σ y)) ∧ (ys.map Term.var).map (Term.subst σ) = cs.map (Term.subst σ) ∧
      (∀ x, e.Vars x → x ∉ ys) := by
  have hsC : Ctxt s := by
    rcases he (Y, s) (by rw [hside]; simp) with ⟨x, hx⟩ | h
    · exact absurd hx (hsv x)
    · exact h
  rcases (hinv.memRen hf).solved hs with ⟨hct, hk⟩ | ⟨g, ys, hnd, _, h3, h4⟩
  · exact Or.inl ⟨hsC, hct, hk, key_mgu2 hsC hct hσ⟩
  · right
    have e1 := hσ.1
    rw [h3, Term.subst_app] at e1
    obtain ⟨cs, hcs, -⟩ := app_of_subst hsC.not_var e1
    have hev : ∀ x, e.Vars x → x ∉ ys := fun x hx hy => hdisj x hx
      (Or.inr (Or.inl (by rw [h3]; exact Term.occ_app.2 ⟨_, List.mem_map_of_mem hy, .here⟩)))
    have hyd : ∀ y ∈ ys, ∀ c ∈ cs, ¬ c.vars y := fun y hy c hc hcy =>
      hev y (Or.inr (Or.inr ⟨(Y, s), by rw [hside]; simp, Or.inr (by
        rw [hcs]; exact Term.occ_app.2 ⟨c, hc, hcy⟩)⟩)) hy
    have hσ' : IsMGU σ (.app g (ys.map Term.var)) (.app g cs) := by
      rw [← h3, ← hcs]; exact hσ.symm
    have hca := (hcs ▸ hsC).args_eside
    obtain ⟨hv, hy⟩ := sym_side hnd hyd hca hσ'
    exact ⟨g, ys, cs, hnd, hcs, h3, h4, hca, hv, hy, (sym_unif hnd hyd hσ').2, hev⟩

theorem esolve_side {kb : KB Hom} (hinv : HInv kb.facts) {e : EFact Hom}
    (he : ∀ p ∈ e.side, ESide p.2)
    {f : DFact Hom} (hf : MemRen f kb.facts) (hs : f.Solved) {pre post : Side Hom} {Y : Nat}
    {s : Tm} (hside : e.side = pre ++ (Y, s) :: post) (hsv : ∀ x, s ≠ .var x) {σ : Nat → Tm}
    (hσ : IsMGU σ s f.t) (hdisj : ∀ x, e.Vars x → ¬ f.Vars x) :
    ∀ p ∈ Side.subst σ (pre ++ post) ++ f.side.subst σ, ESide p.2 := by
  have hpp : ∀ q ∈ pre ++ post, q ∈ e.side := fun q hq => by
    rw [hside]; simp only [List.mem_append, List.mem_cons] at hq ⊢
    rcases hq with h | h <;> simp [h]
  intro p hp
  replace hp : (∃ q ∈ pre ++ post, (q.1, q.2.subst σ) = p) ∨
      (∃ q ∈ f.side, (q.1, q.2.subst σ) = p) := by
    rcases List.mem_append.1 hp with hp | hp
    · exact Or.inl (List.mem_map.1 hp)
    · exact Or.inr (List.mem_map.1 hp)
  rcases esolve_cases hinv he hf hs hside hsv hσ hdisj with ⟨_, _, hk, hK⟩ |
    ⟨g, ys, cs, _, _, _, h4, _, hv, hy, _, hev⟩
  · rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · exact (he q (hpp q hq)).subst fun x _ => hK x
    · exact ((hk q hq).subst fun x _ => hK x).eside
  · rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · exact (he q (hpp q hq)).subst fun x hx => by
        obtain ⟨z, hz⟩ := hv x (hev x (Or.inr (Or.inr ⟨q, hpp q hq, Or.inr hx⟩)))
        exact Or.inl ⟨z, hz⟩
    · have : q.2 ∈ ys.map Term.var := by rw [← h4]; exact List.mem_map_of_mem hq
      obtain ⟨y, hy', e⟩ := List.mem_map.1 this
      show ESide (q.2.subst σ)
      rw [← e, Term.subst_var]; exact hy y hy'

theorem EInv.update {ch : RecipeChoice Hom} {kb kb' : KB Hom} {f : DFact Hom}
    (hu : Update ch kb f kb') (h : EInv kb.eqs) : EInv kb'.eqs := by
  cases hu with
  | useful => exact h
  | unsolved => exact h
  | redundant =>
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · intro p hp; simp at hp
    · exact h e he

theorem eqs_nil {ch : RecipeChoice Hom} {kb kb' : KB Hom} {fs : List (DFact Hom)}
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

theorem inv_reachE {ch : RecipeChoice Hom} {ϕ : Frame Hom} {kb₀ kb : KB Hom}
    (hinit : Init ch sigHom ϕ kb₀) (hsat : SatStar Rhom ch kb₀ kb) : EInv kb.eqs := by
  induction hsat with
  | refl =>
    intro e he p hp
    have := eqs_nil hinit (by simp) e he
    rw [this] at hp; simp at hp
  | tail a hs ih =>
    have hinv := inv_reachH hinit a
    cases hs with
    | narrowing _ _ _ _ _ _ _ _ _ _ _ _ _ hu => exact ih.update hu
    | fSolving _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu => exact ih.update hu
    | unifying f₁ f₂ h₁ h₂ hs₁ hs₂ σ hσ hd =>
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · obtain ⟨u1, u2⟩ := unif_side hinv h₁ h₂ hs₁ hs₂ hσ hd
        intro p hp
        simp only [Side.subst, List.mem_append, List.mem_map] at hp
        rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
        · exact u1 q hq
        · exact u2 q hq
      · exact ih e he
    | eSolving e f he hf hs pre post Y s hside _ hsv σ hσ hd =>
      intro e' he'
      rcases List.mem_cons.1 he' with rfl | he'
      · exact esolve_side hinv (ih.memRen he) hf hs hside hsv hσ hd
      · exact ih e' he'


/-! ### The measure `m_e` -/

theorem Key.eq_var {k : Tm} (h : Key k) {v : Nat} (hv : k.vars v) : k = .var v := by
  rcases h with ⟨y, rfl⟩ | hg
  · simp only [Term.vars, Term.occ_atom, Atom.var.injEq] at hv; rw [hv]
  · exact absurd hv (Term.ground_noVars hg v)

/-- If every variable of `N` is the image of a variable of `L` (by `σ`), `N` has at most as
many variables as `L`, and fewer if some variable of `L` is not mapped to a variable. -/
theorem varCount_img {L N : List Tm} {σ : Nat → Tm}
    (h : ∀ v, listVars N v → ∃ z, listVars L z ∧ σ z = .var v) :
    varCount N ≤ varCount L ∧
      ((∃ z, listVars L z ∧ ∀ y, σ z ≠ .var y) → varCount N < varCount L) := by
  classical
  let g : Nat → Nat := fun v => if hv : ∃ z, listVars L z ∧ σ z = .var v then hv.choose else 0
  have hg : ∀ v, listVars N v → listVars L (g v) ∧ σ (g v) = .var v := fun v hv => by
    have hv' := h v hv
    simp only [g, hv', dite_true]; exact hv'.choose_spec
  have hmem : ∀ v ∈ dedup (listVarList N), listVars N v := fun v hv =>
    mem_listVarList.1 (mem_dedup.1 hv)
  have hnd : ((dedup (listVarList N)).map g).Nodup :=
    nodup_map_on (nodup_dedup _) fun v hv w hw e => by
      have h1 := (hg v (hmem v hv)).2
      have h2 := (hg w (hmem w hw)).2
      rw [e] at h1
      have := h1.symm.trans h2
      simpa using this
  have hsub : ∀ z ∈ (dedup (listVarList N)).map g,
      z ∈ dedup (listVarList L) ∧ ∃ v, σ z = .var v := fun z hz => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hz
    obtain ⟨h1, h2⟩ := hg v (hmem v hv)
    exact ⟨mem_dedup.2 (mem_listVarList.2 h1), v, h2⟩
  have hlen : ((dedup (listVarList N)).map g).length = varCount N := by
    simp [varCount]
  refine ⟨?_, ?_⟩
  · rw [← hlen]; exact hnd.length_le_of_subset fun z hz => (hsub z hz).1
  · rintro ⟨z₀, hz₀, hn⟩
    have hz₀D : z₀ ∈ dedup (listVarList L) := mem_dedup.2 (mem_listVarList.2 hz₀)
    have h1 : ((dedup (listVarList N)).map g).length ≤ ((dedup (listVarList L)).erase z₀).length :=
      hnd.length_le_of_subset fun z hz => by
        obtain ⟨h1, v, hv⟩ := hsub z hz
        rw [(nodup_dedup _).mem_erase_iff]
        exact ⟨fun e => hn v (e ▸ hv), h1⟩
    rw [List.length_erase_of_mem hz₀D, hlen] at h1
    have h2 : 0 < (dedup (listVarList L)).length := List.length_pos_of_mem hz₀D
    show varCount N < (dedup (listVarList L)).length
    omega

/-- Solving a side term `s` (other side terms `P`) with new side terms `Q`. -/
theorem measure_gen {σ : Nat → Tm} {s : Tm} {P Q : List Tm}
    (hK : ∀ z, listVars (s :: P) z → Key (σ z))
    (hQ : ∀ v, listVars Q v → ∃ z, s.vars z ∧ σ z = .var v)
    (hsz : (∀ z, listVars (s :: P) z → ∃ y, σ z = .var y) → tszSum Q < tsz s) :
    LexLt (varCount (P.map (Term.subst σ) ++ Q), tszSum (P.map (Term.subst σ) ++ Q))
      (varCount (s :: P), tszSum (s :: P)) := by
  have hN : ∀ v, listVars (P.map (Term.subst σ) ++ Q) v →
      ∃ z, listVars (s :: P) z ∧ σ z = .var v := by
    rintro v ⟨t, ht, hv⟩
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht
      obtain ⟨z, hz, hvz⟩ := Term.vars_subst.1 hv
      have hzL : listVars (s :: P) z := ⟨t₀, List.mem_cons_of_mem _ ht₀, hz⟩
      exact ⟨z, hzL, (hK z hzL).eq_var hvz⟩
    · obtain ⟨z, hz, e⟩ := hQ v ⟨t, ht, hv⟩
      exact ⟨z, ⟨s, List.mem_cons_self .., hz⟩, e⟩
  obtain ⟨hle, hlt⟩ := varCount_img hN
  by_cases hall : ∀ z, listVars (s :: P) z → ∃ y, σ z = .var y
  · have hP : tszSum (P.map (Term.subst σ)) = tszSum P := by
      simp only [tszSum, List.map_map]
      congr 1
      exact List.map_congr_left fun t ht => tsz_subst_vars fun x hx =>
        hall x ⟨t, List.mem_cons_of_mem _ ht, hx⟩
    have h2 := hsz hall
    have e1 : tszSum (P.map (Term.subst σ) ++ Q) = tszSum (P.map (Term.subst σ)) + tszSum Q := by
      simp [tszSum]
    have e2 : tszSum (s :: P) = tsz s + tszSum P := by simp [tszSum]
    rcases Nat.lt_or_eq_of_le hle with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, by omega⟩
  · refine Or.inl (hlt ?_)
    exact Classical.byContradiction fun hn => hall fun z hz =>
      Classical.byContradiction fun hy => hn ⟨z, hz, fun y e => hy ⟨y, e⟩⟩

/-- `m_e`. -/
noncomputable def meH (e : EFact Hom) : Nat × Nat :=
  (varCount (e.side.map Prod.snd), tszSum (e.side.map Prod.snd))

theorem meH_rename (e : EFact Hom) (π : Nat → Nat) (hπ : Bijective π) :
    meH (e.rename π) = meH e := by
  have : (e.rename π).side.map Prod.snd = (e.side.map Prod.snd).map (Term.subst (Term.ren π)) := by
    simp [EFact.rename, Side.rename]
  simp only [meH, this, varCount_ren hπ, tszSum_ren]

/-- **Hypothesis 3 of Proposition 3** for `E_hom`: `m_e` decreases along E-Solving. -/
theorem measure_eH {ch : RecipeChoice Hom} (ϕ : Frame Hom) (kb₀ kb : KB Hom)
    (hinit : Init ch sigHom ϕ kb₀) (hsat : SatStar Rhom ch kb₀ kb) (e₁ e₀ : EFact Hom)
    (hi : ESolvingInstance kb e₁ e₀) : LexLt (meH e₀) (meH e₁) := by
  obtain ⟨f, pre, post, Y, s, σ, he, hf, hs, hside, _, hsv, hσ, hd, rfl⟩ := hi
  have hinv := inv_reachH hinit hsat
  have hwf := reachable_wf hinit hsat
  have hE := (inv_reachE hinit hsat).memRen he
  have eold : meH e₁ = (varCount (s :: (pre ++ post).map Prod.snd),
      tszSum (s :: (pre ++ post).map Prod.snd)) := by
    simp only [meH, hside, Prod.mk.injEq]
    constructor
    · exact varCount_congr fun x => by simp [listVars, or_left_comm]
    · simp [tszSum, List.sum_append]; omega
  have hpp : ∀ q ∈ pre ++ post, q ∈ e₁.side := fun q hq => by
    rw [hside]; simp only [List.mem_append, List.mem_cons] at hq ⊢
    rcases hq with h | h <;> simp [h]
  have hLv : ∀ z, listVars (s :: (pre ++ post).map Prod.snd) z → e₁.Vars z := by
    rintro z ⟨t, ht, hz⟩
    rcases List.mem_cons.1 ht with rfl | ht
    · exact Or.inr (Or.inr ⟨(Y, t), by rw [hside]; simp, Or.inr hz⟩)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ht
      exact Or.inr (Or.inr ⟨q, hpp q hq, Or.inr hz⟩)
  rw [eold]
  show LexLt (varCount ((Side.subst σ (pre ++ post) ++ f.side.subst σ).map Prod.snd),
    tszSum ((Side.subst σ (pre ++ post) ++ f.side.subst σ).map Prod.snd)) _
  rw [List.map_append, side_subst_snd]
  rcases esolve_cases hinv hE hf hs hside hsv hσ hd with ⟨_, _, _, hK⟩ |
    ⟨g, ys, cs, _, hcs, _, h4, _, hv, _, heq, hev⟩
  · have hcan := MemRen.canon hwf hf hs
    refine measure_gen (fun z _ => hK z) ?_ ?_
    · rintro v ⟨t, ht, hvt⟩
      rw [side_subst_snd] at ht
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht₀
      obtain ⟨x, hx, hxt⟩ := hcan.2.1 p hp
      rw [hx, Term.subst_var] at hvt
      have hσx := (hK x).eq_var hvt
      have : (s.subst σ).vars v := by
        rw [hσ.1]; exact Term.vars_subst.2 ⟨x, hxt, by rw [hσx]; exact .here⟩
      obtain ⟨z, hz, hvz⟩ := Term.vars_subst.1 this
      exact ⟨z, hz, (hK z).eq_var hvz⟩
    · intro hall
      have hlt := side_sum_lt hcan (MemRen.wf hwf hf).1 σ
      rw [← hσ.1, tsz_subst_vars fun x hx => hall x ⟨s, List.mem_cons_self .., hx⟩] at hlt
      have : tszSum ((f.side.subst σ).map Prod.snd) = (f.side.map fun p => tsz (p.2.subst σ)).sum := by
        simp only [tszSum, Side.subst, List.map_map]; rfl
      rw [this]; exact hlt
  · have hvar : ∀ z, listVars (s :: (pre ++ post).map Prod.snd) z → ∃ y, σ z = .var y :=
      fun z hz => hv z (hev z (hLv z hz))
    refine measure_gen (fun z hz => ?_) ?_ ?_
    · obtain ⟨y, hy⟩ := hvar z hz; exact Or.inl ⟨y, hy⟩
    · rintro v ⟨t, ht, hvt⟩
      rw [side_subst_snd, h4, heq] at ht
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ht
      obtain ⟨z, hz, hvz⟩ := Term.vars_subst.1 hvt
      have hzs : s.vars z := by rw [hcs]; exact Term.occ_app.2 ⟨c, hc, hz⟩
      obtain ⟨y, hy⟩ := hvar z ⟨s, List.mem_cons_self .., hzs⟩
      exact ⟨z, hzs, (show Key (σ z) from Or.inl ⟨y, hy⟩).eq_var hvz⟩
    · intro hall
      rw [side_subst_snd, h4, heq, hcs]
      have hc : ∀ c ∈ cs, tsz (c.subst σ) = tsz c := fun c hc => tsz_subst_vars fun x hx =>
        hall x ⟨s, List.mem_cons_self .., by rw [hcs]; exact Term.occ_app.2 ⟨c, hc, hx⟩⟩
      simp only [tszSum, List.map_map, tsz_app]
      rw [List.map_congr_left (f := tsz ∘ Term.subst σ) (g := tsz) fun c h => hc c h]
      omega


/-- **Lemma 15, reduced to Lemma 16.**  For a uniform `⊕`, every fair run for `E_hom` is finite
as soon as every fair run adds finitely many solved deduction facts (hypothesis 1 of
Proposition 3, the paper's Lemma 16). -/
theorem hom_fair_terminates_of {ch : RecipeChoice Hom} (huni : Uniform ch)
    (h1 : ∀ ρ : Run Rhom ch sigHom, ρ.Fair → ∃ N, ∀ j d, ρ.AddD j d → d.Solved → j < N) :
    FairTerminates Rhom ch sigHom :=
  proposition3_fair Rhom ch sigHom huni mfH meH LexLt LexLt lexLt_wf lexLt_wf
    mfH_rename meH_rename h1 measure_fH measure_eH

end CK.HomT
