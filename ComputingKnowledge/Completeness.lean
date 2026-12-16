import ComputingKnowledge.OptInvariants

/-!
# Section 4.2 and Appendix A.2–A.3 — Completeness, and Theorem 1

Everything here is proved.  The soundness directions (`⇐`) of Theorem 1 follow from
Lemma 2; Lemma 3 and Proposition 1 are in `Equation.lean`, Lemma 4 and Proposition 2 in
`Reduction.lean`, and the auxiliary results for the `⇒` directions of Theorem 1 in
`Theorem1.lean`.  Propositions 1 and 2 hold for non-ground terms.
-/

namespace CK

variable {F : Type} {R : RewriteSystem F} {ϕ : Frame F} {ch : RecipeChoice F}

/-- The hypotheses shared by the completeness results: `(F, E)` is a saturated knowledge
base with `Init(ϕ) =⇒* (F, E)`, for the saturation of Figure 1 (`opt = none`) or the optimized
saturation of Section 6.1 (`opt = some gch`). -/
structure SatKBo (R : RewriteSystem F) (ch : RecipeChoice F) (opt : Option (GroundChoice F))
    (sig : Signature F) (ϕ : Frame F) (kb : KB F) : Prop where
  choice : ChoiceOK ch
  gchoice : OptOK opt
  reachable : ∃ kb₀, Init ch sig ϕ kb₀ ∧ OptStar R ch opt kb₀ kb
  saturated : Closed R ch opt kb

/-- The hypotheses for the saturation of Figure 1. -/
abbrev SatKB (R : RewriteSystem F) (ch : RecipeChoice F) (sig : Signature F) (ϕ : Frame F)
    (kb : KB F) : Prop := SatKBo R ch none sig ϕ kb

/-- A saturated knowledge base reachable with the rules of Figure 1. -/
theorem SatKB.mk' {sig : Signature F} {kb : KB F} (hch : ChoiceOK ch)
    (hr : ∃ kb₀, Init ch sig ϕ kb₀ ∧ SatStar R ch kb₀ kb) (hsat : Saturated R ch kb) :
    SatKB R ch sig ϕ kb := ⟨hch, trivial, hr, hsat⟩

variable {sig : Signature F} {kb : KB F} {opt : Option (GroundChoice F)}

/-- **Lemma 3**. -/
theorem lemma3 (hkb : SatKBo R ch opt sig ϕ kb) (e : EFact F) (he : e ∈ kb.eqs) (σ : Nat → Term F)
    (hg : ∀ p ∈ e.side, (p.2.subst σ).Ground ∧ Generated kb.facts (p.2.subst σ)) :
    ∃ ρ : Nat → Term F, (∀ p ∈ e.side, Gen kb.facts (ρ p.1) (p.2.subst σ)) ∧
      EqCons kb.eqs (e.U.subst ρ) (e.V.subst ρ) := by
  obtain ⟨_, hi, hr⟩ := hkb.reachable
  obtain ⟨ρ, -, h1, h2⟩ := lemma3_core (oreachable_wf hi hr) hkb.saturated hkb.gchoice _ e
    ⟨e, he, id, bijective_id, (EFact.rename_id e).symm⟩ σ Term.idS (Nat.le_refl _)
    fun p hp => (hg p hp).2
  exact ⟨ρ, h1, h2⟩

/-- **Proposition 1** (completeness, equation). -/
theorem proposition1 (hkb : SatKBo R ch opt sig ϕ kb) {M N t : Term F}
    (hM : Gen kb.facts M t) (hN : Gen kb.facts N t) : EqCons kb.eqs M N := by
  obtain ⟨_, hi, hr⟩ := hkb.reachable
  exact prop1_core (oreachable_wf hi hr) hkb.saturated hkb.gchoice _ M N t (Nat.le_refl _) hM hN

open Classical in
/-- **Lemma 8**: generation is stable under instantiation of the variables of the term
(see `Gen.subst` for the general form). -/
theorem lemma8 {Fs : List (DFact F)} {W t : Term F} (hW : Gen Fs W t) (σ Rx : Nat → Term F)
    (hx : ∀ x, t.vars x → Gen Fs (Rx x) (σ x)) :
    Gen Fs (W.subst fun y => if t.vars y then Rx y else .var y) (t.subst σ) := by
  have h := hW.subst (ρ := fun y => if t.vars y then Rx y else .var y)
    (σ := fun y => if t.vars y then σ y else .var y) (fun y => by
      by_cases hy : t.vars y
      · simp only [hy, ite_true]; exact hx y hy
      · simp only [hy, ite_false]; exact .var y)
  have e : t.subst (fun y => if t.vars y then σ y else .var y) = t.subst σ :=
    Term.subst_congr fun x hx => by simp [hx]
  rwa [e] at h


open Classical in
/-- **Lemma 9**.  The hypotheses `hd` and `hvars` are conditions of Definition 3 on `f`
(distinct recipe variables, `var(t) ⊆ var(t₁, …, tₙ)`). -/
theorem lemma9 (hkb : SatKBo R ch opt sig ϕ kb) (f : DFact F) (hs : f.Solved) (hd : f.side.Distinct)
    (hvars : ∀ x, f.t.vars x → ∃ p ∈ f.side, p.2.vars x)
    (hfix : UpdateFixes ch kb f) (σ : Nat → Term F)
    (hg : ∀ p ∈ f.side, Generated kb.facts (p.2.subst σ)) :
    ∃ (W : Term F) (ρ : Nat → Term F), Gen kb.facts W (f.t.subst σ) ∧
      (∀ p ∈ f.side, Gen kb.facts (ρ p.1) (p.2.subst σ)) ∧ EqCons kb.eqs W (f.R.subst ρ) := by
  obtain ⟨_, hi, hr⟩ := hkb.reachable
  let SV : Nat → Prop := fun y => ∃ p ∈ f.side, p.2 = .var y
  have hgen : ∀ y, SV y → Generated kb.facts (σ y) := by
    rintro y ⟨p, hp, hpy⟩
    have := hg p hp
    rwa [hpy, Term.subst_var] at this
  let ρ' : Nat → Term F := fun y => if h : SV y then Classical.choose (hgen y h) else .var y
  let σ' : Nat → Term F := fun y => if SV y then σ y else .var y
  have hρσ : ∀ y, Gen kb.facts (ρ' y) (σ' y) := by
    intro y
    by_cases h : SV y
    · simp only [ρ', σ', h, dite_true, ite_true]; exact Classical.choose_spec (hgen y h)
    · simp only [ρ', σ', h, dite_false, ite_false]; exact .var y
  have htσ : f.t.subst σ' = f.t.subst σ := by
    apply Term.subst_congr
    intro x hx
    obtain ⟨p, hp, hpx⟩ := hvars x hx
    obtain ⟨y, hy⟩ := hs p hp
    rw [hy] at hpx
    simp [Term.vars] at hpx
    subst hpx
    simp only [σ', show SV x from ⟨p, hp, hy⟩, ite_true]
  -- there is `W₀` with `F ⊢^{W₀} t` and `E ⊨ W₀ ∼ R{Xᵢ ↦ xᵢ}`
  have key : ∃ W₀, Gen kb.facts W₀ f.t ∧ EqCons kb.eqs W₀ (f.R.subst f.side.toSubst) := by
    by_cases hgt : Generated kb.facts f.t
    · -- redundant fact
      have hW := hkb.choice kb.facts f hgt
      have hsub := hfix _ (.redundant hs hd hW)
      obtain ⟨g, hg', π, _, hgπ⟩ := hsub.2 _ (List.mem_cons_self ..)
      have hside : g.side = [] := by
        have := congrArg EFact.side hgπ
        simp only [EFact.rename, Side.rename] at this
        exact List.map_eq_nil_iff.1 this.symm
      have hinst := EqCons.inst g hg' (by simp [EFact.Solved, Side.Solved, hside])
        (by simp [Side.Distinct, hside]) (Term.ren π)
      have htoS : g.side.toSubst = (Term.idS : Nat → Term F) := by
        funext X; simp [Side.toSubst, hside, Term.idS]
      rw [htoS, Term.subst_id, Term.subst_id] at hinst
      refine ⟨_, hW, ?_⟩
      have e1 := congrArg EFact.U hgπ
      have e2 := congrArg EFact.V hgπ
      simp only [EFact.rename] at e1 e2
      rw [e1, e2]; exact hinst
    · -- useful fact: impossible, its canonical form would be (up to renaming) in `F`
      exfalso
      obtain ⟨f', hc⟩ := exists_canonical f
      have hsub := hfix _ (.useful hs hgt f' hc)
      obtain ⟨g, hg', π, _, hgπ⟩ := hsub.1 _ (List.mem_cons_self ..)
      apply hgt
      have hgd := oreachable_distinct hi hr g hg'
      have hgs : g.Solved := by
        have : f'.Solved := fun p hp => hs p (hc.1.canon_side p hp)
        rw [hgπ] at this
        exact Side.solved_rename this
      have ht : f.t = g.t.subst (Term.ren π) := by rw [← hc.1.canon_t, hgπ]; rfl
      rw [ht]
      refine ⟨_, .fact g hg' hgs (Term.ren π) (Term.comp g.side.toSubst (Term.ren π)) (Term.ren π)
        (fun X hX => ?_) (fun p hp => ?_)⟩
      · simp only [Term.comp, toSubst_of_not_key hX, Term.subst_var]; exact .var _
      · obtain ⟨x, hx⟩ := hgs p hp
        obtain ⟨X, u⟩ := p
        simp only at hx; subst hx
        simp only [Term.comp, lookup_of_mem hgd hp, Term.subst_var, Term.ren]
        exact .var _
  obtain ⟨W₀, hW₀, hEq⟩ := key
  refine ⟨W₀.subst ρ', Term.comp f.side.toSubst ρ', htσ ▸ hW₀.subst hρσ, fun p hp => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hs p hp
    obtain ⟨X, u⟩ := p
    simp only at hx; subst hx
    have hsv : SV x := ⟨_, hp, rfl⟩
    have := hρσ x
    simp only [σ', hsv, ite_true] at this
    simpa [Term.comp, lookup_of_mem hd hp] using this
  · rw [← Term.subst_subst]; exact hEq.subst ρ'

/-- **Lemma 4**.  `hd`, `hsep`, `hvars` are conditions of Definition 3 on `f` (distinct
recipe variables, recipe and term variables of different sorts, `var(t) ⊆ var(t₁, …, tₙ)`). -/
theorem lemma4 (hkb : SatKBo R ch opt sig ϕ kb) (f : DFact F) (hd : f.side.Distinct) (hsep : f.Sep)
    (hvars : ∀ x, f.t.vars x → ∃ p ∈ f.side, p.2.vars x) (hfix : UpdateFixes ch kb f)
    (σ : Nat → Term F)
    (hg : ∀ p ∈ f.side, (p.2.subst σ).Ground ∧ Generated kb.facts (p.2.subst σ)) :
    ∃ (W : Term F) (ρ : Nat → Term F), Gen kb.facts W (f.t.subst σ) ∧
      (∀ p ∈ f.side, Gen kb.facts (ρ p.1) (p.2.subst σ)) ∧ EqCons kb.eqs W (f.R.subst ρ) := by
  obtain ⟨_, hi, hr⟩ := hkb.reachable
  obtain ⟨W, ρ, -, h1, h2, h3⟩ := lemma4_core (oreachable_wf hi hr) (oreachable_varsOK hi hr)
    hkb.saturated hkb.gchoice hkb.choice _ f hd hsep hvars hfix σ Term.idS (fun X => ⟨_, .var X⟩)
    (Nat.le_refl _) fun p hp => (hg p hp).2
  exact ⟨W, ρ, h1, h2, h3⟩

/-- **Proposition 2** (completeness, reduction). -/
theorem proposition2 (hterm : Terminating R) (hkb : SatKBo R ch opt sig ϕ kb) {M t : Term F}
    (hM : Gen kb.facts M t) (hred : ¬ NormalForm R t) :
    ∃ M' t', Gen kb.facts M' t' ∧ Plus (Step R) t t' ∧ EqCons kb.eqs M M' := by
  obtain ⟨_, hi, hr⟩ := hkb.reachable
  exact prop2_core (oreachable_wf hi hr) (oreachable_varsOK hi hr) hkb.saturated hkb.gchoice hkb.choice
    (nf_var hterm) _ M t (Nat.le_refl _) hM hred

/-! ### Theorem 1 -/

open Classical in
/-- **Theorem 1**, item 1, completeness direction (`⇒`).  The names of `M` that do not
occur in `ϕ` are replaced by fresh variables (`hideAtom`), `t↓` is reached from `Mϕ` by
Proposition 2, and the names are put back at the end; the names of `M` that do not occur in
`t↓` only occur at positions that do not contribute to `t↓`, and Proposition 1 removes them. -/
theorem theorem1_1_complete (hconv : Convergent R) (hkb : SatKBo R ch opt sig ϕ kb) {t tn : Term F}
    (htn : IsNF R t tn) (M : Term F) (hM : IsRecipe ϕ M) (hMs : sig.Over M)
    (h : EqE R (ϕ.apply M) t) :
    ∃ N, EqCons kb.eqs M N ∧ Gen (plusNames ϕ t kb.facts) N tn := by
  obtain ⟨_, hi, hr⟩ := hkb.reachable
  have hwf := oreachable_wf hi hr
  have hMtn : Star (Step R) (ϕ.apply M) tn := star_of_eqE hconv (h.trans htn.1.conv) htn.2
  obtain ⟨A, hA, hE⟩ := complete_core hconv hwf (oreachable_varsOK hi hr) hkb.saturated
    hkb.gchoice hkb.choice (oreachable_covered hi hr) hM hMs hMtn htn.2
  have htn0 : ∀ x, ¬ tn.vars x := fun x hx => apply_noVars hM.2 x (hMtn.occ hx)
  let u := tn.bind (hideAtom ϕ)
  -- remove the variables of `A` that do not occur in `u`
  let θ : Nat → Term F := fun z => if u.vars z then .var z else .var 0
  have hA₁ : Gen kb.facts (A.subst θ) u := by
    have := hA.subst (ρ := θ) (σ := θ) (fun y => by
      by_cases hy : u.vars y
      · simp only [θ, hy, ite_true]; exact .var y
      · simp only [θ, hy, ite_false]; exact .var 0)
    rwa [Term.subst_congr (t := u) (σ := θ) (τ := Term.idS)
      (fun z hz => by simp only [θ, hz, ite_true]; rfl), Term.subst_id] at this
  have hE₁ : EqCons kb.eqs (M.bind (hideAtom ϕ)) (A.subst θ) :=
    hE.trans (prop1_core hwf hkb.saturated hkb.gchoice _ _ _ _ (Nat.le_refl _) hA hA₁)
  have hvA : ∀ z, (A.subst θ).vars z → u.vars z ∨ z = 0 := by
    intro z hz
    obtain ⟨b, _, hzb⟩ := Term.occ_bind.1 hz
    cases b with
    | name n => simp at hzb
    | param w => simp at hzb
    | var y =>
      by_cases hy : u.vars y
      · simp only [Term.substAtom_var, θ, hy, ite_true] at hzb
        have : z = y := by simpa [Term.vars] using hzb
        exact Or.inl (this ▸ hy)
      · simp only [Term.substAtom_var, θ, hy, ite_false] at hzb
        exact Or.inr (by simpa [Term.vars] using hzb)
  -- put the names back
  let θ₂ : Nat → Term F := fun z => if (A.subst θ).vars z ∨ u.vars z then showS z else .var z
  refine ⟨(A.subst θ).subst showS, ?_, ?_⟩
  · have := hE₁.subst showS
    rwa [show_hide ϕ hM.2] at this
  · have hgen : ∀ z, Gen (plusNames ϕ t kb.facts) (θ₂ z) (θ₂ z) := by
      intro z
      by_cases hz : (A.subst θ).vars z ∨ u.vars z
      · simp only [θ₂, hz, ite_true]
        have hu : u.vars z ∨ z = 0 := hz.elim (hvA z) Or.inl
        rcases hu with hu | rfl
        · obtain ⟨n, rfl, hn, hnF⟩ := vars_hide htn0 hu
          simp only [showS, show 1 ≤ n + 1 by omega, ite_true, Nat.add_sub_cancel]
          have hfact : (⟨.name n, .name n, []⟩ : DFact F) ∈ plusNames ϕ t kb.facts := by
            simp only [plusNames, List.mem_append, List.mem_map, List.mem_filter]
            refine Or.inr ⟨n, ⟨mem_nameList.2 (htn.1.occ hn), ?_⟩, rfl⟩
            rcases names_apply hM.1.2 (hMtn.occ hn) with h' | h'
            · simpa using hM.1.1 n h'
            · exact absurd h' hnF
          have := Gen.fact (Fs := plusNames ϕ t kb.facts) _ hfact (fun _ h => by simp at h)
            Term.idS Term.idS Term.idS (fun X _ => .var X) (fun _ h => by simp at h)
          simpa using this
        · simp only [showS, show ¬ 1 ≤ 0 by omega, ite_false]; exact .var 0
      · simp only [θ₂, hz, ite_false]; exact .var z
    have := (hA₁.mono (fun f hf => List.mem_append_left _ hf)).subst hgen
    rw [Term.subst_congr (t := A.subst θ) (σ := θ₂) (τ := showS)
        (fun z hz => by simp only [θ₂, show _ ∨ _ from Or.inl hz, ite_true]),
      Term.subst_congr (t := u) (σ := θ₂) (τ := showS)
        (fun z hz => by simp only [θ₂, show _ ∨ _ from Or.inr hz, ite_true]),
      show_hide ϕ htn0] at this
    exact this

open Classical in
/-- **Theorem 1**, item 2, completeness direction (`⇒`). -/
theorem theorem1_2_complete (hconv : Convergent R) (hkb : SatKBo R ch opt sig ϕ kb) (M N : Term F)
    (hM : IsRecipe ϕ M) (hN : IsRecipe ϕ N) (hMs : sig.Over M) (hNs : sig.Over N)
    (h : EqIn R ϕ M N) : EqCons kb.eqs M N := by
  obtain ⟨_, hi, hr⟩ := hkb.reachable
  have hwf := oreachable_wf hi hr
  obtain ⟨u, hu, hnf⟩ := exists_nf hconv.1 (ϕ.apply M)
  have hNu : Star (Step R) (ϕ.apply N) u := star_of_eqE hconv (h.symm.trans hu.conv) hnf
  obtain ⟨A, hA, hEA⟩ := complete_core hconv hwf (oreachable_varsOK hi hr) hkb.saturated
    hkb.gchoice hkb.choice (oreachable_covered hi hr) hM hMs hu hnf
  obtain ⟨B, hB, hEB⟩ := complete_core hconv hwf (oreachable_varsOK hi hr) hkb.saturated
    hkb.gchoice hkb.choice (oreachable_covered hi hr) hN hNs hNu hnf
  have hAB := prop1_core hwf hkb.saturated hkb.gchoice _ _ _ _ (Nat.le_refl _) hA hB
  have := (hEA.trans (hAB.trans hEB.symm)).subst showS
  rwa [show_hide ϕ hM.2, show_hide ϕ hN.2] at this

/-- **Theorem 1**, item 1, soundness direction (`⇐`); holds for any knowledge base reachable
from `Init(ϕ)`, saturated or not. -/
theorem theorem1_1_sound {kb₀ : KB F} (hinit : Init ch sig ϕ kb₀) (hsat : OptStar R ch opt kb₀ kb)
    {t tn : Term F} (htn : IsNF R t tn) (M N : Term F) (hMN : EqCons kb.eqs M N)
    (hN : Gen (plusNames ϕ t kb.facts) N tn) : EqE R (ϕ.apply M) t :=
  ((olemma2 hinit hsat t).2 M N hMN).trans
    ((ogen_recipeFor hinit hsat t hN).2.trans (htn.1.conv.symm))

/-- **Theorem 1**, item 2, soundness direction (`⇐`). -/
theorem theorem1_2_sound {kb₀ : KB F} (hinit : Init ch sig ϕ kb₀) (hsat : OptStar R ch opt kb₀ kb)
    (M N : Term F) (hMN : EqCons kb.eqs M N) : EqIn R ϕ M N :=
  (olemma2 hinit hsat M).2 M N hMN

/-- **Theorem 1** (soundness and completeness).  Let `ϕ` be a frame and `(F, E)` a saturated
knowledge base with `Init(ϕ) =⇒* (F, E)`, `t ∈ T(F, N)` and `F⁺ = F ∪ {[n ▷ n] | n ∈ fn(t) ∖ bn(ϕ)}`.

1. for every recipe `M`, `Mϕ =_E t ⇔ ∃ N, E ⊨ M ∼ N ∧ F⁺ ⊢^N t↓`;
2. for all recipes `M, N`, `(M =_E N)ϕ ⇔ E ⊨ M ∼ N`. -/
theorem theorem1 (hconv : Convergent R) (hkb : SatKBo R ch opt sig ϕ kb) {t tn : Term F}
    (htn : IsNF R t tn) :
    (∀ M, IsRecipe ϕ M → sig.Over M →
      (EqE R (ϕ.apply M) t ↔ ∃ N, EqCons kb.eqs M N ∧ Gen (plusNames ϕ t kb.facts) N tn)) ∧
    (∀ M N, IsRecipe ϕ M → IsRecipe ϕ N → sig.Over M → sig.Over N →
      (EqIn R ϕ M N ↔ EqCons kb.eqs M N)) :=
  ⟨fun M hM hMs => ⟨theorem1_1_complete hconv hkb htn M hM hMs,
      fun ⟨N, hMN, hN⟩ => by
        obtain ⟨_, hi, hr⟩ := hkb.reachable
        exact theorem1_1_sound hi hr htn M N hMN hN⟩,
   fun M N hM hN hMs hNs => ⟨theorem1_2_complete hconv hkb M N hM hN hMs hNs, by
      obtain ⟨_, hi, hr⟩ := hkb.reachable
      exact theorem1_2_sound hi hr M N⟩⟩

end CK
