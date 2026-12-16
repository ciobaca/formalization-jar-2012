import ComputingKnowledge.Fairness

/-!
# Section 5.3 — Completeness for fair runs (generation)

Lemma 16 of the paper uses Proposition 2 "because of fairness (rather than saturation)".
This file proves the generation part of Lemma 4 and of Proposition 2 for a fair run: what a
saturated knowledge base generates at once, a fair run generates at some later step.

* `fair_lemma4`: if a fact `f` is present at step `i` and the instances `tᵢσ` of its side
  conditions are generated at step `i`, then `tσ` is generated at some step `j ≥ i`
  (F-Solving, by induction on `Σ |tᵢσ|`).
* `fair_prop2`: if `t` is generated at step `i` and is reducible, then some `t'` with
  `t →⁺ t'` is generated at some step `j ≥ i` (Narrowing, by induction on `|t|`).

The recipes and equations of Lemmas 4, 9 and Proposition 2 are not needed for termination,
and are left out: fairness (`Run.Fair`) only asks for the terms of solved facts to be
generated eventually.
-/

namespace CK

variable {F : Type} {R : RewriteSystem F} {ch : RecipeChoice F} {sig : Signature F}

open Classical

theorem Generated.mono {Fs Fs' : List (DFact F)} (hsub : ∀ f ∈ Fs, f ∈ Fs') {t : Term F}
    (h : Generated Fs t) : Generated Fs' t := by
  obtain ⟨N, hN⟩ := h; exact ⟨N, hN.mono hsub⟩

/-- An instance of the term of a solved fact whose term is generated is generated, if the
instances of its side conditions are. -/
theorem gen_solved_inst {Fs : List (DFact F)} {f : DFact F} (hs : f.Solved) (hv : f.VarsOK)
    (hgt : Generated Fs f.t) {σ : Nat → Term F}
    (hg : ∀ p ∈ f.side, Generated Fs (p.2.subst σ)) : Generated Fs (f.t.subst σ) := by
  obtain ⟨W, hW⟩ := hgt
  have hx : ∀ x, f.t.vars x → Generated Fs (σ x) := by
    intro x hx
    obtain ⟨p, hp, hpx⟩ := hv x hx
    obtain ⟨y, hy⟩ := hs p hp
    rw [hy] at hpx
    have e : x = y := by simpa [Term.vars] using hpx
    have := hg p hp
    rw [hy, Term.subst_var, ← e] at this
    exact this
  exact ⟨_, lemma8 hW σ (fun x => if h : f.t.vars x then Classical.choose (hx x h) else .var x)
    (fun x h => by simp only [h, dite_true]; exact Classical.choose_spec (hx x h))⟩

namespace Run

variable (ρ : Run R ch sig)

theorem gen_later {i j : Nat} (h : i ≤ j) {t : Term F} (ht : Generated (ρ.s i).facts t) :
    Generated (ρ.s j).facts t :=
  ht.mono fun _ hg => ρ.facts_mono h hg

theorem varsOK (i : Nat) : (ρ.s i).VarsOK := reachable_varsOK ρ.init (ρ.reach i)

variable {ρ}

/-- **Lemma 4 for fair runs** (generation). -/
theorem fair_lemma4 (hfair : ρ.Fair) (n : Nat) :
    ∀ (i : Nat) (f : DFact F), DPresent (ρ.s i) f → f.side.Distinct → f.Sep → f.VarsOK →
      ∀ σ : Nat → Term F, (f.side.map fun p => tsz (p.2.subst σ)).sum ≤ n →
      (∀ p ∈ f.side, Generated (ρ.s i).facts (p.2.subst σ)) →
      ∃ j, i ≤ j ∧ Generated (ρ.s j).facts (f.t.subst σ) := by
  induction n with
  | zero =>
    intro i f hpres hd hsep hv σ hn hg
    by_cases hs : f.Solved
    · exact ⟨i, Nat.le_refl _, gen_solved_inst hs hv
        (hpres.elim (fun h => h.2) fun h => absurd hs h.1) hg⟩
    · exfalso
      obtain ⟨p, hp, _⟩ := not_solved hs
      have := le_sum_of_mem' (g := fun p : Nat × Term F => tsz (p.2.subst σ)) hp
      have := tsz_pos (p.2.subst σ)
      omega
  | succ n ih =>
    intro i f hpres hd hsep hv σ hn hg
    by_cases hs : f.Solved
    · exact ⟨i, Nat.le_refl _, gen_solved_inst hs hv
        (hpres.elim (fun h => h.2) fun h => absurd hs h.1) hg⟩
    have hmemf : MemRen f (ρ.s i).facts := (hpres.resolve_left fun h => hs h.1).2
    obtain ⟨⟨X, u⟩, hXu, huv⟩ := not_solved hs
    simp only at huv
    obtain ⟨pre, post, hside⟩ := List.append_of_mem hXu
    have hX : ∀ p ∈ pre ++ post, p.1 ≠ X := by rw [hside] at hd; exact Side.key_fresh hd
    have hfV : ∀ y, f.Vars y → y ≤ f.maxVar := fun y hy => DFact.le_maxVar hy
    have hmem : ∀ p ∈ pre ++ post, p ∈ f.side := fun p hp => hside ▸ mem_of_mem_remove hp
    have hwf := ρ.wf i
    have hvk := ρ.varsOK i
    obtain ⟨W₀, hW₀⟩ : Generated (ρ.s i).facts (u.subst σ) := hg _ hXu
    obtain ⟨f₂, hf₂, hs₂, τ, ρ₂, -, huτ, -, hgen₂⟩ := hW₀.inv (subst_not_var huv σ)
    have hc₂ := hwf.canon f₂ hf₂ hs₂
    have hd₂ := hwf.distinct f₂ hf₂
    have hsp₂ := hwf.sepD f₂ hf₂
    have hv₂ := hvk f₂ hf₂
    obtain ⟨π₂, hπ₂, hfar⟩ := rename_apart f₂ f.maxVar
    have hπ₂b := hπ₂
    obtain ⟨π₂', hl₂, hr₂⟩ := hπ₂
    have hfar' : ∀ y, f₂.Vars y → f.maxVar < π₂ y :=
      fun y hy => hfar _ (DFact.vars_rename_of hy)
    let θ : Nat → Term F := fun y => if y ≤ f.maxVar then σ y else τ (π₂' y)
    have hθf : ∀ v : Term F, (∀ y, v.vars y → f.Vars y) → v.subst θ = v.subst σ := by
      intro v hv'; apply Term.subst_congr; intro y hy
      exact ite_eq_left (hfV y (hv' y hy))
    have hθ₂ : ∀ v : Term F, (∀ y, v.vars y → f₂.Vars y) →
        (v.subst (Term.ren π₂)).subst θ = v.subst τ := by
      intro v hv'; rw [subst_ren]; apply Term.subst_congr; intro y hy
      have := hfar' y (hv' y hy)
      show (if π₂ y ≤ f.maxVar then _ else _) = _
      rw [ite_eq_right (by omega), hl₂]
    have huvars : ∀ y, u.vars y → f.Vars y := fun y hy => Or.inr (Or.inr ⟨_, hXu, Or.inr hy⟩)
    have hunif : (f₂.rename π₂).t.subst θ = u.subst θ := by
      show (f₂.t.subst (Term.ren π₂)).subst θ = _
      rw [hθ₂ _ (fun y hy => Or.inr (Or.inl hy)), hθf u huvars]
      exact huτ.symm
    obtain ⟨σm, hσm⟩ := exists_mgu ⟨θ, hunif⟩
    obtain ⟨σ', hσ'⟩ := hσm.2.1 θ hunif
    have hσθ : ∀ v : Term F, (v.subst σm).subst σ' = v.subst θ := by
      intro v; rw [Term.subst_subst]; apply Term.subst_congr; intro x _; exact (hσ' x).symm
    have hdisj : ∀ x, f.Vars x → ¬ (f₂.rename π₂).Vars x := fun x hx hx' => by
      have := hfV x hx; have := hfar x hx'; omega
    obtain ⟨f₀, hf₀⟩ : ∃ f₀ : DFact F, f₀ =
        ⟨f.R.subst (Term.upd Term.idS X (f₂.rename π₂).R), f.t.subst σm,
          Side.subst σm (pre ++ post) ++ (f₂.rename π₂).side.subst σm⟩ := ⟨_, rfl⟩
    have hwf₀ := fSolving_fact_wf hd hsep (Side.distinct_rename hπ₂b hd₂)
      (DFact.sep_rename hsp₂ hπ₂b) hside hσm hdisj
    have hv₀ := fSolving_fact_varsOK hv (DFact.varsOK_rename hv₂ π₂) hside hσm
    rw [← hf₀] at hwf₀ hv₀
    have ht₀ : f₀.t = f.t.subst σm := by rw [hf₀]
    have hS₀ : f₀.side = Side.subst σm (pre ++ post) ++ (f₂.rename π₂).side.subst σm := by
      rw [hf₀]
    have hside₀ : ∀ p ∈ f₀.side, (∃ q ∈ pre ++ post, p = (q.1, q.2.subst σm)) ∨
        (∃ q ∈ f₂.side, p = (π₂ q.1, (q.2.subst (Term.ren π₂)).subst σm)) := by
      intro p hp
      rw [hS₀] at hp
      rcases side_mem_app hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · exact Or.inl ⟨q, hq, rfl⟩
      · obtain ⟨q₀, hq₀, rfl⟩ := Side.mem_rename_iff.1 hq
        exact Or.inr ⟨q₀, hq₀, rfl⟩
    have hval₁ : ∀ q ∈ pre ++ post, (q.2.subst σm).subst σ' = q.2.subst σ := fun q hq => by
      rw [hσθ]; exact hθf _ (fun y hy => Or.inr (Or.inr ⟨q, hmem q hq, Or.inr hy⟩))
    have hval₂ : ∀ q ∈ f₂.side,
        ((q.2.subst (Term.ren π₂)).subst σm).subst σ' = q.2.subst τ := fun q hq => by
      rw [hσθ]; exact hθ₂ _ (fun y hy => Or.inr (Or.inr ⟨q, hq, Or.inr hy⟩))
    have hlt : (f₀.side.map fun p => tsz (p.2.subst σ')).sum ≤ n := by
      have h1 := side_sum_lt hc₂ hd₂ τ
      rw [← huτ] at h1
      have A : ((Side.subst σm (pre ++ post)).map fun p => tsz (p.2.subst σ')).sum =
          ((pre ++ post).map fun p => tsz (p.2.subst σ)).sum := by
        simp only [Side.subst, List.map_map]
        exact sum_map_congr fun q hq => by
          show tsz ((q.2.subst σm).subst σ') = tsz (q.2.subst σ)
          rw [hval₁ q hq]
      have B : ((Side.subst σm (f₂.rename π₂).side).map fun p => tsz (p.2.subst σ')).sum =
          (f₂.side.map fun p => tsz (p.2.subst τ)).sum := by
        simp only [Side.subst, DFact.rename, Side.rename, List.map_map]
        exact sum_map_congr fun q hq => by
          show tsz (((q.2.subst (Term.ren π₂)).subst σm).subst σ') = tsz (q.2.subst τ)
          rw [hval₂ q hq]
      have C : (f.side.map fun p => tsz (p.2.subst σ)).sum =
          ((pre ++ post).map fun p => tsz (p.2.subst σ)).sum + tsz (u.subst σ) := by
        rw [hside]
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
        omega
      rw [hS₀, List.map_append, List.sum_append, A, B]
      omega
    have hg₀ : ∀ p ∈ f₀.side, Generated (ρ.s i).facts (p.2.subst σ') := by
      intro p hp
      rcases hside₀ p hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · show Generated _ ((q.2.subst σm).subst σ')
        rw [hval₁ q hq]; exact hg q (hmem q hq)
      · show Generated _ (((q.2.subst (Term.ren π₂)).subst σm).subst σ')
        rw [hval₂ q hq]
        exact ⟨_, hgen₂ q hq⟩
    -- fairness: the instance of F-Solving is eventually taken
    obtain ⟨j, hij, hpres₀⟩ := hfair.fSolving i f f₀
      ⟨f₂.rename π₂, pre, post, X, u, σm, hmemf, ⟨f₂, hf₂, π₂, hπ₂b, rfl⟩,
        Side.solved_rename' hs₂ π₂, hside, hX, huv, hσm, hdisj, hf₀⟩
    obtain ⟨j', hjj', hgen'⟩ := ih j f₀ hpres₀ hwf₀.1 hwf₀.2 hv₀ σ' hlt
      (fun p hp => ρ.gen_later hij (hg₀ p hp))
    refine ⟨j', Nat.le_trans hij hjj', ?_⟩
    have e1 : f₀.t.subst σ' = f.t.subst σ := by
      rw [ht₀, hσθ]; exact hθf _ (fun y hy => Or.inr (Or.inl hy))
    rwa [← e1]


/-- **Proposition 2 for fair runs** (generation): a reducible generated term has a reduct
that is generated later. -/
theorem fair_prop2 (hfair : ρ.Fair) (hnv : ∀ y, NormalForm R (.var y)) (n : Nat) :
    ∀ (i : Nat) (M t : Term F), tsz t ≤ n → Gen (ρ.s i).facts M t → ¬ NormalForm R t →
      ∃ j, i ≤ j ∧ ∃ t', Plus (Step R) t t' ∧ Generated (ρ.s j).facts t' := by
  induction n with
  | zero => intro i M t hn; have := tsz_pos t; omega
  | succ n ih =>
    intro i M t hn hM hred
    have hwf := ρ.wf i
    have hvk := ρ.varsOK i
    have ht : ∀ y, t ≠ .var y := by rintro y rfl; exact hred (hnv y)
    obtain ⟨f₀, hf₀, hs₀, σ, ρM, rfl, ht₀, ⟨guM, hρM⟩, hgenM⟩ := hM.inv ht
    have hc₀ := hwf.canon f₀ hf₀ hs₀
    have hd₀ := hwf.distinct f₀ hf₀
    have hsp₀ := hwf.sepD f₀ hf₀
    have hv₀ := hvk f₀ hf₀
    by_cases hcase : ∃ p ∈ f₀.side, ¬ NormalForm R (p.2.subst σ)
    · -- Case 1: some `xⱼσ` is reducible
      obtain ⟨p, hp, hnf⟩ := hcase
      obtain ⟨x, hx, hxt⟩ := hc₀.2.1 p hp
      have hlt := side_small hc₀ ht₀ hp
      have hgenp := hgenM p hp
      rw [hx, Term.subst_var] at hlt hnf hgenp
      obtain ⟨j, hij, u₁, hplus₁, M₁, hgen₁⟩ := ih i (ρM p.1) (σ x) (by omega) hgenp hnf
      have hsub : ∀ g ∈ (ρ.s i).facts, g ∈ (ρ.s j).facts := fun g hg => ρ.facts_mono hij hg
      refine ⟨j, hij, f₀.t.subst (Term.upd σ x u₁), ?_, ?_⟩
      · rw [ht₀]
        refine plus_subst f₀.t (fun y _ => ?_) hxt ?_
        · by_cases hyx : y = x
          · rw [hyx, Term.upd_same]; exact hplus₁.star
          · rw [Term.upd_other _ _ hyx]; exact .refl _
        · rw [Term.upd_same]; exact hplus₁
      · refine ⟨_, Gen.fact f₀ (hsub f₀ hf₀) hs₀ _ (Term.upd ρM p.1 M₁) guM (fun Y hY => ?_)
          (fun q hq => ?_)⟩
        · have hne : Y ≠ p.1 := fun e => hY p hp e.symm
          rw [Term.upd_other _ _ hne]; exact (hρM Y hY).mono hsub
        · by_cases hqp : q.1 = p.1
          · rw [Side.eq_of_key hd₀ hq hp hqp, Term.upd_same, hx, Term.subst_var,
              Term.upd_same]
            exact hgen₁
          · obtain ⟨y, hy, _⟩ := hc₀.2.1 q hq
            have hyx : y ≠ x := by
              intro e; apply hqp
              exact hc₀.2.2 q hq p hp (by rw [hy, hx, e])
            rw [Term.upd_other _ _ hqp, hy, Term.subst_var, Term.upd_other _ _ hyx]
            have := hgenM q hq
            rw [hy, Term.subst_var] at this
            exact this.mono hsub
    · -- Case 2: the redex is at a non-variable position of the term of `f₀`
      subst ht₀
      have hnfv : ∀ y, f₀.t.vars y → NormalForm R (σ y) := by
        intro y hy
        obtain ⟨p, hp, hpy⟩ := hv₀ y hy
        obtain ⟨x, hx⟩ := hs₀ p hp
        rw [hx] at hpy
        have hyx : y = x := by simpa [Term.vars] using hpy
        rw [hyx]
        refine Classical.byContradiction fun hn => hcase ⟨p, hp, ?_⟩
        rw [hx, Term.subst_var]; exact hn
      obtain ⟨t₁, hst⟩ : ∃ v, Step R (f₀.t.subst σ) v :=
        Classical.byContradiction fun h => hred fun v hv => h ⟨v, hv⟩
      obtain ⟨D, l, r, τ, hlr, hDe⟩ : ∃ (D : Ctx F) (l r : Term F) (τ : Nat → Term F),
          (l, r) ∈ R.rules ∧ f₀.t.subst σ = D.fill (l.subst τ) := by
        have key : ∀ T, Step R T t₁ → T = f₀.t.subst σ → ∃ (D : Ctx F) (l r : Term F)
            (τ : Nat → Term F), (l, r) ∈ R.rules ∧ f₀.t.subst σ = D.fill (l.subst τ) := by
          intro T hT e
          cases hT with
          | mk D l r τ hlr => exact ⟨D, l, r, τ, hlr, e.symm⟩
        exact key _ hst rfl
      obtain ⟨C, u', hCu, hu'v, hu'l⟩ := redex_decomp hlr D f₀.t hDe hnfv
      obtain ⟨π, hπ, hfar⟩ := rename_apart f₀ l.maxVar
      have hπb := hπ
      obtain ⟨π', hl, hr⟩ := hπ
      have hfar' : ∀ y, f₀.Vars y → l.maxVar < π y :=
        fun y hy => hfar _ (DFact.vars_rename_of hy)
      have hft : (f₀.rename π).t = (C.subst (Term.ren π)).fill (u'.subst (Term.ren π)) := by
        show f₀.t.subst (Term.ren π) = _
        rw [hCu, Ctx.subst_fill]
      have htv : ∀ y, u'.subst (Term.ren π) ≠ .var y := subst_ren_not_var hu'v π
      let θ : Nat → Term F := fun y => if y ≤ l.maxVar then τ y else σ (π' y)
      have hθl : l.subst θ = l.subst τ :=
        Term.subst_congr fun y hy => ite_eq_left (Term.le_maxVar hy)
      have hθ₀ : ∀ v : Term F, (∀ y, v.vars y → f₀.Vars y) →
          (v.subst (Term.ren π)).subst θ = v.subst σ := by
        intro v hv'; rw [subst_ren]; apply Term.subst_congr; intro y hy
        have := hfar' y (hv' y hy)
        show (if π y ≤ l.maxVar then _ else _) = _
        rw [ite_eq_right (by omega), hl]
      have hu'f : ∀ y, u'.vars y → f₀.Vars y :=
        fun y hy => Or.inr (Or.inl (by rw [hCu]; exact Ctx.fill_occ hy))
      have hunif : l.subst θ = (u'.subst (Term.ren π)).subst θ := by
        rw [hθl, hθ₀ u' hu'f, hu'l]
      obtain ⟨ρm, hρm⟩ := exists_mgu ⟨θ, hunif⟩
      obtain ⟨σ', hσ'⟩ := hρm.2.1 θ hunif
      have hσθ : ∀ v : Term F, (v.subst ρm).subst σ' = v.subst θ := by
        intro v; rw [Term.subst_subst]; apply Term.subst_congr; intro x _; exact (hσ' x).symm
      have hdisj : ∀ x, (f₀.rename π).Vars x → ¬ l.vars x := fun x hx hx' => by
        have := Term.le_maxVar hx'; have := hfar x hx; omega
      obtain ⟨f₁, hf₁⟩ : ∃ f₁ : DFact F, f₁ = ⟨(f₀.rename π).R,
          ((C.subst (Term.ren π)).fill r).subst ρm, (f₀.rename π).side.subst ρm⟩ := ⟨_, rfl⟩
      have hwf₁ := narrowing_fact_wf (Side.distinct_rename hπb hd₀) (DFact.sep_rename hsp₀ hπb)
        hft hlr hρm hdisj
      have hv₁ := narrowing_fact_varsOK (DFact.varsOK_rename hv₀ π) hft hlr hρm
      rw [← hf₁] at hwf₁ hv₁
      have ht₁ : f₁.t = ((C.subst (Term.ren π)).fill r).subst ρm := by rw [hf₁]
      have hS₁ : f₁.side = (f₀.rename π).side.subst ρm := by rw [hf₁]
      have hcl : ∀ p ∈ f₁.side, ∃ q ∈ f₀.side,
          p = (π q.1, (q.2.subst (Term.ren π)).subst ρm) := by
        intro p hp
        rw [hS₁] at hp
        obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
        obtain ⟨q, hq, rfl⟩ := Side.mem_rename_iff.1 hp'
        exact ⟨q, hq, rfl⟩
      have hval : ∀ q ∈ f₀.side,
          ((q.2.subst (Term.ren π)).subst ρm).subst σ' = q.2.subst σ := fun q hq => by
        rw [hσθ]; exact hθ₀ _ (fun y hy => Or.inr (Or.inr ⟨q, hq, Or.inr hy⟩))
      have hg₁ : ∀ p ∈ f₁.side, Generated (ρ.s i).facts (p.2.subst σ') := by
        intro p hp
        obtain ⟨q, hq, rfl⟩ := hcl p hp
        show Generated _ (((q.2.subst (Term.ren π)).subst ρm).subst σ')
        rw [hval q hq]
        exact ⟨_, hgenM q hq⟩
      -- fairness: the instance of Narrowing is eventually taken
      obtain ⟨j, hij, hpres₁⟩ := hfair.narrowing i f₁
        ⟨f₀.rename π, C.subst (Term.ren π), u'.subst (Term.ren π), l, r, ρm,
          ⟨f₀, hf₀, π, hπb, rfl⟩, Side.solved_rename' hs₀ π, hft, htv, hlr, hρm, hdisj, hf₁⟩
      obtain ⟨j', hjj', hgen'⟩ := fair_lemma4 hfair _ j f₁ hpres₁ hwf₁.1 hwf₁.2 hv₁ σ'
        (Nat.le_refl _) (fun p hp => ρ.gen_later hij (hg₁ p hp))
      refine ⟨j', Nat.le_trans hij hjj', f₁.t.subst σ', ?_, hgen'⟩
      have e1 : f₀.t.subst σ =
          ((C.subst (Term.ren π)).fill (u'.subst (Term.ren π))).subst θ := by
        rw [← hft]; exact (hθ₀ _ (fun y hy => Or.inr (Or.inl hy))).symm
      rw [ht₁, hσθ, e1, Ctx.subst_fill, Ctx.subst_fill, ← hunif]
      exact .single (Step.mk _ l r θ hlr)


/-- In a fair run, a generated term eventually has a generated normal form. -/
theorem fair_nf (hfair : ρ.Fair) (hterm : Terminating R) (t : Term F) :
    ∀ i, Generated (ρ.s i).facts t →
      ∃ j, i ≤ j ∧ ∃ t', Star (Step R) t t' ∧ NormalForm R t' ∧ Generated (ρ.s j).facts t' := by
  have hwf : WellFounded (fun b a : Term F => Relation.TransGen (fun y x => Step R x y) b a) :=
    WellFounded.transGen hterm
  induction t using hwf.induction with
  | _ t ih =>
    intro i ⟨M, hM⟩
    by_cases hnf : NormalForm R t
    · exact ⟨i, Nat.le_refl _, t, .refl _, hnf, M, hM⟩
    · obtain ⟨j, hij, t', hplus, hgen⟩ := fair_prop2 hfair (nf_var hterm) _ i M t (Nat.le_refl _)
        hM hnf
      obtain ⟨k, hjk, t'', hstar, hnf'', hgen''⟩ := ih t' hplus.transGen j hgen
      exact ⟨k, Nat.le_trans hij hjk, t'', hplus.star.trans hstar, hnf'', hgen''⟩

end Run

end CK
