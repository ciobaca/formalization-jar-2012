import ComputingKnowledge.SubtermConvergent
import ComputingKnowledge.Counting

/-!
# Section 6.2 — Theorem 2 (polynomial bound): preliminaries

The invariant of Lemma 10 along the optimized saturation of Section 6.1 (`OStep`), stable
choices of recipes for ground side conditions, the uniqueness of the results of F-Solving′ and
E-Solving′, finite runs (`ORun`), frames in normal form, pigeonhole, and the measure of
unsolved facts. The counting argument is in `Theorem2Gen.lean`.
-/

namespace CK

variable {F : Type}

open Classical

section Invariant

variable {R : RewriteSystem F} {sig : Signature F} {ϕ : Frame F}

/-- A generated ground term is built from generated extended subterms of the frame. -/
theorem built_of_gen_ground {Fs : List (DFact F)} (hinv : SCInv R sig ϕ Fs) {N u : Term F}
    (h : Gen Fs N u) (S : List (Term F)) : u.Ground → Built sig (Leaf R ϕ Fs S) u := by
  induction h with
  | var x =>
    intro hu; obtain ⟨n, hn⟩ := hu _ .here; cases hn
  | fact f hf hs σ ρ gu _ _ _ ih =>
    intro hu
    rcases solved_shape hinv (memRen_self hf) hs with ⟨_, h2, h3⟩ | ⟨g, hg, ys, _, hl, h3, h4⟩
    · rw [Term.subst_ground h2.ground]; exact .base (Or.inr ⟨h2, h3⟩)
    · rw [h3, Term.subst_app] at hu ⊢
      refine .app g _ hg (by simp [hl]) fun t ht => ?_
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ht
      have hv' : v ∈ f.side.map Prod.snd := by rw [h4]; exact hv
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv'
      exact ih p hp fun a ha => hu a (Term.occ_app.2 ⟨_, ht, ha⟩)

/-- F-Solving′ keeps the invariant of Lemma 10. -/
theorem good_gSolving {kb : KB F} (hinv : SCInv R sig ϕ kb.facts)
    (hcov : ∀ f ∈ initFacts sig ϕ, Covered kb f) {f₁ : DFact F} (h₁ : MemRen f₁ kb.facts)
    {pre post : Side F} {X : Nat} {u N : Term F} (hside : f₁.side = pre ++ (X, u) :: post)
    (hug : u.Ground) (hgen : Gen kb.facts N u) :
    Good R sig ϕ kb.facts ⟨f₁.R.subst (Term.upd Term.idS X N), f₁.t, pre ++ post⟩ := by
  apply good_of_pre hcov
  obtain ⟨x, hx, α, hα, rfl⟩ := h₁
  have hxs : ¬ x.Solved := fun h => by
    obtain ⟨y, hy⟩ := Side.solved_rename' h α (X, u) (by
      rw [show (x.rename α).side = x.side.rename α from rfl] at hside; rw [hside]; simp)
    have hy' : u = .var y := hy
    rw [hy'] at hug; obtain ⟨n, hn⟩ := hug _ .here; cases hn
  obtain ⟨w, hw, hsub⟩ := hinv.2 x hx hxs
  refine ⟨(w.subst (Term.ren α)).subst Term.idS, ?_, ?_⟩
  · apply (hw.subst (σ := Term.ren α) (T' := Leaf R ϕ kb.facts ((x.rename α).side.map Prod.snd))
      (fun τ hτ => ?_)).subst
    · intro τ hτ
      rw [Term.subst_id]
      rcases hτ with hτ | hτ
      · rw [hside] at hτ
        simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hτ
        rcases hτ with h | rfl | h
        · exact .base (Or.inl (by simp [h]))
        · exact built_of_gen_ground hinv hgen _ hug
        · exact .base (Or.inl (by simp [h]))
      · exact .base (Or.inr hτ)
    · rcases hτ with hτ | ⟨he, hg⟩
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hτ
        refine .base (Or.inl ?_)
        show _ ∈ (x.side.rename α).map Prod.snd
        simp only [Side.rename, List.map_map]
        exact List.mem_map_of_mem (f := Prod.snd ∘ fun p => (α p.1, p.2.subst (Term.ren α))) hp
      · rw [Term.subst_ground he.ground]; exact .base (Or.inr ⟨he, hg⟩)
  · rw [Term.subst_id]
    exact hsub.subst (Term.ren α)

/-- The invariant of Lemma 10 holds along the optimized saturation. -/
theorem inv_reach_opt (hR : SubtermConvergent R)
    (hsig : ∀ lr ∈ R.rules, lr.2.Ground → sig.Over lr.2)
    {ch : RecipeChoice F} {gch : GroundChoice F} {kb₀ kb : KB F} (hinit : Init ch sig ϕ kb₀)
    (hsat : OptStar R ch (some gch) kb₀ kb) : SCInv R sig ϕ kb.facts := by
  induction hsat with
  | refl => exact inv_init hinit
  | tail a hs ih =>
    have hwf := oreachable_wf hinit (.tail a hs)
    have hcov := oreachable_covered hinit a
    cases hs with
    | narrowing f hf hs C t hft htv l r hlr σ hσ _ hu =>
      exact inv_update ih hu hwf (good_narrowing hR hsig ih hcov hf hs hft htv hlr hσ)
    | fSolving f₁ f₂ h₁ h₂ hs₂ pre post X u hside _ huv _ σ hσ _ hu =>
      exact inv_update ih hu hwf (good_fSolving ih hcov h₁ h₂ hs₂ hside huv hσ)
    | unifying => exact ih
    | eSolving => exact ih
    | ground h =>
      cases h with
      | fSolving' f₁ h₁ pre post X u hside hX hug hgen π hπ hdisj hu =>
        exact inv_update ih hu hwf (good_gSolving ih hcov h₁ hside hug (hgen.ren_ground hug π))
      | eSolving' => exact ih

end Invariant

/-! ### A stable choice of recipes for ground side conditions

The recipe chosen for a ground term `u` does not change once `u` is generated: this is how an
implementation computes it (e.g. the first recipe found), and it is needed for the counting
below (otherwise F-Solving′ could produce new facts forever from the same premise). -/

/-- Adding facts does not change the recipe chosen for an already generated term. -/
def GChoiceStable (gch : GroundChoice F) : Prop :=
  ∀ (L Fs : List (DFact F)) (u : Term F), Generated Fs u → gch (L ++ Fs) u = gch Fs u

/-- The recipe found in the shortest suffix of the facts that generates the term. -/
noncomputable def stableGch : GroundChoice F
  | [], u => if h : Generated [] u then Classical.choose h else u
  | f :: Fs, u => if Generated Fs u then stableGch Fs u else
      if h : Generated (f :: Fs) u then Classical.choose h else u

theorem stableGch_ok : GChoiceOK (stableGch (F := F)) := by
  intro Fs u _ hg
  induction Fs with
  | nil => simp only [stableGch, hg, dite_true]; exact Classical.choose_spec hg
  | cons f Fs ih =>
    by_cases h : Generated Fs u
    · simp only [stableGch, h, ite_true]; exact (ih h).mono fun g hg => List.mem_cons_of_mem _ hg
    · simp only [stableGch, h, ite_false, hg, dite_true]; exact Classical.choose_spec hg

theorem stableGch_stable : GChoiceStable (stableGch (F := F)) := by
  intro L Fs u hg
  induction L with
  | nil => rfl
  | cons f L ih =>
    have : Generated (L ++ Fs) u := hg.mono fun g h => List.mem_append_right _ h
    simp only [List.cons_append, stableGch, this, ite_true]; exact ih

/-! ### Uniqueness of the results of F-Solving′ and E-Solving′ -/

/-- The fact produced by F-Solving′ with the (renamed) recipe `N`. -/
def gOut (f : DFact F) (pre post : Side F) (X : Nat) (N : Term F) : DFact F :=
  ⟨f.R.subst (Term.upd Term.idS X N), f.t, pre ++ post⟩

/-- The equational fact produced by E-Solving′ with the (renamed) recipe `N`. -/
def geOut (e : EFact F) (pre post : Side F) (Y : Nat) (N : Term F) : EFact F :=
  ⟨e.U.subst (Term.upd Term.idS Y N), e.V.subst (Term.upd Term.idS Y N), pre ++ post⟩

theorem gOut_rename {γ : Nat → Nat} (hγ : Bijective γ) (f : DFact F) (pre post : Side F)
    (X : Nat) (N : Term F) : (gOut f pre post X N).rename γ =
      gOut (f.rename γ) (pre.rename γ) (post.rename γ) (γ X) (N.subst (Term.ren γ)) := by
  simp only [gOut, DFact.rename, subst_upd_ren hγ, Side.rename_append]

theorem geOut_rename {γ : Nat → Nat} (hγ : Bijective γ) (e : EFact F) (pre post : Side F)
    (Y : Nat) (N : Term F) : (geOut e pre post Y N).rename γ =
      geOut (e.rename γ) (pre.rename γ) (post.rename γ) (γ Y) (N.subst (Term.ren γ)) := by
  simp only [geOut, EFact.rename, subst_upd_ren hγ, Side.rename_append]

theorem listVars_singleton {t : Term F} {z : Nat} (h : listVars [t] z) : t.vars z := by
  obtain ⟨t', ht, hv⟩ := h; simp at ht; subst ht; exact hv

/-- **F-Solving′** produces, from renamings of the same fact, the same side condition and the
same recipe, facts that are equal up to renaming. -/
theorem gSolving_unique {x : DFact F} {N : Term F} {α π : Nat → Nat} (hα : Bijective α)
    (hπ : Bijective π) {pre post : Side F} {X : Nat} {u : Term F}
    (hside : (x.rename α).side = pre ++ (X, u) :: post)
    (hdisj : ∀ z, (x.rename α).Vars z → ¬ (N.subst (Term.ren π)).vars z)
    {α' π' : Nat → Nat} (hα' : Bijective α') (hπ' : Bijective π')
    {pre' post' : Side F} {X' : Nat} {u' : Term F}
    (hside' : (x.rename α').side = pre' ++ (X', u') :: post')
    (hdisj' : ∀ z, (x.rename α').Vars z → ¬ (N.subst (Term.ren π')).vars z)
    (hlen : pre.length = pre'.length) :
    DFact.Equiv (gOut (x.rename α) pre post X (N.subst (Term.ren π)))
      (gOut (x.rename α') pre' post' X' (N.subst (Term.ren π'))) := by
  obtain ⟨γ, hγ, h1, h2⟩ := combine_lists (A := x.enc) (B := [N]) hα hα' hπ hπ'
    (fun z hz hz' => hdisj z (DFact.vars_enc.2 (by rw [DFact.enc_rename]; exact hz))
      (listVars_singleton (by simpa using hz')))
    (fun z hz hz' => hdisj' z (DFact.vars_enc.2 (by rw [DFact.enc_rename]; exact hz))
      (listVars_singleton (by simpa using hz')))
  have e1 : x.rename α' = (x.rename α).rename γ := DFact.rename_of_agree h1
  have e2 : N.subst (Term.ren π') = (N.subst (Term.ren π)).subst (Term.ren γ) := by
    rw [Term.ren_comp]
    exact Term.ren_congr fun z hz => (h2 z ⟨N, by simp, hz⟩).symm
  rw [e1, e2]
  rw [e1] at hside'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := side_rename_split hside hside' hlen
  exact ⟨γ, hγ, (gOut_rename hγ _ _ _ _ _).symm⟩

/-- **E-Solving′** produces, from renamings of the same equational fact, the same side
condition and the same recipe, facts that are equal up to renaming. -/
theorem geSolving_unique {y : EFact F} {N : Term F} {α π : Nat → Nat} (hα : Bijective α)
    (hπ : Bijective π) {pre post : Side F} {Y : Nat} {s : Term F}
    (hside : (y.rename α).side = pre ++ (Y, s) :: post)
    (hdisj : ∀ z, (y.rename α).Vars z → ¬ (N.subst (Term.ren π)).vars z)
    {α' π' : Nat → Nat} (hα' : Bijective α') (hπ' : Bijective π')
    {pre' post' : Side F} {Y' : Nat} {s' : Term F}
    (hside' : (y.rename α').side = pre' ++ (Y', s') :: post')
    (hdisj' : ∀ z, (y.rename α').Vars z → ¬ (N.subst (Term.ren π')).vars z)
    (hlen : pre.length = pre'.length) :
    EFact.Equiv (geOut (y.rename α) pre post Y (N.subst (Term.ren π)))
      (geOut (y.rename α') pre' post' Y' (N.subst (Term.ren π'))) := by
  obtain ⟨γ, hγ, h1, h2⟩ := combine_lists (A := y.enc) (B := [N]) hα hα' hπ hπ'
    (fun z hz hz' => hdisj z (EFact.vars_enc.2 (by rw [EFact.enc_rename]; exact hz))
      (listVars_singleton (by simpa using hz')))
    (fun z hz hz' => hdisj' z (EFact.vars_enc.2 (by rw [EFact.enc_rename]; exact hz))
      (listVars_singleton (by simpa using hz')))
  have e1 : y.rename α' = (y.rename α).rename γ := EFact.rename_of_agree h1
  have e2 : N.subst (Term.ren π') = (N.subst (Term.ren π)).subst (Term.ren γ) := by
    rw [Term.ren_comp]
    exact Term.ren_congr fun z hz => (h2 z ⟨N, by simp, hz⟩).symm
  rw [e1, e2]
  rw [e1] at hside'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := side_rename_split hside hside' hlen
  exact ⟨γ, hγ, (geOut_rename hγ _ _ _ _ _).symm⟩

/-! ### Finite runs of the optimized saturation -/

/-- A run of `n` steps of the optimized saturation from `Init(ϕ)`, each of which adds
something new (up to renaming). -/
structure ORun (R : RewriteSystem F) (ch : RecipeChoice F) (gch : GroundChoice F)
    (sig : Signature F) (ϕ : Frame F) (n : Nat) where
  s : Nat → KB F
  init : Init ch sig ϕ (s 0)
  step : ∀ i < n, OStep R ch gch (s i) (s (i + 1))
  new : ∀ i < n, ¬ KB.Subsumed (s (i + 1)) (s i)

theorem OStep.upd' {R : RewriteSystem F} {ch : RecipeChoice F} {gch : GroundChoice F}
    {kb kb' : KB F} (h : OStep R ch gch kb kb') :
    (∃ f, Update ch kb f kb') ∨ (∃ e, kb' = ⟨kb.facts, e :: kb.eqs⟩) := by
  cases h with
  | narrowing _ _ _ _ _ _ _ _ _ _ _ _ _ hu => exact Or.inl ⟨_, hu⟩
  | fSolving _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu => exact Or.inl ⟨_, hu⟩
  | unifying => exact Or.inr ⟨_, rfl⟩
  | eSolving => exact Or.inr ⟨_, rfl⟩
  | ground h =>
    cases h with
    | fSolving' _ _ _ _ _ _ _ _ _ _ _ _ _ hu => exact Or.inl ⟨_, hu⟩
    | eSolving' => exact Or.inr ⟨_, rfl⟩

namespace ORun

variable {R : RewriteSystem F} {ch : RecipeChoice F} {gch : GroundChoice F}
  {sig : Signature F} {ϕ : Frame F} {n : Nat} (ρ : ORun R ch gch sig ϕ n)

/-- Step `j` adds the deduction fact `d`. -/
def AddD (j : Nat) (d : DFact F) : Prop := ρ.s (j + 1) = ⟨d :: (ρ.s j).facts, (ρ.s j).eqs⟩

/-- Step `j` adds the equational fact `e`. -/
def AddE (j : Nat) (e : EFact F) : Prop := ρ.s (j + 1) = ⟨(ρ.s j).facts, e :: (ρ.s j).eqs⟩

theorem reach (j : Nat) (hj : j ≤ n) : OptStar R ch (some gch) (ρ.s 0) (ρ.s j) := by
  induction j with
  | zero => exact .refl _
  | succ j ih => exact .tail (ih (by omega)) (ρ.step j (by omega))

theorem wf (j : Nat) (hj : j ≤ n) : (ρ.s j).WF := oreachable_wf ρ.init (ρ.reach j hj)

theorem add {j : Nat} (hj : j < n) : (∃ d, ρ.AddD j d) ∨ (∃ e, ρ.AddE j e) := by
  rcases (ρ.step j hj).upd' with ⟨f, hu⟩ | ⟨e, he⟩
  · rcases Update.cases' hu with ⟨f', h, _⟩ | h | ⟨_, h⟩
    · exact Or.inl ⟨f', h⟩
    · exact Or.inr ⟨_, h⟩
    · exact Or.inl ⟨f, h⟩
  · exact Or.inr ⟨e, he⟩

variable {ρ}

theorem AddD.unique {j : Nat} {d d' : DFact F} (h : ρ.AddD j d) (h' : ρ.AddD j d') : d = d' := by
  have := congrArg KB.facts (h.symm.trans h'); simp at this; exact this

theorem AddE.unique {j : Nat} {e e' : EFact F} (h : ρ.AddE j e) (h' : ρ.AddE j e') : e = e' := by
  have := congrArg KB.eqs (h.symm.trans h'); simp at this; exact this

theorem not_AddD_AddE {j : Nat} {d : DFact F} {e : EFact F} (h : ρ.AddD j d) (h' : ρ.AddE j e) :
    False := by
  have := congrArg KB.facts (h.symm.trans h'); simp at this

theorem AddD.new {j : Nat} (hj : j < n) {d : DFact F} (h : ρ.AddD j d) :
    ∀ g ∈ (ρ.s j).facts, ¬ DFact.Equiv g d := by
  intro g hg he
  refine ρ.new j hj ⟨fun f hf => ?_, fun e he' => ?_⟩
  · rw [h] at hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact ⟨g, hg, he⟩
    · exact ⟨f, hf, .refl f⟩
  · rw [h] at he'; exact ⟨e, he', .refl e⟩

theorem AddE.new {j : Nat} (hj : j < n) {e : EFact F} (h : ρ.AddE j e) :
    ∀ g ∈ (ρ.s j).eqs, ¬ EFact.Equiv g e := by
  intro g hg he
  refine ρ.new j hj ⟨fun f hf => ?_, fun e' he' => ?_⟩
  · rw [h] at hf; exact ⟨f, hf, .refl f⟩
  · rw [h] at he'
    rcases List.mem_cons.1 he' with rfl | he'
    · exact ⟨g, hg, he⟩
    · exact ⟨e', he', .refl e'⟩

theorem AddD.mem {j : Nat} {d : DFact F} (h : ρ.AddD j d) : d ∈ (ρ.s (j + 1)).facts := by
  rw [h]; exact List.mem_cons_self ..

theorem AddE.mem {j : Nat} {e : EFact F} (h : ρ.AddE j e) : e ∈ (ρ.s (j + 1)).eqs := by
  rw [h]; exact List.mem_cons_self ..

variable (ρ)

/-- The facts only grow, by additions at the front. -/
theorem facts_suffix {i j : Nat} (hij : i ≤ j) (hj : j ≤ n) :
    ∃ L, (ρ.s j).facts = L ++ (ρ.s i).facts := by
  induction hij with
  | refl => exact ⟨[], rfl⟩
  | @step j hij ih =>
    obtain ⟨L, hL⟩ := ih (by omega)
    rcases ρ.add (j := j) (by omega) with ⟨d, h⟩ | ⟨e, h⟩ <;> rw [h]
    · exact ⟨d :: L, by rw [hL]; rfl⟩
    · exact ⟨L, hL⟩

theorem eqs_suffix {i j : Nat} (hij : i ≤ j) (hj : j ≤ n) :
    ∃ L, (ρ.s j).eqs = L ++ (ρ.s i).eqs := by
  induction hij with
  | refl => exact ⟨[], rfl⟩
  | @step j hij ih =>
    obtain ⟨L, hL⟩ := ih (by omega)
    rcases ρ.add (j := j) (by omega) with ⟨d, h⟩ | ⟨e, h⟩ <;> rw [h]
    · exact ⟨L, hL⟩
    · exact ⟨e :: L, by rw [hL]; rfl⟩

theorem facts_mono {i j : Nat} (hij : i ≤ j) (hj : j ≤ n) {g : DFact F}
    (hg : g ∈ (ρ.s i).facts) : g ∈ (ρ.s j).facts := by
  obtain ⟨L, hL⟩ := ρ.facts_suffix hij hj
  rw [hL]; exact List.mem_append_right _ hg

theorem eqs_mono {i j : Nat} (hij : i ≤ j) (hj : j ≤ n) {g : EFact F}
    (hg : g ∈ (ρ.s i).eqs) : g ∈ (ρ.s j).eqs := by
  obtain ⟨L, hL⟩ := ρ.eqs_suffix hij hj
  rw [hL]; exact List.mem_append_right _ hg

/-- Facts lists of the same length along a run are equal. -/
theorem facts_eq_of_length {i j : Nat} (hij : i ≤ j) (hj : j ≤ n)
    (hl : (ρ.s i).facts.length = (ρ.s j).facts.length) : (ρ.s j).facts = (ρ.s i).facts := by
  obtain ⟨L, hL⟩ := ρ.facts_suffix hij hj
  rw [hL] at hl ⊢
  rw [List.length_append] at hl
  have : L = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [this]; rfl

theorem facts_length (j : Nat) (hj : j ≤ n) :
    (ρ.s j).facts.length = (ρ.s 0).facts.length + cnt j (fun i => ∃ d, ρ.AddD i d) := by
  induction j with
  | zero => simp [cnt_zero]
  | succ j ih =>
    rw [cnt_succ, ← Nat.add_assoc, ← ih (by omega)]
    rcases ρ.add (j := j) (by omega) with ⟨d, h⟩ | ⟨e, h⟩
    · rw [h]; simp [show ∃ d, ρ.AddD j d from ⟨d, h⟩]
    · have : ¬ ∃ d, ρ.AddD j d := fun ⟨d, hd⟩ => not_AddD_AddE hd h
      rw [h]; simp [this]

theorem facts_src {j : Nat} (hj : j ≤ n) {g : DFact F} (hg : g ∈ (ρ.s j).facts) :
    g ∈ (ρ.s 0).facts ∨ ∃ i < j, ρ.AddD i g := by
  induction j with
  | zero => exact Or.inl hg
  | succ j ih =>
    rcases ρ.add (j := j) (by omega) with ⟨d, h⟩ | ⟨e, h⟩
    · have hg' := hg; rw [h] at hg'
      rcases List.mem_cons.1 hg' with rfl | hg'
      · exact Or.inr ⟨j, by omega, h⟩
      · rcases ih (by omega) hg' with h1 | ⟨i, h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨i, by omega, h2⟩
    · have hg' := hg; rw [h] at hg'
      rcases ih (by omega) hg' with h1 | ⟨i, h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨i, by omega, h2⟩

theorem eqs_src {j : Nat} (hj : j ≤ n) {g : EFact F} (hg : g ∈ (ρ.s j).eqs) :
    g ∈ (ρ.s 0).eqs ∨ ∃ i < j, ρ.AddE i g := by
  induction j with
  | zero => exact Or.inl hg
  | succ j ih =>
    rcases ρ.add (j := j) (by omega) with ⟨d, h⟩ | ⟨e, h⟩
    · have hg' := hg; rw [h] at hg'
      rcases ih (by omega) hg' with h1 | ⟨i, h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨i, by omega, h2⟩
    · have hg' := hg; rw [h] at hg'
      rcases List.mem_cons.1 hg' with rfl | hg'
      · exact Or.inr ⟨j, by omega, h⟩
      · rcases ih (by omega) hg' with h1 | ⟨i, h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨i, by omega, h2⟩

variable {ρ}

/-- The deduction facts added along the run are pairwise inequivalent. -/
theorem AddD.inj {i j : Nat} (hi : i < n) (hj : j < n) {d d' : DFact F} (h : ρ.AddD i d)
    (h' : ρ.AddD j d') (he : DFact.Equiv d d') : i = j := by
  rcases Nat.lt_trichotomy i j with hl | hl | hl
  · exact absurd he (h'.new hj d (ρ.facts_mono hl (by omega) h.mem))
  · exact hl
  · exact absurd he.symm (h.new hi d' (ρ.facts_mono hl (by omega) h'.mem))

theorem AddE.inj {i j : Nat} (hi : i < n) (hj : j < n) {e e' : EFact F} (h : ρ.AddE i e)
    (h' : ρ.AddE j e') (he : EFact.Equiv e e') : i = j := by
  rcases Nat.lt_trichotomy i j with hl | hl | hl
  · exact absurd he (h'.new hj e (ρ.eqs_mono hl (by omega) h.mem))
  · exact hl
  · exact absurd he.symm (h.new hi e' (ρ.eqs_mono hl (by omega) h'.mem))

/-- Outcome of the update at step `j`, when a deduction fact is added. -/
theorem upd_D {j : Nat} {f₀ d : DFact F} (hu : Update ch (ρ.s j) f₀ (ρ.s (j + 1)))
    (h : ρ.AddD j d) : (d.Solved ∧ ¬ Generated (ρ.s j).facts d.t) ∨ (¬ f₀.Solved ∧ d = f₀) := by
  rcases Update.cases' hu with ⟨f', h', hs, hg⟩ | h' | ⟨hs, h'⟩
  · have := (h.symm.trans h'); simp at this; rw [this]; exact Or.inl ⟨hs, hg⟩
  · have := (h.symm.trans h'); simp at this
  · have := (h.symm.trans h'); simp at this; exact Or.inr ⟨hs, this⟩

/-- Outcome of the update at step `j`, when an equational fact is added. -/
theorem upd_E {j : Nat} {f₀ : DFact F} {e : EFact F} (hu : Update ch (ρ.s j) f₀ (ρ.s (j + 1)))
    (h : ρ.AddE j e) : e = redEq ch (ρ.s j).facts f₀ := by
  rcases Update.cases' hu with ⟨f', h', _, _⟩ | h' | ⟨_, h'⟩
  · have := (h.symm.trans h'); simp at this
  · have := (h.symm.trans h'); simp at this; exact this
  · have := (h.symm.trans h'); simp at this

/-- An unsolved fact is added as it is. -/
theorem upd_unsolved {j : Nat} {f₀ : DFact F} (hu : Update ch (ρ.s j) f₀ (ρ.s (j + 1)))
    (hs : ¬ f₀.Solved) : ρ.AddD j f₀ := by
  unfold AddD
  generalize ρ.s (j + 1) = kb' at hu ⊢
  cases hu with
  | useful h => exact absurd h hs
  | redundant h => exact absurd h hs
  | unsolved => rfl

end ORun

/-! ### Invariants of the optimized saturation -/

section Inv

variable {R : RewriteSystem F} {ch : RecipeChoice F} {sig : Signature F} {ϕ : Frame F}

/-- Solved facts have pairwise inequivalent projections. -/
def SolvedDistinct (Fs : List (DFact F)) : Prop :=
  Fs.Pairwise fun f g => f.Solved → g.Solved → ¬ Proj.Equiv g.proj f.proj

theorem Update.solvedDistinct {kb kb' : KB F} {f : DFact F} (hu : Update ch kb f kb')
    (hwf : kb.WF) (h : SolvedDistinct kb.facts) : SolvedDistinct kb'.facts := by
  cases hu with
  | useful hs hng f' hc =>
    refine List.Pairwise.cons (fun g hg _ hgs he => hng ?_) h
    have ht : f'.t = f.t := Star.canon_t hc.1
    rw [← ht]; exact gen_of_proj hg hgs (hwf.distinct g hg) he
  | redundant => exact h
  | unsolved hs => exact List.Pairwise.cons (fun g _ hfs => absurd hfs hs) h

theorem initFacts_wf : ∀ f ∈ initFacts sig ϕ, f.side.Distinct ∧ f.Sep := by
  intro f hf
  simp only [initFacts, List.mem_append, List.mem_map] at hf
  rcases hf with (⟨w, _, rfl⟩ | ⟨n, _, rfl⟩) | ⟨g, _, rfl⟩
  · refine ⟨by simp [Side.Distinct], fun z hr ht => ?_⟩
    rcases ht with h | ⟨p, hp, _⟩
    · obtain ⟨n, hn⟩ := ϕ.ground w _ h; cases hn
    · simp at hp
  · refine ⟨by simp [Side.Distinct], fun z hr ht => ?_⟩
    rcases ht with h | ⟨p, hp, _⟩
    · simp [Term.vars] at h
    · simp at hp
  · exact ⟨symFact_distinct g _, symFact_sep g _⟩

theorem UpdateAll.solvedDistinct {kb kb' : KB F} {fs : List (DFact F)} (hu : UpdateAll ch kb fs kb')
    (hkb : kb.WF) (hfs : ∀ f ∈ fs, f.side.Distinct ∧ f.Sep) (h : SolvedDistinct kb.facts) :
    SolvedDistinct kb'.facts := by
  induction hu with
  | nil => exact h
  | cons h1 _ ih =>
    exact ih (h1.wf hkb (hfs _ (by simp)).1 (hfs _ (by simp)).2)
      (fun f hf => hfs f (by simp [hf])) (h1.solvedDistinct hkb h)

theorem init_solvedDistinct {kb₀ : KB F} (hinit : Init ch sig ϕ kb₀) :
    SolvedDistinct kb₀.facts :=
  UpdateAll.solvedDistinct hinit ⟨by simp [KB.Distinct], by simp, by simp, by simp, by simp⟩
    initFacts_wf List.Pairwise.nil

theorem init_solved {kb₀ : KB F} (hinit : Init ch sig ϕ kb₀) : ∀ f ∈ kb₀.facts, f.Solved := by
  have hc : ∀ f ∈ initFacts sig ϕ, ∀ g, ¬ CanonStep f g := by
    intro f hf
    simp only [initFacts, List.mem_append, List.mem_map] at hf
    rcases hf with (⟨w, _, rfl⟩ | ⟨n, _, rfl⟩) | ⟨g, _, rfl⟩
    · exact no_canon_nil
    · exact no_canon_nil
    · exact symFact_canon g _
  intro f hf
  have hf := (updateAll_facts hinit hc f hf).resolve_left (by simp)
  simp only [initFacts, List.mem_append, List.mem_map] at hf
  rcases hf with (⟨w, _, rfl⟩ | ⟨n, _, rfl⟩) | ⟨g, _, rfl⟩
  · intro p hp; simp at hp
  · intro p hp; simp at hp
  · intro p hp
    simp only [symFact, List.mem_map, List.mem_range] at hp
    obtain ⟨i, _, rfl⟩ := hp; exact ⟨_, rfl⟩

theorem updateAll_eqs_nil {kb kb' : KB F} {fs : List (DFact F)} (h : UpdateAll ch kb fs kb')
    (h0 : ∀ e ∈ kb.eqs, e.side = []) : ∀ e ∈ kb'.eqs, e.side = [] := by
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

theorem init_eqs {kb₀ : KB F} (hinit : Init ch sig ϕ kb₀) : ∀ e ∈ kb₀.eqs, e.side = [] :=
  updateAll_eqs_nil hinit (by simp)


theorem var_of_subst_var' {t : Term F} {θ : Nat → Term F} {v : Nat}
    (h : t.subst θ = .var v) : ∃ z, t = .var z := by
  cases t with
  | atom q => cases q with
    | var z => exact ⟨z, rfl⟩
    | name n => simp at h
    | param w => simp at h
  | app g ts => simp at h

/-- Unifying `g(y₁, …, yₖ)` (fresh, distinct `yᵢ`) with `g(s₁, …, sₖ)` maps every other
variable to a variable. -/
theorem mgu_zip_var' {σ : Nat → Term F} {g : F} {ys : List Nat} {ss : List (Term F)}
    (hnd : ys.Nodup) (hl : ys.length = ss.length) (hd : ∀ y ∈ ys, ∀ s ∈ ss, ¬ s.vars y)
    (hσ : IsMGU σ (.app g (ys.map Term.var)) (.app g ss)) {v : Nat} (hv : v ∉ ys) :
    ∃ z, σ v = .var z := by
  let θ := Side.toSubst (ys.zip ss)
  have fix0 : ∀ z, z ∉ ys → θ z = .var z := fun z hz =>
    toSubst_of_not_key fun p hp e => hz (e ▸ (List.of_mem_zip hp).1)
  have hθ : (Term.app g (ys.map Term.var)).subst θ = (Term.app g ss).subst θ := by
    rw [Term.subst_app, Term.subst_app, toSubst_zip ys ss hnd hl]
    congr 1
    conv => lhs; rw [← List.map_id ss]
    exact (List.map_congr_left fun s hs =>
      ((Term.subst_congr (τ := Term.idS) fun z hz => fix0 z fun h => hd z h s hs hz).trans
        (Term.subst_id s)).symm)
  obtain ⟨θ', h⟩ := hσ.2.1 θ hθ
  exact var_of_subst_var' ((h v).symm.trans (fix0 v hv))

/-- Side conditions whose terms are variables or ground. -/
def SideVG (Δ : Side F) : Prop := ∀ p ∈ Δ, (∃ x, p.2 = .var x) ∨ p.2.Ground

/-- The sum of the arities of the signature. -/
def arSum (sig : Signature F) : Nat := (sig.syms.map sig.ar).sum

theorem nat_le_sum_of_mem : ∀ {L : List Nat} {a : Nat}, a ∈ L → a ≤ L.sum
  | [], _, h => by simp at h
  | b :: L, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have := nat_le_sum_of_mem h; simp; omega

theorem ar_le_arSum {g : F} (hg : g ∈ sig.syms) : sig.ar g ≤ arSum sig :=
  nat_le_sum_of_mem (List.mem_map_of_mem (f := sig.ar) hg)

theorem SideVG.rename {Δ : Side F} (h : SideVG Δ) (π : Nat → Nat) : SideVG (Δ.rename π) := by
  intro p hp
  simp only [Side.rename, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  rcases h q hq with ⟨x, hx⟩ | hg
  · left; exact ⟨π x, by simp [hx, Term.ren]⟩
  · right; show (q.2.subst (Term.ren π)).Ground
    rw [Term.subst_ground hg]; exact hg

theorem length_of_vars {Δ : Side F} {ys : List Nat} (h : Δ.map Prod.snd = ys.map Term.var) :
    Δ.length = ys.length := by
  have := congrArg List.length h; simpa using this

end Inv

section InvReach

variable {R : RewriteSystem F} {ch : RecipeChoice F} {gch : GroundChoice F} {sig : Signature F}
  {ϕ : Frame F}

theorem oreach_sd {kb₀ kb : KB F} (hinit : Init ch sig ϕ kb₀)
    (hsat : OptStar R ch (some gch) kb₀ kb) : SolvedDistinct kb.facts := by
  induction hsat with
  | refl => exact init_solvedDistinct hinit
  | tail a hs ih =>
    have hs' : OStep R ch gch _ _ := hs
    rcases hs'.upd' with ⟨f, hu⟩ | ⟨e, rfl⟩
    · exact hu.solvedDistinct (oreachable_wf hinit a) ih
    · exact ih

end InvReach

/-! ### Frames in normal form -/

section NF

variable {R : RewriteSystem F} {sig : Signature F} {ϕ : Frame F}

/-- The terms of the frame are in normal form. -/
def FrameNF (R : RewriteSystem F) (ϕ : Frame F) : Prop := ∀ w ∈ ϕ.dom, NormalForm R (ϕ.sub w)

/-- `L` contains all the subterms of the frame (e.g. the nodes of its DAG representation). -/
def Covers (ϕ : Frame F) (L : List (Term F)) : Prop := ∀ w ∈ ϕ.dom, ∀ v, Sub v (ϕ.sub w) → v ∈ L

theorem nf_sub {t u : Term F} (h : NormalForm R t) (hs : Sub u t) : NormalForm R u := by
  obtain ⟨C, rfl⟩ := hs; exact fun v hv => h _ (hv.fill C)

theorem star_nf' {t u : Term F} (h : NormalForm R t) (hs : Star (Step R) t u) : u = t := by
  induction hs with
  | refl => rfl
  | tail _ hs ih => subst ih; exact absurd hs (h _)

theorem ext_sub (hnf : FrameNF R ϕ) {t : Term F} (h : ExtSubtermFrame R ϕ t) :
    ∃ w ∈ ϕ.dom, Sub t (ϕ.sub w) := by
  obtain ⟨w, hw, he⟩ := h
  obtain ⟨u, h1, h2⟩ := he.reach
  rw [star_nf' (hnf w hw) h1] at h2
  exact ⟨w, hw, h2⟩

theorem ext_nf (hnf : FrameNF R ϕ) {t : Term F} (h : ExtSubtermFrame R ϕ t) : NormalForm R t := by
  obtain ⟨w, hw, hs⟩ := ext_sub hnf h; exact nf_sub (hnf w hw) hs

theorem ext_mem (hnf : FrameNF R ϕ) {L : List (Term F)} (hL : Covers ϕ L) {t : Term F}
    (h : ExtSubtermFrame R ϕ t) : t ∈ L := by
  obtain ⟨w, hw, hs⟩ := ext_sub hnf h; exact hL w hw t hs

/-- No narrowing applies to a ground term in normal form. -/
theorem no_narrow_nf {t : Term F} (hnf : NormalForm R t) (hg : t.Ground) {C : Ctx F}
    {t' l r : Term F} {σ : Nat → Term F} (ht : t = C.fill t') (hlr : (l, r) ∈ R.rules)
    (hσ : IsMGU σ l t') : False := by
  have e : t = (C.subst σ).fill (l.subst σ) := by
    rw [hσ.1, ← Ctx.subst_fill, ← ht, Term.subst_ground hg]
  rw [e] at hnf
  exact hnf _ (Step.mk _ l r σ hlr)

/-- In `g(y₁, …, yₖ)`, the only non-variable position is the root. -/
theorem fill_flat {C : Ctx F} {t' : Term F} {g : F} {ys : List Nat}
    (h : Term.app g (ys.map Term.var) = C.fill t') (ht : ∀ x, t' ≠ .var x) : C = .hole := by
  cases C with
  | hole => rfl
  | app f pre C post =>
    exfalso
    simp only [Ctx.fill, Term.app.injEq] at h
    have : C.fill t' ∈ ys.map Term.var := by rw [h.2]; simp
    obtain ⟨y, _, hy⟩ := List.mem_map.1 this
    cases C with
    | hole => exact ht y (by simpa [Ctx.fill] using hy.symm)
    | app _ _ _ _ => simp [Ctx.fill] at hy

/-! #### Counting solved facts -/

theorem filter_len {α β : Type} (rel : β → α → Prop) (q : β) :
    ∀ L : List α, L.Pairwise (fun a b => ∀ q, rel q a → rel q b → False) →
      L.length ≤ (L.filter fun a => !decide (rel q a)).length + 1
  | [], _ => by simp
  | a :: L, hp => by
    rw [List.pairwise_cons] at hp
    by_cases ha : rel q a
    · have : L.filter (fun a => !decide (rel q a)) = L :=
        List.filter_eq_self.2 fun b hb => by
          simp only [Bool.not_eq_true', decide_eq_false_iff_not]
          exact fun hb' => hp.1 b hb q ha hb'
      rw [List.filter_cons]; simp only [ha, decide_true, Bool.not_true]; simp [this]
    · have := filter_len rel q L hp.2
      rw [List.filter_cons]; simp only [ha, decide_false, Bool.not_false, ite_true]
      simp only [List.length_cons]; omega

/-- Pigeonhole: elements pairwise not related to a common `q` are at most as many as the
`q`s. -/
theorem pigeon {α β : Type} (rel : β → α → Prop) :
    ∀ (Q : List β) (L : List α), L.Pairwise (fun a b => ∀ q, rel q a → rel q b → False) →
      (∀ a ∈ L, ∃ q ∈ Q, rel q a) → L.length ≤ Q.length
  | [], L, _, h => by
    cases L with
    | nil => simp
    | cons a L => obtain ⟨q, hq, _⟩ := h a (by simp); simp at hq
  | q :: Q, L, hp, h => by
    have key := pigeon rel Q (L.filter fun a => !decide (rel q a)) (hp.filter _) (fun a ha => by
      simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at ha
      obtain ⟨q', hq', hr⟩ := h a ha.1
      rcases List.mem_cons.1 hq' with rfl | hq'
      · exact absurd hr ha.2
      · exact ⟨q', hq', hr⟩)
    have hl := filter_len rel q L hp
    simp only [List.length_cons]; omega

end NF

/-! ### The measure of unsolved facts

`ng t` counts the non-ground nodes of `t`; a side term `t` weighs `c · ng t` if it is not
ground and `1` if it is ground, where `c = arSum sig + 1`. Solving a side condition decreases
the total weight of the side conditions, and the facts produced by Narrowing have a weight
bounded by a constant (depending only on `R` and `sig`). -/

section Measure

/-- The number of non-ground nodes of a term. -/
def ng : Term F → Nat
  | .atom (.name _) => 0
  | .atom _ => 1
  | .app _ ts => if (ts.map ng).sum = 0 then 0 else 1 + (ts.map ng).sum

theorem ng_var (x : Nat) : ng (Term.var x : Term F) = 1 := by simp [ng]

theorem sum_map_eq_zero {α : Type} {g : α → Nat} : ∀ {L : List α},
    (L.map g).sum = 0 ↔ ∀ t ∈ L, g t = 0
  | [] => by simp
  | a :: L => by simp [sum_map_eq_zero, Nat.add_eq_zero_iff]

theorem sum_map_le {α : Type} {g h : α → Nat} : ∀ {L : List α}, (∀ t ∈ L, g t ≤ h t) →
    (L.map g).sum ≤ (L.map h).sum
  | [], _ => by simp
  | a :: L, H => by
    simp only [List.map_cons, List.sum_cons]
    have h1 := H a (by simp)
    have h2 := sum_map_le (L := L) fun t ht => H t (by simp [ht])
    omega

theorem sum_map_mul_add {α : Type} (c : Nat) (g : α → Nat) : ∀ L : List α,
    (L.map fun t => c * g t + 1).sum = c * (L.map g).sum + L.length
  | [] => by simp
  | a :: L => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, sum_map_mul_add c g L, Nat.mul_add]
    omega

theorem ng_app (f : F) (ts : List (Term F)) :
    ng (.app f ts) = if (ts.map ng).sum = 0 then 0 else 1 + (ts.map ng).sum := by
  simp [ng]

theorem ng_app_ge (f : F) (ts : List (Term F)) : (ts.map ng).sum ≤ ng (.app f ts) := by
  rw [ng_app]; split <;> omega

theorem ng_eq_zero {t : Term F} : ng t = 0 ↔ t.Ground := by
  induction t using Term.ind with
  | ha a =>
    cases a with
    | name n =>
      simp only [ng, true_iff]
      intro b hb; rw [Term.occ_atom] at hb; exact ⟨n, hb⟩
    | var x =>
      simp only [ng]
      exact ⟨fun h => absurd h (by omega), fun h => by obtain ⟨m, hm⟩ := h _ .here; cases hm⟩
    | param w =>
      simp only [ng]
      exact ⟨fun h => absurd h (by omega), fun h => by obtain ⟨m, hm⟩ := h _ .here; cases hm⟩
  | happ f ts ih =>
    have h1 : ng (Term.app f ts) = 0 ↔ (ts.map ng).sum = 0 := by
      rw [ng_app]; split <;> omega
    rw [h1, sum_map_eq_zero]
    constructor
    · intro h a ha
      obtain ⟨t, ht, hat⟩ := Term.occ_app.1 ha
      exact ((ih t ht).1 (h t ht)) a hat
    · intro h t ht
      exact (ih t ht).2 fun a ha => h a (Term.occ_app.2 ⟨t, ht, ha⟩)

/-- `σ` maps the variables of `t` to variables or ground terms. -/
def VG (σ : Nat → Term F) (t : Term F) : Prop :=
  ∀ x, t.vars x → (∃ z, σ x = .var z) ∨ (σ x).Ground

theorem ng_subst_le {σ : Nat → Term F} {t : Term F} (h : VG σ t) : ng (t.subst σ) ≤ ng t := by
  induction t using Term.ind with
  | ha a =>
    cases a with
    | name n =>
      have : (Term.atom (.name n) : Term F).Ground := fun b hb => ⟨n, Term.occ_atom.1 hb⟩
      rw [Term.subst_ground this]; exact Nat.le_refl _
    | var x =>
      rw [show (Term.atom (.var x) : Term F) = .var x from rfl, Term.subst_var]
      rcases h x .here with ⟨z, hz⟩ | hg
      · rw [hz, ng_var, ng_var]; exact Nat.le_refl 1
      · rw [ng_eq_zero.2 hg]; exact Nat.zero_le _
    | param w =>
      rw [show (Term.atom (.param w) : Term F) = .param w from rfl, Term.subst_param]; exact Nat.le_refl _
  | happ f ts ih =>
    rw [Term.subst_app]
    have hle : ((ts.map (Term.subst σ)).map ng).sum ≤ (ts.map ng).sum := by
      rw [List.map_map]
      exact sum_map_le fun t ht => ih t ht fun x hx => h x (Term.occ_app.2 ⟨t, ht, hx⟩)
    rw [ng_app, ng_app]; split <;> split <;> omega

theorem vg_ren (π : Nat → Nat) (t : Term F) : VG (Term.ren π) t :=
  fun x _ => Or.inl ⟨π x, rfl⟩

theorem ng_ren {π : Nat → Nat} (hπ : Bijective π) (t : Term F) :
    ng (t.subst (Term.ren π)) = ng t := by
  have h1 := ng_subst_le (vg_ren π t)
  have h2 := ng_subst_le (vg_ren hπ.inv (t.subst (Term.ren π)))
  rw [Term.ren_inv hπ] at h2
  omega

/-- The weight of a side term. -/
def tm (c : Nat) (t : Term F) : Nat := c * ng t + if ng t = 0 then 1 else 0

/-- The weight of a list of side terms. -/
def sm (c : Nat) (L : List (Term F)) : Nat := (L.map (tm c)).sum

theorem tm_pos {c : Nat} (hc : 1 ≤ c) (t : Term F) : 1 ≤ tm c t := by
  unfold tm
  split
  · omega
  · have : c ≤ c * ng t := Nat.le_mul_of_pos_right c (by omega)
    omega

theorem tm_le_ng (c : Nat) (t : Term F) : tm c t ≤ c * ng t + 1 := by
  unfold tm; split <;> omega

theorem tm_mono {c : Nat} (hc : 1 ≤ c) {a b : Term F} (h : ng a ≤ ng b) : tm c a ≤ tm c b := by
  unfold tm
  by_cases hb : ng b = 0
  · have ha : ng a = 0 := by omega
    simp [ha, hb]
  · have : c ≤ c * ng b := Nat.le_mul_of_pos_right c (by omega)
    have : c * ng a ≤ c * ng b := Nat.mul_le_mul_left c h
    by_cases ha : ng a = 0
    · simp only [ha, hb, ite_true, ite_false, Nat.mul_zero]; omega
    · simp only [ha, hb, ite_false]; omega

theorem tm_subst_le {c : Nat} (hc : 1 ≤ c) {σ : Nat → Term F} {t : Term F} (h : VG σ t) :
    tm c (t.subst σ) ≤ tm c t := tm_mono hc (ng_subst_le h)

theorem sm_subst_le {c : Nat} (hc : 1 ≤ c) {σ : Nat → Term F} {L : List (Term F)}
    (h : ∀ t ∈ L, VG σ t) : sm c (L.map (Term.subst σ)) ≤ sm c L := by
  unfold sm; rw [List.map_map]
  exact sum_map_le fun t ht => tm_subst_le hc (h t ht)

theorem sm_le_ng (c : Nat) (L : List (Term F)) : sm c L ≤ c * (L.map ng).sum + L.length := by
  unfold sm
  rw [← sum_map_mul_add]
  exact sum_map_le fun t _ => tm_le_ng c t

theorem sm_append (c : Nat) (A B : List (Term F)) : sm c (A ++ B) = sm c A + sm c B := by
  simp [sm]

theorem sm_ren {c : Nat} {π : Nat → Nat} (hπ : Bijective π) (L : List (Term F)) :
    sm c (L.map (Term.subst (Term.ren π))) = sm c L := by
  unfold sm; rw [List.map_map]
  congr 1; apply List.map_congr_left; intro t _
  simp [tm, ng_ren hπ]

/-- The measure of a deduction fact: the weight of its side conditions. -/
def dm (c : Nat) (f : DFact F) : Nat := sm c (f.side.map Prod.snd)

theorem dm_rename {c : Nat} {π : Nat → Nat} (hπ : Bijective π) (f : DFact F) :
    dm c (f.rename π) = dm c f := by
  unfold dm
  simp only [DFact.rename, Side.rename, List.map_map]
  rw [← sm_ren (c := c) hπ (f.side.map Prod.snd), List.map_map]; rfl

end Measure

section Decrease

variable {R : RewriteSystem F} {sig : Signature F} {ϕ : Frame F}

theorem sm_side_split (c : Nat) (pre post : Side F) (X : Nat) (u : Term F) :
    sm c ((pre ++ (X, u) :: post).map Prod.snd) = sm c ((pre ++ post).map Prod.snd) + tm c u := by
  simp only [sm, List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega

/-- F-Solving′ decreases the measure. -/
theorem measure_gSolving {c : Nat} (hc : 1 ≤ c) {Δ pre post : Side F} {X : Nat} {u : Term F}
    (hside : Δ = pre ++ (X, u) :: post) :
    sm c ((pre ++ post).map Prod.snd) < sm c (Δ.map Prod.snd) := by
  rw [hside, sm_side_split]; have := tm_pos hc u; omega

end Decrease

end CK
