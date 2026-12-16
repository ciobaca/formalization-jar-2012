import ComputingKnowledge.Complexity

/-!
# Theorem 2 (Section 6.2): runs of the optimized saturation

Finite runs of the optimized saturation in which every step adds a new fact, what each step
adds (Narrowing, F-Solving, F-Solving′, Unifying, E-Solving′), the uniqueness of these outputs,
the counting lemmas that do not depend on the theory, the final arithmetic and the size of a
frame. The counting argument is in `Theorem2Gen.lean`; its instances are in
`Theorem2.lean` (subterm convergent theories), `Theorem2Mal.lean`, `Theorem2Blind.lean` and
`Theorem2TD.lean`.
-/

namespace CK

variable {F : Type}

open Classical

/-- The term at position `|pre|` of a renamed side condition. -/
theorem side_at_ren {Δ : Side F} {α : Nat → Nat} {pre post : Side F} {X : Nat} {u : Term F}
    (h : Side.rename α Δ = pre ++ (X, u) :: post) :
    ∃ p rest, Δ.drop pre.length = p :: rest ∧ u = p.2.subst (Term.ren α) := by
  have h1 : Side.rename α (Δ.drop pre.length) = (X, u) :: post := by
    show (Δ.drop pre.length).map _ = _
    rw [List.map_drop]
    show (Side.rename α Δ).drop pre.length = _
    rw [h, List.drop_left]
  cases hd : Δ.drop pre.length with
  | nil => rw [hd] at h1; simp [Side.rename] at h1
  | cons p rest =>
    rw [hd] at h1
    simp only [Side.rename, List.map_cons, List.cons.injEq, Prod.mk.injEq] at h1
    exact ⟨p, rest, rfl, h1.1.2.symm⟩

/-- A ground side condition at a given position is the same in all renamings. -/
theorem ground_side_eq {Δ : Side F} {α α' : Nat → Nat} (hα : Bijective α)
    {pre post pre' post' : Side F} {X X' : Nat} {u u' : Term F}
    (h : Side.rename α Δ = pre ++ (X, u) :: post)
    (h' : Side.rename α' Δ = pre' ++ (X', u') :: post')
    (hlen : pre.length = pre'.length) (hu : u.Ground) : u' = u := by
  obtain ⟨p, rest, hd, hpu⟩ := side_at_ren h
  obtain ⟨p', rest', hd', hpu'⟩ := side_at_ren h'
  rw [← hlen, hd] at hd'
  simp only [List.cons.injEq] at hd'
  obtain ⟨rfl, rfl⟩ := hd'
  have e : p.2 = u := by rw [← Term.ren_inv hα p.2, ← hpu, Term.subst_ground hu]
  rw [hpu', e, Term.subst_ground hu]

namespace ORun

variable {R : RewriteSystem F} {ch : RecipeChoice F} {gch : GroundChoice F}
  {sig : Signature F} {ϕ : Frame F} {n : Nat} (ρ : ORun R ch gch sig ϕ n)

/-! ### What each step adds -/

/-- Narrowing at step `j`, at the root of a renaming of the solved fact `g`, with rule `(l, r)`,
produces `f₀`. -/
def NOut (j : Nat) : DFact F × Rule F → DFact F → Prop
  | (g, (l, r)), f₀ => g ∈ (ρ.s j).facts ∧ g.Sep ∧ g.Solved ∧ (l, r) ∈ R.rules ∧
      ∃ π σ, Bijective π ∧ IsMGU σ l (g.t.subst (Term.ren π)) ∧
        (∀ z, (g.rename π).Vars z → ¬ l.vars z) ∧
        f₀ = nOut (g.rename π) Ctx.hole r σ ∧ Update ch (ρ.s j) f₀ (ρ.s (j + 1))

/-- F-Solving at step `j`, on renamings of `x` and of the solved fact `g`, on the (non-ground)
side condition at position `k`, produces `f₀`. -/
def FOut (x : DFact F) (j : Nat) : DFact F × Nat → DFact F → Prop
  | (g, k), f₀ => x ∈ (ρ.s j).facts ∧ x.Sep ∧ g ∈ (ρ.s j).facts ∧ g.Sep ∧ g.Solved ∧
      ∃ (α β : Nat → Nat) (pre post : Side F) (X : Nat) (u : Term F) (σ : Nat → Term F),
        Bijective α ∧ Bijective β ∧ (x.rename α).side = pre ++ (X, u) :: post ∧ pre.length = k ∧
        (∀ y, u ≠ .var y) ∧ ¬ u.Ground ∧ IsMGU σ (g.rename β).t u ∧
        (∀ z, (x.rename α).Vars z → ¬ (g.rename β).Vars z) ∧
        f₀ = fsOut (x.rename α) (g.rename β) pre post X σ ∧ Update ch (ρ.s j) f₀ (ρ.s (j + 1))

/-- F-Solving′ at step `j`, on a renaming of `x`, on the ground side condition at position `k`,
produces `f₀`. -/
def GOut (x : DFact F) (j k : Nat) (f₀ : DFact F) : Prop :=
  x ∈ (ρ.s j).facts ∧ ∃ (α π : Nat → Nat) (pre post : Side F) (X : Nat) (u : Term F),
    Bijective α ∧ Bijective π ∧ (x.rename α).side = pre ++ (X, u) :: post ∧ pre.length = k ∧
    u.Ground ∧ Generated (ρ.s j).facts u ∧
    (∀ z, (x.rename α).Vars z → ¬ ((gch (ρ.s j).facts u).subst (Term.ren π)).vars z) ∧
    f₀ = gOut (x.rename α) pre post X ((gch (ρ.s j).facts u).subst (Term.ren π)) ∧
    Update ch (ρ.s j) f₀ (ρ.s (j + 1))

/-- Unifying at step `j`, on renamings of the solved facts `x` and `g`, adds `e`. -/
def UOut (j : Nat) : DFact F × DFact F → EFact F → Prop
  | (x, g), e => x ∈ (ρ.s j).facts ∧ x.Sep ∧ g ∈ (ρ.s j).facts ∧ g.Sep ∧ x.Solved ∧ g.Solved ∧
      ∃ (α β : Nat → Nat) (σ : Nat → Term F), Bijective α ∧ Bijective β ∧
        IsMGU σ (g.rename β).t (x.rename α).t ∧ (∀ z, (x.rename α).Vars z → ¬ (g.rename β).Vars z) ∧
        e = unOut (x.rename α) (g.rename β) σ ∧ ρ.AddE j e

/-- E-Solving′ at step `j`, on a renaming of `y`, on the ground side condition at position `k`,
adds `e`. -/
def GEOut (y : EFact F) (j k : Nat) (e : EFact F) : Prop :=
  y ∈ (ρ.s j).eqs ∧ ∃ (α π : Nat → Nat) (pre post : Side F) (Y : Nat) (s : Term F),
    Bijective α ∧ Bijective π ∧ (y.rename α).side = pre ++ (Y, s) :: post ∧ pre.length = k ∧
    s.Ground ∧ Generated (ρ.s j).facts s ∧
    (∀ z, (y.rename α).Vars z → ¬ ((gch (ρ.s j).facts s).subst (Term.ren π)).vars z) ∧
    e = geOut (y.rename α) pre post Y ((gch (ρ.s j).facts s).subst (Term.ren π)) ∧ ρ.AddE j e

variable {ρ}

theorem NOut.unique {j j' : Nat} {a : DFact F × Rule F} {f₀ f₀' : DFact F}
    (h : ρ.NOut j a f₀) (h' : ρ.NOut j' a f₀') : DFact.Equiv f₀ f₀' := by
  obtain ⟨g, l, r⟩ := a
  obtain ⟨_, hgs, _, hlr, π, σ, hπ, hσ, hd, rfl, _⟩ := h
  obtain ⟨_, _, _, _, π', σ', hπ', hσ', hd', rfl, _⟩ := h'
  exact narrowing_unique (C₀ := Ctx.hole) (t₀ := g.t) hgs rfl (R.varsRhs _ hlr) hπ hσ hd hπ' hσ' hd'

theorem NOut.upd {j : Nat} {a : DFact F × Rule F} {f₀ : DFact F} (h : ρ.NOut j a f₀) :
    Update ch (ρ.s j) f₀ (ρ.s (j + 1)) := by
  obtain ⟨g, l, r⟩ := a
  exact h.2.2.2.2.choose_spec.choose_spec.2.2.2.2

theorem FOut.unique {x : DFact F} {j j' : Nat} {a : DFact F × Nat} {f₀ f₀' : DFact F}
    (h : ρ.FOut x j a f₀) (h' : ρ.FOut x j' a f₀') : DFact.Equiv f₀ f₀' := by
  obtain ⟨g, k⟩ := a
  obtain ⟨_, hxs, _, hgs, _, α, β, pre, post, X, u, σ, hα, hβ, hside, hk, _, _, hσ, hd, rfl, _⟩ := h
  obtain ⟨_, _, _, _, _, α', β', pre', post', X', u', σ', hα', hβ', hside', hk', _, _, hσ', hd',
    rfl, _⟩ := h'
  exact fSolving_unique hxs hgs hα hβ hside hσ hd hα' hβ' hside' hσ' hd' (hk.trans hk'.symm)

theorem FOut.upd {x : DFact F} {j : Nat} {a : DFact F × Nat} {f₀ : DFact F}
    (h : ρ.FOut x j a f₀) : Update ch (ρ.s j) f₀ (ρ.s (j + 1)) := by
  obtain ⟨g, k⟩ := a
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hu⟩ := h
  exact hu

theorem GOut.upd {x : DFact F} {j k : Nat} {f₀ : DFact F} (h : ρ.GOut x j k f₀) :
    Update ch (ρ.s j) f₀ (ρ.s (j + 1)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hu⟩ := h
  exact hu

/-- With a stable ground choice, the recipe chosen for a generated ground term does not
change along the run. -/
theorem gch_eq (hgs : GChoiceStable gch) {i j : Nat} (hij : i ≤ j) (hj : j ≤ n) {u : Term F}
    (hg : Generated (ρ.s i).facts u) : gch (ρ.s j).facts u = gch (ρ.s i).facts u := by
  obtain ⟨L, hL⟩ := ρ.facts_suffix hij hj
  rw [hL]; exact hgs L _ u hg

theorem gch_eq' (hgs : GChoiceStable gch) {i j : Nat} (hi : i ≤ n) (hj : j ≤ n) {u : Term F}
    (hg : Generated (ρ.s i).facts u) (hg' : Generated (ρ.s j).facts u) :
    gch (ρ.s j).facts u = gch (ρ.s i).facts u := by
  rcases Nat.le_total i j with h | h
  · exact gch_eq hgs h hj hg
  · exact (gch_eq hgs h hi hg').symm

theorem GOut.unique (hgs : GChoiceStable gch) {x : DFact F} {j j' k : Nat} (hj : j ≤ n)
    (hj' : j' ≤ n) {f₀ f₀' : DFact F} (h : ρ.GOut x j k f₀) (h' : ρ.GOut x j' k f₀') :
    DFact.Equiv f₀ f₀' := by
  obtain ⟨_, α, π, pre, post, X, u, hα, hπ, hside, hk, hug, hgen, hd, rfl, _⟩ := h
  obtain ⟨_, α', π', pre', post', X', u', hα', hπ', hside', hk', _, hgen', hd', rfl, _⟩ := h'
  have hl : pre.length = pre'.length := hk.trans hk'.symm
  obtain rfl := ground_side_eq hα hside hside' hl hug
  rw [gch_eq' hgs hj hj' hgen hgen'] at hd' ⊢
  exact gSolving_unique hα hπ hside hd hα' hπ' hside' hd' hl

theorem UOut.unique {j j' : Nat} {a : DFact F × DFact F} {e e' : EFact F}
    (h : ρ.UOut j a e) (h' : ρ.UOut j' a e') : EFact.Equiv e e' := by
  obtain ⟨x, g⟩ := a
  obtain ⟨_, hxs, _, hgs, _, _, α, β, σ, hα, hβ, hσ, hd, rfl, _⟩ := h
  obtain ⟨_, _, _, _, _, _, α', β', σ', hα', hβ', hσ', hd', rfl, _⟩ := h'
  exact unifying_unique hxs hgs hα hβ hσ hd hα' hβ' hσ' hd'

theorem UOut.add {j : Nat} {a : DFact F × DFact F} {e : EFact F} (h : ρ.UOut j a e) :
    ρ.AddE j e := by
  obtain ⟨x, g⟩ := a
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := h
  exact h

theorem GEOut.unique (hgs : GChoiceStable gch) {y : EFact F} {j j' k : Nat} (hj : j ≤ n)
    (hj' : j' ≤ n) {e e' : EFact F} (h : ρ.GEOut y j k e) (h' : ρ.GEOut y j' k e') :
    EFact.Equiv e e' := by
  obtain ⟨_, α, π, pre, post, Y, s, hα, hπ, hside, hk, hsg, hgen, hd, rfl, _⟩ := h
  obtain ⟨_, α', π', pre', post', Y', s', hα', hπ', hside', hk', _, hgen', hd', rfl, _⟩ := h'
  have hl : pre.length = pre'.length := hk.trans hk'.symm
  obtain rfl := ground_side_eq hα hside hside' hl hsg
  rw [gch_eq' hgs hj hj' hgen hgen'] at hd' ⊢
  exact geSolving_unique hα hπ hside hd hα' hπ' hside' hd' hl

theorem GEOut.add {y : EFact F} {j k : Nat} {e : EFact F} (h : ρ.GEOut y j k e) : ρ.AddE j e := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := h
  exact h

theorem not_var_ground {x : Nat} : ¬ (Term.var x : Term F).Ground := fun h => by
  obtain ⟨n, hn⟩ := h _ .here; cases hn

/-- The parent of F-Solving is unsolved. -/
theorem FOut.parent {x : DFact F} {j : Nat} {a : DFact F × Nat} {f₀ : DFact F}
    (h : ρ.FOut x j a f₀) : x ∈ (ρ.s j).facts ∧ ¬ x.Solved := by
  obtain ⟨g, k⟩ := a
  obtain ⟨hx, _, _, _, _, α, _, pre, post, X, u, _, _, _, hside, _, huv, _⟩ := h
  refine ⟨hx, fun hs => ?_⟩
  obtain ⟨y, hy⟩ := Side.solved_rename' hs α (X, u) (by
    show (X, u) ∈ (x.rename α).side; rw [hside]; simp)
  exact huv y hy

theorem GOut.parent {x : DFact F} {j k : Nat} {f₀ : DFact F} (h : ρ.GOut x j k f₀) :
    x ∈ (ρ.s j).facts ∧ ¬ x.Solved := by
  obtain ⟨hx, α, _, pre, post, X, u, _, _, hside, _, hug, _⟩ := h
  refine ⟨hx, fun hs => ?_⟩
  obtain ⟨y, hy⟩ := Side.solved_rename' hs α (X, u) (by
    show (X, u) ∈ (x.rename α).side; rw [hside]; simp)
  have : u = .var y := hy
  rw [this] at hug; exact not_var_ground hug

theorem length_le_sm {c : Nat} (hc : 1 ≤ c) : ∀ L : List (Term F), L.length ≤ sm c L
  | [] => Nat.le_refl _
  | t :: L => by
    have := length_le_sm hc L; have := tm_pos hc t
    simp only [sm, List.map_cons, List.sum_cons, List.length_cons] at *; omega

theorem side_length_le_dm {c : Nat} (hc : 1 ≤ c) (x : DFact F) : x.side.length ≤ dm c x := by
  have := length_le_sm hc (x.side.map Prod.snd); simpa [dm] using this

/-- The index of F-Solving is a position of the side conditions of the parent. -/
theorem FOut.idx {x : DFact F} {j : Nat} {a : DFact F × Nat} {f₀ : DFact F}
    (h : ρ.FOut x j a f₀) : a.1 ∈ (ρ.s j).facts ∧ a.1.Solved ∧ a.2 < x.side.length := by
  obtain ⟨g, k⟩ := a
  obtain ⟨_, _, hg, _, hgs, α, _, pre, post, _, _, _, _, _, hside, hk, _⟩ := h
  refine ⟨hg, hgs, ?_⟩
  have := congrArg List.length hside
  simp [DFact.rename, Side.rename] at this
  simp only; omega

theorem GOut.idx {x : DFact F} {j k : Nat} {f₀ : DFact F} (h : ρ.GOut x j k f₀) :
    k < x.side.length := by
  obtain ⟨_, α, _, pre, post, _, _, _, _, hside, hk, _⟩ := h
  have := congrArg List.length hside
  simp [DFact.rename, Side.rename] at this
  omega

theorem GEOut.idx {y : EFact F} {j k : Nat} {e : EFact F} (h : ρ.GEOut y j k e) :
    k < y.side.length ∧ e.side.length + 1 = y.side.length := by
  obtain ⟨_, α, _, pre, post, _, _, _, _, hside, hk, _, _, _, rfl, _⟩ := h
  have := congrArg List.length hside
  simp [EFact.rename, Side.rename] at this
  simp only [geOut, List.length_append]; omega

theorem NOut.idx {j : Nat} {a : DFact F × Rule F} {f₀ : DFact F} (h : ρ.NOut j a f₀) :
    a.1 ∈ (ρ.s j).facts ∧ a.1.Solved ∧ a.2 ∈ R.rules := by
  obtain ⟨g, l, r⟩ := a
  exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩

theorem UOut.idx {j : Nat} {a : DFact F × DFact F} {e : EFact F} (h : ρ.UOut j a e) :
    a.1 ∈ (ρ.s j).facts ∧ a.1.Solved ∧ a.2 ∈ (ρ.s j).facts ∧ a.2.Solved := by
  obtain ⟨x, g⟩ := a
  exact ⟨h.1, h.2.2.2.2.1, h.2.2.1, h.2.2.2.2.2.1⟩

/-- F-Solving′ decreases the measure. -/
theorem GOut.measure {x : DFact F} {j k : Nat} {f₀ : DFact F} (h : ρ.GOut x j k f₀) :
    dm (arSum sig + 1) f₀ < dm (arSum sig + 1) x := by
  obtain ⟨_, α, π, pre, post, X, u, hα, _, hside, _, _, _, _, rfl, _⟩ := h
  rw [← dm_rename (c := arSum sig + 1) hα x]
  exact measure_gSolving (by omega) hside

/-- The bound on the measure of the facts produced by Narrowing. -/
def rootBound (R : RewriteSystem F) (sig : Signature F) : Nat :=
  (arSum sig + 1) * (R.rules.map fun lr => ng lr.1).sum + arSum sig



/-! ### Counting -/

variable (ρ)

/-- The solved facts at the end of the run. -/
noncomputable def SolF : List (DFact F) := (ρ.s n).facts.filter fun f => f.Solved

/-- The measure of the deduction fact added at step `j`. -/
noncomputable def mD (j : Nat) : Nat :=
  if h : ∃ d, ρ.AddD j d then dm (arSum sig + 1) (Classical.choose h) else 0

/-- The side length of the equational fact added at step `j`. -/
noncomputable def mE (j : Nat) : Nat :=
  if h : ∃ e, ρ.AddE j e then (Classical.choose h).side.length else 0

/-- Step `j` adds an unsolved deduction fact. -/
def PresU (j : Nat) : Prop := j < n ∧ ∃ d, ρ.AddD j d ∧ ¬ d.Solved

/-- Step `j` adds an unsolved deduction fact by F-Solving or F-Solving′ from the fact added at
step `i`. -/
def ChildU (i j : Nat) : Prop :=
  ρ.PresU j ∧ ∃ x, ρ.AddD i x ∧ ((∃ a f₀, ρ.FOut x j a f₀) ∨ (∃ k f₀, ρ.GOut x j k f₀))

variable {ρ}

theorem mem_SolF {j : Nat} (hj : j ≤ n) {g : DFact F} (hg : g ∈ (ρ.s j).facts) (hs : g.Solved) :
    g ∈ ρ.SolF :=
  List.mem_filter.2 ⟨ρ.facts_mono hj (Nat.le_refl _) hg, decide_eq_true hs⟩

theorem mD_eq {j : Nat} {d : DFact F} (hd : ρ.AddD j d) : ρ.mD j = dm (arSum sig + 1) d := by
  have hex : ∃ d, ρ.AddD j d := ⟨d, hd⟩
  simp only [mD, hex, dite_true]
  rw [(Classical.choose_spec hex).unique hd]

theorem mE_eq {j : Nat} {e : EFact F} (he : ρ.AddE j e) : ρ.mE j = e.side.length := by
  have hex : ∃ e, ρ.AddE j e := ⟨e, he⟩
  simp only [mE, hex, dite_true]
  rw [(Classical.choose_spec hex).unique he]

theorem upd_of_D {j : Nat} (hj : j < n) {d : DFact F} (hd : ρ.AddD j d) :
    ∃ f₀, Update ch (ρ.s j) f₀ (ρ.s (j + 1)) := by
  rcases (ρ.step j hj).upd' with h | ⟨e, he⟩
  · exact h
  · exact (not_AddD_AddE hd he).elim

theorem unsolved_eq {j : Nat} {f₀ d : DFact F} (hu : Update ch (ρ.s j) f₀ (ρ.s (j + 1)))
    (hd : ρ.AddD j d) (hns : ¬ d.Solved) : d = f₀ :=
  ((upd_D hu hd).resolve_left fun h => hns h.1).2

/-- The operations producing a deduction fact. -/
inductive DOp (F : Type) where
  | narr (a : DFact F × Rule F)
  | fs (x : DFact F) (a : DFact F × Nat)
  | gs (x : DFact F) (k : Nat)

variable (ρ)

def DOut (j : Nat) : DOp F → DFact F → Prop
  | .narr a => ρ.NOut j a
  | .fs x a => ρ.FOut x j a
  | .gs x k => ρ.GOut x j k

/-- Step `j` adds an equational fact by `⊕` (redundant deduction fact). -/
def RedC (j : Nat) : Prop := j < n ∧ (∃ e, ρ.AddE j e) ∧ ∃ o f₀, ρ.DOut j o f₀

/-- Step `j` is Unifying. -/
def UC (j : Nat) : Prop := j < n ∧ ∃ a e, ρ.UOut j a e

/-- Step `j` adds an equational fact. -/
def PresE (j : Nat) : Prop := j < n ∧ ∃ e, ρ.AddE j e

/-- Step `j` is E-Solving′ on the equational fact added at step `i`. -/
def ChildE (i j : Nat) : Prop := ρ.PresE j ∧ ∃ y, ρ.AddE i y ∧ ∃ k e, ρ.GEOut y j k e

/-- The operations that can produce a deduction fact. -/
noncomputable def ops (M : Nat) : List (DOp F) :=
  (prodL ρ.SolF R.rules).map DOp.narr ++
    (prodL (ρ.s n).facts (prodL ρ.SolF (List.range M))).map (fun p => DOp.fs p.1 p.2) ++
    (prodL (ρ.s n).facts (List.range M)).map (fun p => DOp.gs p.1 p.2)

variable {ρ}

theorem DOut.upd {j : Nat} {o : DOp F} {f₀ : DFact F} (h : ρ.DOut j o f₀) :
    Update ch (ρ.s j) f₀ (ρ.s (j + 1)) := by
  cases o with
  | narr a => exact NOut.upd h
  | fs x a => exact FOut.upd h
  | gs x k => exact GOut.upd h

theorem DOut.unique (hgs : GChoiceStable gch) {j j' : Nat} (hj : j ≤ n) (hj' : j' ≤ n)
    {o : DOp F} {f₀ f₀' : DFact F} (h : ρ.DOut j o f₀) (h' : ρ.DOut j' o f₀') :
    DFact.Equiv f₀ f₀' := by
  cases o with
  | narr a => exact NOut.unique h h'
  | fs x a => exact FOut.unique h h'
  | gs x k => exact GOut.unique hgs hj hj' h h'

theorem length_ops (M : Nat) : (ρ.ops M).length =
    ρ.SolF.length * R.rules.length + (ρ.s n).facts.length * (ρ.SolF.length * M) +
      (ρ.s n).facts.length * M := by
  simp [ops, length_prodL]; omega

/-- **Unifying**: at most `|SolF|²` steps. -/
theorem uc_le : cnt n ρ.UC ≤ ρ.SolF.length * ρ.SolF.length := by
  have h := cnt_le_label (prodL ρ.SolF ρ.SolF) n ρ.UC
    (fun a j => j < n ∧ ∃ e, ρ.UOut j a e)
    (by
      rintro j hj ⟨_, a, e, h⟩
      obtain ⟨h1, h2, h3, h4⟩ := h.idx
      exact ⟨a, mem_prodL (mem_SolF (by omega) h1 h2) (mem_SolF (by omega) h3 h4), hj, e, h⟩)
    (by
      rintro a j j' ⟨hj, e, h⟩ ⟨hj', e', h'⟩
      exact AddE.inj hj hj' h.add h'.add (h.unique h'))
  rwa [length_prodL] at h

/-- Every step adds a deduction fact or an equational fact. -/
theorem n_le : n ≤ cnt n (fun j => ∃ d, ρ.AddD j d ∧ d.Solved) + cnt n ρ.PresU +
    cnt n ρ.PresE := by
  have h1 := cnt_or_le (n := n) (P := fun _ => True) (P₁ := fun j => ∃ d, ρ.AddD j d)
    (P₂ := ρ.PresE) fun j hj _ => (ρ.add hj).imp id fun h => ⟨hj, h⟩
  rw [cnt_true] at h1
  have h2 := cnt_or_le (n := n) (P := fun j => ∃ d, ρ.AddD j d)
    (P₁ := fun j => ∃ d, ρ.AddD j d ∧ d.Solved) (P₂ := ρ.PresU) fun j hj ⟨d, hd⟩ => by
      by_cases hs : d.Solved
      · exact Or.inl ⟨d, hd, hs⟩
      · exact Or.inr ⟨hj, d, hd, hs⟩
  omega

end ORun

/-! ### The polynomial bound -/

theorem pw_le {X x a b : Nat} (hX : 1 ≤ X) (hx : x ≤ X ^ a) (hab : a ≤ b) : x ≤ X ^ b :=
  Nat.le_trans hx (Nat.pow_le_pow_right hX hab)

theorem pw_add {X x y a : Nat} (hX : 2 ≤ X) (hx : x ≤ X ^ a) (hy : y ≤ X ^ a) :
    x + y ≤ X ^ (a + 1) := by
  rw [Nat.pow_succ]
  have := Nat.mul_le_mul_left (X ^ a) hX
  omega

theorem pw_mul {X x y a b : Nat} (hx : x ≤ X ^ a) (hy : y ≤ X ^ b) : x * y ≤ X ^ (a + b) := by
  rw [Nat.pow_add]; exact Nat.mul_le_mul hx hy

theorem pw_one {X x : Nat} (hx : x ≤ X) : x ≤ X ^ 1 := by rw [Nat.pow_one]; exact hx

/-- The arithmetic of Theorem 2. -/
theorem t2_arith {S Dn DS U E UC Red Mr A Rl Sy Ll n : Nat}
    (hS : S ≤ Ll + Sy) (hDS : DS ≤ Ll + Sy)
    (hU : U ≤ S * Rl * (Mr + 1) * (Mr * (S + 1) + 1) ^ (Mr + 1))
    (hDn : Dn ≤ Ll + Sy + DS + U) (hRed : Red ≤ (S * Rl + Dn * (S * Mr) + Dn * Mr) * (Dn + 1))
    (hUC : UC ≤ S * S) (hE : E ≤ (UC + Red) * (2 * A + 1) * (2 * A + 1) ^ (2 * A + 1))
    (hn : n ≤ DS + U + E) :
    n ≤ ((Rl + 1) * (2 * Mr + 2) * (2 * A + 2) * (Sy + 1)) ^ (2 * Mr + 2 * A + 22) *
      (Ll + 1) ^ (2 * Mr + 2 * A + 22) := by
  have f1 : ∀ a b : Nat, 1 ≤ b → a ≤ a * b := fun a b hb => Nat.le_mul_of_pos_right a hb
  have f2 : ∀ a b : Nat, 1 ≤ a → b ≤ a * b := fun a b ha => Nat.le_mul_of_pos_left b ha
  have k1 := f2 (Rl + 1) (2 * Mr + 2) (by omega)
  have k2 := f1 (Rl + 1) (2 * Mr + 2) (by omega)
  have k3 := f1 ((Rl + 1) * (2 * Mr + 2)) (2 * A + 2) (by omega)
  have k4 := f2 ((Rl + 1) * (2 * Mr + 2)) (2 * A + 2) (Nat.mul_pos (by omega) (by omega))
  have k5 := f1 ((Rl + 1) * (2 * Mr + 2) * (2 * A + 2)) (Ll + Sy + 1) (by omega)
  have k6 := f2 ((Rl + 1) * (2 * Mr + 2) * (2 * A + 2)) (Ll + Sy + 1)
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
  have k7 : (2 * Mr + 2) * (Ll + Sy + 1) ≤ (Rl + 1) * (2 * Mr + 2) * (2 * A + 2) * (Ll + Sy + 1) := by
    have e : (Rl + 1) * (2 * Mr + 2) * (2 * A + 2) * (Ll + Sy + 1) =
        ((Rl + 1) * (2 * A + 2)) * ((2 * Mr + 2) * (Ll + Sy + 1)) := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [e]; exact f2 _ _ (Nat.mul_pos (by omega) (by omega))
  have k8 : Mr * (S + 1) + 1 ≤ (2 * Mr + 2) * (Ll + Sy + 1) := by
    have h1 : Mr * (S + 1) + 1 ≤ (Mr + 1) * (S + 1) := by rw [Nat.succ_mul]; omega
    have h2 : (Mr + 1) * (S + 1) ≤ (2 * Mr + 2) * (Ll + Sy + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have k9 : (Rl + 1) * (2 * Mr + 2) * (2 * A + 2) * (Ll + Sy + 1) ≤
      (Rl + 1) * (2 * Mr + 2) * (2 * A + 2) * (Sy + 1) * (Ll + 1) := by
    rw [Nat.mul_assoc _ (Sy + 1)]
    exact Nat.mul_le_mul_left _ (by rw [Nat.succ_mul, Nat.mul_succ]; omega)
  have k10 : 1 ≤ (2 * Mr + 2) * (Ll + Sy + 1) := Nat.mul_pos (by omega) (by omega)
  generalize hX : (Rl + 1) * (2 * Mr + 2) * (2 * A + 2) * (Ll + Sy + 1) = X at *
  have hX2 : 2 ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  have bS : S ≤ X ^ 1 := pw_one (by omega)
  have bRl : Rl ≤ X ^ 1 := pw_one (by omega)
  have bM : Mr ≤ X ^ 1 := pw_one (by omega)
  have bM1 : Mr + 1 ≤ X ^ 1 := pw_one (by omega)
  have bMS : Mr * (S + 1) + 1 ≤ X := by omega
  have bA : 2 * A + 1 ≤ X := by omega
  have bU : U ≤ X ^ (Mr + 4) := by
    have h1 := pw_mul (pw_mul (pw_mul bS bRl) bM1) (Nat.pow_le_pow_left bMS (Mr + 1))
    exact Nat.le_trans hU (pw_le hX1 h1 (by omega))
  have bDS : DS ≤ X ^ (Mr + 4) := pw_le hX1 (pw_one (by omega)) (by omega)
  have bSb : Ll + Sy ≤ X ^ (Mr + 4) := pw_le hX1 (pw_one (by omega)) (by omega)
  have bDn : Dn ≤ X ^ (Mr + 6) := by
    have h1 := pw_add hX2 bSb bDS
    have h2 : Ll + Sy + DS + U ≤ X ^ (Mr + 6) := pw_add hX2 h1 (pw_le hX1 bU (by omega))
    omega
  have bone : 1 ≤ X ^ (Mr + 6) := Nat.pow_pos (by omega)
  have bDn1 : Dn + 1 ≤ X ^ (Mr + 7) := pw_add hX2 bDn bone
  have o1 : S * Rl ≤ X ^ (Mr + 8) := pw_le hX1 (pw_mul bS bRl) (by omega)
  have o2 : Dn * (S * Mr) ≤ X ^ (Mr + 8) := pw_le hX1 (pw_mul bDn (pw_mul bS bM)) (by omega)
  have o3 : Dn * Mr ≤ X ^ (Mr + 9) := pw_le hX1 (pw_mul bDn bM) (by omega)
  have bops : S * Rl + Dn * (S * Mr) + Dn * Mr ≤ X ^ (Mr + 10) :=
    pw_add hX2 (pw_add hX2 o1 o2) o3
  have bRed : Red ≤ X ^ (2 * Mr + 17) :=
    Nat.le_trans hRed (pw_le hX1 (pw_mul bops bDn1) (by omega))
  have bUC : UC ≤ X ^ (2 * Mr + 17) := Nat.le_trans hUC (pw_le hX1 (pw_mul bS bS) (by omega))
  have bUR : UC + Red ≤ X ^ (2 * Mr + 18) := pw_add hX2 bUC bRed
  have bE : E ≤ X ^ (2 * Mr + 2 * A + 21) :=
    Nat.le_trans hE (pw_le hX1 (pw_mul (pw_mul bUR (pw_one bA))
      (Nat.pow_le_pow_left bA (2 * A + 1))) (by omega))
  have bDU : DS + U ≤ X ^ (2 * Mr + 2 * A + 21) := pw_le hX1 (pw_add hX2 bDS bU) (by omega)
  have bn : n ≤ X ^ (2 * Mr + 2 * A + 22) := Nat.le_trans hn (pw_add hX2 bDU bE)
  refine Nat.le_trans bn ?_
  rw [← Nat.mul_pow]
  exact Nat.pow_le_pow_left k9 _


/-! ### The size of a frame -/

/-- The list of the subterms of a term, one per node. -/
def subterms : Term F → List (Term F)
  | .atom a => [.atom a]
  | .app f ts => .app f ts :: ts.flatMap subterms

/-- The number of nodes of a term. -/
def nodes : Term F → Nat
  | .atom _ => 1
  | .app _ ts => 1 + (ts.map nodes).sum

theorem length_subterms (t : Term F) : (subterms t).length = nodes t := by
  induction t using Term.ind with
  | ha a => simp [subterms, nodes]
  | happ f ts ih =>
    simp only [subterms, nodes, List.length_cons, List.length_flatMap]
    rw [List.map_congr_left ih]; omega

theorem mem_subterms_fill (C : Ctx F) (v : Term F) : v ∈ subterms (C.fill v) := by
  induction C with
  | hole => cases v <;> simp [Ctx.fill, subterms]
  | app f pre C post ih =>
    simp only [Ctx.fill, subterms, List.mem_cons, List.mem_flatMap, List.mem_append]
    exact Or.inr ⟨_, Or.inr (Or.inl rfl), ih⟩

/-- The subterms of a frame, one per node of its terms. -/
def frameSubterms (ϕ : Frame F) : List (Term F) := ϕ.dom.flatMap fun w => subterms (ϕ.sub w)

/-- The size `|ϕ|` of a frame: the number of nodes of its terms. -/
def frameSize (ϕ : Frame F) : Nat := (ϕ.dom.map fun w => nodes (ϕ.sub w)).sum

theorem covers_frameSubterms (ϕ : Frame F) : Covers ϕ (frameSubterms ϕ) := by
  intro w hw v ⟨C, h⟩
  exact List.mem_flatMap.2 ⟨w, hw, h ▸ mem_subterms_fill C v⟩

theorem length_frameSubterms (ϕ : Frame F) : (frameSubterms ϕ).length = frameSize ϕ := by
  simp only [frameSubterms, frameSize, List.length_flatMap, length_subterms]

end CK
