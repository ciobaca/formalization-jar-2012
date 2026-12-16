import ComputingKnowledge.WellFormed

/-!
# Lemma 3 and Proposition 1 (completeness for equations)

Proofs following Appendix A.2 of the paper, for well-formed saturated knowledge bases.

Lemma 3 is proved in a slightly stronger form (`lemma3_core`): it applies to renamings of
facts of `E` (as produced by the rules), and the recipe variables of `U, V` that are not
among the `Xᵢ` keep values `ρ₀` chosen by the caller.  This is what the proof of
Proposition 1 needs, since here recipe variables of `R₀` that are not among the `Xᵢ` may be
instantiated in generation (see `Gen`).
-/

namespace CK

variable {F : Type}

open Classical

/-! ### Lists -/

theorem nodup_of_map {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.2 ⟨fun ha => h.1 (List.mem_map_of_mem ha), nodup_of_map h.2⟩

theorem nodup_map_on {α β : Type} {f : α → β} : ∀ {l : List α}, l.Nodup →
    (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, h, hf => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun ha => ?_, nodup_map_on h.2 fun x hx y hy =>
      hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.1 ha
    have := hf b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self ..) e
    subst this
    exact h.1 hb

theorem sum_erase_le (g : Nat → Nat) : ∀ (xs : List Nat) (y : Nat),
    (xs.map g).sum ≤ g y + ((xs.erase y).map g).sum
  | [], y => by simp
  | x :: xs, y => by
    by_cases h : x = y
    · subst h; simp [List.erase_cons_head]
    · rw [List.erase_cons_tail (by simpa using h)]
      have := sum_erase_le g xs y
      simp only [List.map_cons, List.sum_cons]; omega

theorem le_sum_of_mem' {α : Type} {g : α → Nat} {l : List α} {a : α} (h : a ∈ l) :
    g a ≤ (l.map g).sum := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have := ih h; simp only [List.map_cons, List.sum_cons]; omega

theorem sum_map_congr {α : Type} {g h : α → Nat} {l : List α} (H : ∀ a ∈ l, g a = h a) :
    (l.map g).sum = (l.map h).sum := by
  rw [List.map_congr_left H]

/-! ### Sizes -/

theorem tsz_subst_app (τ : Nat → Term F) (f : F) (us : List (Term F)) :
    tsz ((Term.app f us).subst τ) = 1 + (us.map fun u => tsz (u.subst τ)).sum := by
  simp only [Term.subst_app, tsz_app, List.map_map]; rfl

/-- For distinct variables occurring in `ts`, `Σ |xτ| ≤ Σ |tτ|`. -/
theorem sum_vars_le (τ : Nat → Term F) : ∀ (ts : List (Term F)) (xs : List Nat), xs.Nodup →
    (∀ x ∈ xs, ∃ t ∈ ts, t.vars x) →
    (xs.map fun x => tsz (τ x)).sum ≤ (ts.map fun t => tsz (t.subst τ)).sum
  | [], xs, _, h => by
    cases xs with
    | nil => simp
    | cons x _ => obtain ⟨t, ht, _⟩ := h x (List.mem_cons_self ..); simp at ht
  | .atom (.var y) :: ts, xs, hn, h => by
    have ih := sum_vars_le τ ts (xs.erase y) (hn.erase y) (fun x hx => by
      obtain ⟨hxy, hx⟩ := hn.mem_erase_iff.1 hx
      obtain ⟨t, ht, hxt⟩ := h x hx
      rcases List.mem_cons.1 ht with rfl | ht
      · simp [Term.vars] at hxt; exact absurd hxt hxy
      · exact ⟨t, ht, hxt⟩)
    have := sum_erase_le (fun x => tsz (τ x)) xs y
    simp only [List.map_cons, List.sum_cons, Term.subst_var]
    omega
  | .atom (.name n) :: ts, xs, hn, h => by
    have ih := sum_vars_le τ ts xs hn (fun x hx => by
      obtain ⟨t, ht, hxt⟩ := h x hx
      rcases List.mem_cons.1 ht with rfl | ht
      · simp [Term.vars] at hxt
      · exact ⟨t, ht, hxt⟩)
    simp only [List.map_cons, List.sum_cons]; omega
  | .atom (.param w) :: ts, xs, hn, h => by
    have ih := sum_vars_le τ ts xs hn (fun x hx => by
      obtain ⟨t, ht, hxt⟩ := h x hx
      rcases List.mem_cons.1 ht with rfl | ht
      · simp [Term.vars] at hxt
      · exact ⟨t, ht, hxt⟩)
    simp only [List.map_cons, List.sum_cons]; omega
  | .app f us :: ts, xs, hn, h => by
    have ih := sum_vars_le τ (us ++ ts) xs hn (fun x hx => by
      obtain ⟨t, ht, hxt⟩ := h x hx
      rcases List.mem_cons.1 ht with rfl | ht
      · obtain ⟨u, hu, hxu⟩ := Term.occ_app.1 hxt
        exact ⟨u, List.mem_append_left _ hu, hxu⟩
      · exact ⟨t, List.mem_append_right _ ht, hxt⟩)
    simp only [List.map_cons, List.sum_cons, tsz_subst_app, List.map_append,
      List.sum_append] at ih ⊢
    omega
termination_by ts _ _ _ => (ts.map tsz).sum
decreasing_by
  all_goals simp_wf
  all_goals simp [tsz, List.sum_append]
  all_goals omega

/-- **Size lemma**: for distinct variables `x₁ … xₖ` of a non-variable term `s`,
`Σ |xᵢτ| < |sτ|`. -/
theorem sum_vars_lt (τ : Nat → Term F) {s : Term F} (hs : ∀ y, s ≠ .var y) {xs : List Nat}
    (hn : xs.Nodup) (h : ∀ x ∈ xs, s.vars x) :
    (xs.map fun x => tsz (τ x)).sum < tsz (s.subst τ) := by
  cases s with
  | atom a =>
    cases a with
    | var y => exact absurd rfl (hs y)
    | name n =>
      cases xs with
      | nil => simp only [List.map_nil, List.sum_nil]; exact tsz_pos _
      | cons x _ => have := h x (List.mem_cons_self ..); simp [Term.vars] at this
    | param w =>
      cases xs with
      | nil => simp only [List.map_nil, List.sum_nil]; exact tsz_pos _
      | cons x _ => have := h x (List.mem_cons_self ..); simp [Term.vars] at this
  | app f us =>
    have := sum_vars_le τ us xs hn (fun x hx => Term.occ_app.1 (h x hx))
    rw [tsz_subst_app]; omega

/-- For a solved fact in canonical shape, `Σ |xᵢτ| < |tτ|`. -/
theorem side_sum_lt {f : DFact F} (hc : f.Canon) (hd : f.side.Distinct) (τ : Nat → Term F) :
    (f.side.map fun p => tsz (p.2.subst τ)).sum < tsz (f.t.subst τ) := by
  obtain ⟨h1, h2, h3⟩ := hc
  have hxs : (f.side.map fun p => p.2.maxVar).Nodup := by
    refine nodup_map_on (nodup_of_map hd) fun p hp q hq e => ?_
    obtain ⟨x, hx, _⟩ := h2 p hp
    obtain ⟨y, hy, _⟩ := h2 q hq
    rw [hx, hy] at e
    simp only [Term.maxVar] at e
    have h12 : p.2 = q.2 := by rw [hx, hy, e]
    exact Prod.ext (h3 p hp q hq h12) h12
  have := sum_vars_lt τ h1 hxs (fun x hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    obtain ⟨y, hy, hyt⟩ := h2 p hp
    rw [hy]; simpa [Term.maxVar] using hyt)
  have e : (f.side.map fun p => tsz (p.2.subst τ)) =
      ((f.side.map fun p => p.2.maxVar).map fun x => tsz (τ x)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro p hp
    obtain ⟨y, hy, _⟩ := h2 p hp
    simp [hy, Term.maxVar]
  rw [e]; exact this

/-! ### Terms, renamings, side conditions -/

theorem ground_not_var {t : Term F} (h : t.Ground) (x : Nat) : t ≠ .var x := by
  rintro rfl; obtain ⟨n, hn⟩ := h _ .here; cases hn

theorem ground_of_subst {t : Term F} {τ : Nat → Term F} (h : (t.subst τ).Ground) {x : Nat}
    (hx : t.vars x) : (τ x).Ground :=
  fun a ha => h a (Term.occ_bind.2 ⟨.var x, hx, by simpa using ha⟩)

theorem vars_ren_of {t : Term F} {π : Nat → Nat} {X : Nat} (h : t.vars X) :
    (t.subst (Term.ren π)).vars (π X) :=
  Term.occ_bind.2 ⟨.var X, h, by simp [Term.ren, Term.vars]⟩

theorem vars_subst_upd_of {u v : Term F} {W Y : Nat} (h : u.vars W) (hne : W ≠ Y) :
    (u.subst (Term.upd Term.idS Y v)).vars W :=
  Term.occ_bind.2 ⟨.var W, h, by simp [Term.upd, hne, Term.idS, Term.vars]⟩

theorem subst_ren (π : Nat → Nat) (σ : Nat → Term F) (t : Term F) :
    (t.subst (Term.ren π)).subst σ = t.subst fun x => σ (π x) := by
  rw [Term.subst_subst]; apply Term.subst_congr; intro x _; simp [Term.comp, Term.ren]

theorem Side.mem_rename_iff {Δ : Side F} {π : Nat → Nat} {p : Nat × Term F} :
    p ∈ Δ.rename π ↔ ∃ q ∈ Δ, p = (π q.1, q.2.subst (Term.ren π)) := by
  simp only [Side.rename, List.mem_map]
  constructor
  · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, rfl⟩

theorem Side.mem_subst_of {Δ : Side F} {σ : Nat → Term F} {q : Nat × Term F} (hq : q ∈ Δ) :
    (q.1, q.2.subst σ) ∈ Δ.subst σ :=
  List.mem_map.2 ⟨q, hq, rfl⟩

theorem Side.solved_rename' {Δ : Side F} (h : Δ.Solved) (π : Nat → Nat) :
    (Δ.rename π).Solved := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := Side.mem_rename_iff.1 hp
  obtain ⟨x, hx⟩ := h q hq
  exact ⟨π x, by simp [hx, Term.ren]⟩

theorem Side.key_fresh {pre post : Side F} {p : Nat × Term F} (h : (pre ++ p :: post).Distinct) :
    ∀ q ∈ pre ++ post, q.1 ≠ p.1 := by
  intro q hq e
  unfold Side.Distinct at h
  simp only [List.map_append, List.map_cons] at h
  have := List.nodup_append.1 h
  rcases List.mem_append.1 hq with hq | hq
  · exact this.2.2 _ (List.mem_map_of_mem hq) _ (List.mem_cons_self ..) e
  · exact (List.nodup_cons.1 this.2.1).1 (e ▸ List.mem_map_of_mem hq)

theorem mem_remove_or {pre post : Side F} {p q : Nat × Term F} (h : q ∈ pre ++ p :: post) :
    q = p ∨ q ∈ pre ++ post := by
  simp only [List.mem_append, List.mem_cons] at h ⊢
  rcases h with h | h | h <;> simp [h]

theorem DFact.vars_rename_of {f : DFact F} {π : Nat → Nat} {y : Nat} (h : f.Vars y) :
    (f.rename π).Vars (π y) := by
  rcases h with h | h | ⟨p, hp, h | h⟩
  · exact Or.inl (vars_ren_of h)
  · exact Or.inr (Or.inl (vars_ren_of h))
  · exact Or.inr (Or.inr ⟨_, Side.mem_rename_iff.2 ⟨p, hp, rfl⟩, Or.inl (by simp [h])⟩)
  · exact Or.inr (Or.inr ⟨_, Side.mem_rename_iff.2 ⟨p, hp, rfl⟩, Or.inr (vars_ren_of h)⟩)

theorem bijective_id : Bijective (id : Nat → Nat) := ⟨id, fun _ => rfl, fun _ => rfl⟩

theorem DFact.rename_id (f : DFact F) : f.rename id = f := by
  have h : ∀ t : Term F, t.subst (Term.ren id) = t := fun t => Term.subst_id t
  obtain ⟨R, t, side⟩ := f
  simp [DFact.rename, Side.rename, h]

theorem EFact.rename_id (e : EFact F) : e.rename id = e := by
  have h : ∀ t : Term F, t.subst (Term.ren id) = t := fun t => Term.subst_id t
  obtain ⟨U, V, side⟩ := e
  simp [EFact.rename, Side.rename, h]

theorem memRen_self {f : DFact F} {Fs : List (DFact F)} (h : f ∈ Fs) : MemRen f Fs :=
  ⟨f, h, id, bijective_id, (DFact.rename_id f).symm⟩

theorem not_solved {Δ : Side F} (hs : ¬ Δ.Solved) : ∃ p ∈ Δ, ∀ x, p.2 ≠ .var x :=
  Classical.byContradiction fun hne => hs fun p hp =>
    Classical.byContradiction fun hx => hne ⟨p, hp, fun x hx' => hx ⟨x, hx'⟩⟩

/-! ### Generation and `E ⊨` -/

theorem toSubst_of_not_key {Δ : Side F} {X : Nat} (h : ∀ p ∈ Δ, p.1 ≠ X) :
    Δ.toSubst X = .var X := by
  unfold Side.toSubst
  have : Δ.lookup X = none := by
    induction Δ with
    | nil => rfl
    | cons p Δ ih =>
      obtain ⟨Y, u⟩ := p
      have hne : X ≠ Y := fun e => h (Y, u) (by simp) e.symm
      have : (X == Y) = false := by simpa using hne
      simp only [List.lookup, this]
      exact ih fun q hq => h q (by simp [hq])
  rw [this]


theorem Gen.inv {Fs : List (DFact F)} {W t : Term F} (h : Gen Fs W t) (ht : ∀ x, t ≠ .var x) :
    ∃ f ∈ Fs, f.Solved ∧ ∃ σ ρ : Nat → Term F, W = f.R.subst ρ ∧ t = f.t.subst σ ∧
      (∃ gu : Nat → Term F, ∀ X, (∀ p ∈ f.side, p.1 ≠ X) → Gen Fs (ρ X) (gu X)) ∧
      (∀ p ∈ f.side, Gen Fs (ρ p.1) (p.2.subst σ)) := by
  cases h with
  | var x => exact absurd rfl (ht x)
  | fact f hf hs σ ρ gu hρ hgen => exact ⟨f, hf, hs, σ, ρ, rfl, rfl, ⟨gu, hρ⟩, hgen⟩

theorem Gen.inv_ground {Fs : List (DFact F)} {W t : Term F} (h : Gen Fs W t) (ht : t.Ground) :
    ∃ f ∈ Fs, f.Solved ∧ ∃ σ ρ : Nat → Term F, W = f.R.subst ρ ∧ t = f.t.subst σ ∧
      (∃ gu : Nat → Term F, ∀ X, (∀ p ∈ f.side, p.1 ≠ X) → Gen Fs (ρ X) (gu X)) ∧
      (∀ p ∈ f.side, Gen Fs (ρ p.1) (p.2.subst σ)) :=
  h.inv (ground_not_var ht)

theorem subst_not_var {u : Term F} (hu : ∀ y, u ≠ .var y) (σ : Nat → Term F) (y : Nat) :
    u.subst σ ≠ .var y := by
  cases u with
  | atom a =>
    cases a with
    | var z => exact absurd rfl (hu z)
    | name n => simp
    | param w => simp
  | app f ts => simp

theorem EqCons.app_args {E : List (EFact F)} (f : F) (g h : Term F → Term F) :
    ∀ (us pre : List (Term F)), (∀ u ∈ us, EqCons E (g u) (h u)) →
      EqCons E (.app f (pre ++ us.map g)) (.app f (pre ++ us.map h))
  | [], pre, _ => .refl _
  | u :: us, pre, hu => by
    have h1 : EqCons E (.app f (pre ++ g u :: us.map g)) (.app f (pre ++ h u :: us.map g)) := by
      have := EqCons.cong (Ctx.app f pre .hole (us.map g)) (hu u (List.mem_cons_self ..))
      simpa [Ctx.fill] using this
    have h2 := EqCons.app_args f g h us (pre ++ [h u])
      (fun v hv => hu v (List.mem_cons_of_mem _ hv))
    simp only [List.append_assoc, List.singleton_append] at h2
    simp only [List.map_cons]
    exact h1.trans h2

/-- `E ⊨` is a congruence: `E ⊨ Mρ ∼ Mρ'` when `E ⊨ Xρ ∼ Xρ'` for the variables of `M`. -/
theorem EqCons.subst_congr {E : List (EFact F)} {ρ ρ' : Nat → Term F} (M : Term F)
    (h : ∀ X, M.vars X → EqCons E (ρ X) (ρ' X)) : EqCons E (M.subst ρ) (M.subst ρ') := by
  induction M using Term.ind with
  | ha a =>
    cases a with
    | var x => simpa using h x (by simp [Term.vars])
    | name n => simp only [Term.subst_name]; exact .refl _
    | param w => simp only [Term.subst_param]; exact .refl _
  | happ f ts ih =>
    simp only [Term.subst_app]
    have := EqCons.app_args f (Term.subst ρ) (Term.subst ρ') ts []
      (fun u hu => ih u hu fun X hX => h X (Term.occ_app.2 ⟨u, hu, hX⟩))
    simpa using this

/-- In a well-formed knowledge base, a variable is only generated by itself. -/
theorem KB.WF.gen_var {kb : KB F} (hwf : kb.WF) {W : Term F} {y : Nat}
    (h : Gen kb.facts W (.var y)) : W = .var y := by
  have key : ∀ T, Gen kb.facts W T → T = .var y → W = .var y := by
    intro T h e
    cases h with
    | var => exact e
    | fact f hf hs σ ρ gu hρ hgen => exact absurd e (subst_not_var (hwf.canon f hf hs).1 σ y)
  exact key _ h rfl

/-! ### Lemma 3 -/

section

variable {R : RewriteSystem F} {ch : RecipeChoice F} {kb : KB F}

/-- Lemma 3, case of a solved equational fact. -/
theorem lemma3_solved (hwf : kb.WF) {e : EFact F} (he : EMemRen e kb.eqs) (hs : e.Solved)
    (σ ρ₀ : Nat → Term F) (hg : ∀ p ∈ e.side, Generated kb.facts (p.2.subst σ)) :
    ∃ ρ : Nat → Term F,
      (∀ X, (e.U.vars X ∨ e.V.vars X) → (∀ p ∈ e.side, p.1 ≠ X) → ρ X = ρ₀ X) ∧
      (∀ p ∈ e.side, Gen kb.facts (ρ p.1) (p.2.subst σ)) ∧
      EqCons kb.eqs (e.U.subst ρ) (e.V.subst ρ) := by
  obtain ⟨hde, hsep⟩ := EMemRen.wf hwf he
  obtain ⟨g, hg', π, hπ, rfl⟩ := he
  let TV : Nat → Prop := fun y => ∃ p ∈ (g.rename π).side, p.2 = .var y
  have hgen : ∀ y, TV y → Generated kb.facts (σ y) := by
    rintro y ⟨p, hp, hpy⟩
    have := hg p hp; rwa [hpy, Term.subst_var] at this
  let θ : Nat → Term F := fun y => if h : TV y then Classical.choose (hgen y h) else ρ₀ y
  let K : Nat → Prop := fun X => ∃ p ∈ (g.rename π).side, p.1 = X
  let ρ : Nat → Term F := fun X =>
    if K X then ((g.rename π).side.toSubst X).subst θ else ρ₀ X
  have hρkey : ∀ X x, (X, .var x) ∈ (g.rename π).side → ρ X = θ x := by
    intro X x h
    have hK : K X := ⟨_, h, rfl⟩
    show (if K X then _ else _) = _
    rw [ite_eq_left hK, lookup_of_mem hde h, Term.subst_var]
  have hθ : ∀ x, TV x → Gen kb.facts (θ x) (σ x) := by
    intro x h
    show Gen _ (if h : TV x then _ else _) _
    rw [dite_eq_left h]; exact Classical.choose_spec (hgen x h)
  have hθRV : ∀ X, (g.rename π).RV X → θ X = ρ₀ X := by
    intro X hX
    have : ¬ TV X := by
      rintro ⟨p, hp, hpX⟩
      exact hsep X hX ⟨p, hp, by rw [hpX]; simp [Term.vars]⟩
    show (if h : TV X then _ else _) = _
    rw [dite_eq_right this]
  refine ⟨ρ, fun X _ hX => ?_, fun p hp => ?_, ?_⟩
  · have : ¬ K X := by rintro ⟨p, hp, rfl⟩; exact hX p hp rfl
    show (if K X then _ else _) = _
    rw [ite_eq_right this]
  · obtain ⟨x, hx⟩ := hs p hp
    obtain ⟨X, u⟩ := p
    simp only at hx; subst hx
    show Gen _ (ρ X) ((Term.var x).subst σ)
    rw [hρkey X x hp, Term.subst_var]
    exact hθ x ⟨_, hp, rfl⟩
  · obtain ⟨π', hl, hr⟩ := hπ
    have hgs : g.Solved := Side.solved_rename hs
    have hgd : g.side.Distinct := hwf.distinctE g hg'
    have hinst := EqCons.inst g hg' hgs hgd (fun y => θ (π y))
    have key : ∀ M : Term F, (∀ X, M.vars X → (g.rename π).RV (π X)) →
        (M.subst (Term.ren π)).subst ρ = (M.subst g.side.toSubst).subst (fun y => θ (π y)) := by
      intro M hM
      rw [subst_ren, Term.subst_subst]
      apply Term.subst_congr
      intro X hX
      show ρ (π X) = (g.side.toSubst X).subst (fun y => θ (π y))
      by_cases hk : ∃ p ∈ g.side, p.1 = X
      · obtain ⟨p, hp, rfl⟩ := hk
        obtain ⟨x, hx⟩ := hgs p hp
        obtain ⟨X, u⟩ := p
        simp only at hx ⊢; subst hx
        rw [lookup_of_mem hgd hp, Term.subst_var]
        have hm : (π X, (Term.var x).subst (Term.ren π)) ∈ (g.rename π).side :=
          Side.mem_rename_iff.2 ⟨(X, .var x), hp, rfl⟩
        rw [Term.subst_var] at hm
        exact hρkey _ _ hm
      · have hk' : ∀ p ∈ g.side, p.1 ≠ X := fun p hp e => hk ⟨p, hp, e⟩
        rw [toSubst_of_not_key hk', Term.subst_var]
        have hnk : ¬ K (π X) := by
          rintro ⟨p, hp, hpX⟩
          obtain ⟨q, hq, rfl⟩ := Side.mem_rename_iff.1 hp
          have h1 : π q.1 = π X := hpX
          have := congrArg π' h1
          rw [hl, hl] at this
          exact hk ⟨q, hq, this⟩
        show (if K (π X) then _ else _) = _
        rw [ite_eq_right hnk]
        exact (hθRV _ (hM X hX)).symm
    have eU := key g.U (fun X hX => Or.inl (vars_ren_of hX))
    have eV := key g.V (fun X hX => Or.inr (Or.inl (vars_ren_of hX)))
    show EqCons _ ((g.U.subst (Term.ren π)).subst ρ) ((g.V.subst (Term.ren π)).subst ρ)
    rw [eU, eV]
    exact hinst

/-- **Lemma 3** (stronger form): for (a renaming of) an equational fact of a well-formed
saturated knowledge base and a substitution making its side conditions ground and
generated, there are recipes `ρ(Xᵢ)` generating `tᵢσ` with `E ⊨ Uρ ∼ Vρ`; moreover `ρ`
agrees with any given `ρ₀` on the other variables of `U, V`. -/
theorem lemma3_core {opt : Option (GroundChoice F)} (hwf : kb.WF) (hsat : Closed R ch opt kb)
    (hgch : OptOK opt) (n : Nat) :
    ∀ (e : EFact F), EMemRen e kb.eqs → ∀ (σ ρ₀ : Nat → Term F),
      (e.side.map fun p => tsz (p.2.subst σ)).sum ≤ n →
      (∀ p ∈ e.side, Generated kb.facts (p.2.subst σ)) →
      ∃ ρ : Nat → Term F,
        (∀ X, (e.U.vars X ∨ e.V.vars X) → (∀ p ∈ e.side, p.1 ≠ X) → ρ X = ρ₀ X) ∧
        (∀ p ∈ e.side, Gen kb.facts (ρ p.1) (p.2.subst σ)) ∧
        EqCons kb.eqs (e.U.subst ρ) (e.V.subst ρ) := by
  induction n with
  | zero =>
    intro e he σ ρ₀ hn hg
    by_cases hs : e.Solved
    · exact lemma3_solved hwf he hs σ ρ₀ hg
    · exfalso
      obtain ⟨p, hp, _⟩ := not_solved hs
      have := le_sum_of_mem' (g := fun p : Nat × Term F => tsz (p.2.subst σ)) hp
      have := tsz_pos (p.2.subst σ)
      omega
  | succ n ih =>
    intro e he σ ρ₀ hn hg
    by_cases hs : e.Solved
    · exact lemma3_solved hwf he hs σ ρ₀ hg
    obtain ⟨⟨Y, s⟩, hYs, hsv⟩ := not_solved hs
    simp only at hsv
    obtain ⟨pre, post, hside⟩ := List.append_of_mem hYs
    obtain ⟨hde, _⟩ := EMemRen.wf hwf he
    have hY : ∀ p ∈ pre ++ post, p.1 ≠ Y := by
      rw [hside] at hde; exact Side.key_fresh hde
    have heV : ∀ p ∈ e.side, ∀ y, p.2.vars y → y ≤ e.maxVar :=
      fun p hp y hy => EFact.le_maxVar (Or.inr (Or.inr ⟨p, hp, Or.inr hy⟩))
    have hmem : ∀ p ∈ pre ++ post, p ∈ e.side := fun p hp => hside ▸ mem_of_mem_remove hp
    by_cases hopt : ∃ gch, opt = some gch ∧ s.Ground
    · -- E-Solving′: the side condition is ground
      obtain ⟨gch, rfl, hsg⟩ := hopt
      have hsσ : s.subst σ = s := Term.subst_ground hsg σ
      have hN₀ : Gen kb.facts (gch kb.facts s) s :=
        hgch kb.facts s hsg (by have := hg _ hYs; rwa [hsσ] at this)
      obtain ⟨π, hπ, hfar⟩ := rename_apart (⟨gch kb.facts s, s, []⟩ : DFact F) e.maxVar
      obtain ⟨N, hNdef⟩ : ∃ N, N = (gch kb.facts s).subst (Term.ren π) := ⟨_, rfl⟩
      have hNfar : ∀ y, N.vars y → e.maxVar < y := fun y hy => hfar y (Or.inl (by
        show ((gch kb.facts s).subst (Term.ren π)).vars y
        rw [← hNdef]; exact hy))
      have hN : Gen kb.facts N s := by
        have := hN₀.subst (ρ := Term.ren π) (σ := Term.ren π) (fun y => .var (π y))
        rwa [Term.subst_ground hsg, ← hNdef] at this
      have hdisj : ∀ x, e.Vars x → ¬ N.vars x := fun x hx hx' => by
        have := EFact.le_maxVar hx; have := hNfar x hx'; omega
      have hstep : OptStep R ch (some gch) kb _ := OStep.ground (GStep.eSolving' e he pre post Y s
        hside hY hsg hN₀ π hπ (by rw [← hNdef]; exact hdisj))
      obtain ⟨g₂, hg₂, π₂, hπ₂, he₂⟩ := (hsat _ hstep).2 _ (List.mem_cons_self ..)
      rw [← hNdef] at he₂
      obtain ⟨e₂, he₂def⟩ : ∃ e₂ : EFact F, e₂ = ⟨e.U.subst (Term.upd Term.idS Y N),
          e.V.subst (Term.upd Term.idS Y N), pre ++ post⟩ := ⟨_, rfl⟩
      have hm₂ : EMemRen e₂ kb.eqs := by rw [he₂def]; exact ⟨g₂, hg₂, π₂, hπ₂, he₂⟩
      have hS₂ : e₂.side = pre ++ post := by rw [he₂def]
      have hU₂ : e₂.U = e.U.subst (Term.upd Term.idS Y N) := by rw [he₂def]
      have hV₂ : e₂.V = e.V.subst (Term.upd Term.idS Y N) := by rw [he₂def]
      have hlt : (e₂.side.map fun p => tsz (p.2.subst σ)).sum ≤ n := by
        have C : (e.side.map fun p => tsz (p.2.subst σ)).sum =
            ((pre ++ post).map fun p => tsz (p.2.subst σ)).sum + tsz (s.subst σ) := by
          rw [hside]
          simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
          omega
        have := tsz_pos (s.subst σ)
        rw [hS₂]; omega
      have hg₂ : ∀ p ∈ e₂.side, Generated kb.facts (p.2.subst σ) := by
        rw [hS₂]; exact fun p hp => hg p (hmem p hp)
      let ρ₀₂ : Nat → Term F := fun Z => if Z ≤ e.maxVar then ρ₀ Z else .var Z
      obtain ⟨ρ₂, hoff₂, hgs₂, heq₂⟩ := ih e₂ hm₂ σ ρ₀₂ hlt hg₂
      have hkey : ∀ Z, N.vars Z → ∀ p ∈ e₂.side, p.1 ≠ Z := by
        intro Z hZ p hp h
        rw [hS₂] at hp
        have := EFact.le_maxVar (e := e) (Or.inr (Or.inr ⟨p, hmem p hp, Or.inl h⟩))
        have := hNfar Z hZ; omega
      have hNfix : ∀ Z, N.vars Z → (e.U.vars Y ∨ e.V.vars Y) → ρ₂ Z = .var Z := by
        intro Z hZ hY'
        have occ : ∀ M : Term F, M.vars Y → (M.subst (Term.upd Term.idS Y N)).vars Z :=
          fun M hM => Term.occ_bind.2 ⟨.var Y, hM, by
            simp only [Term.substAtom_var, Term.upd_same]; exact hZ⟩
        have hZ2 : e₂.U.vars Z ∨ e₂.V.vars Z := by
          rw [hU₂, hV₂]
          rcases hY' with h | h
          · exact Or.inl (occ _ h)
          · exact Or.inr (occ _ h)
        rw [hoff₂ Z hZ2 (hkey Z hZ)]
        have := hNfar Z hZ
        show (if Z ≤ e.maxVar then _ else _) = _
        rw [ite_eq_right (by omega)]
      let ρ : Nat → Term F := fun W => if W = Y then N else ρ₂ W
      have hρY : ρ Y = N := ite_eq_left rfl
      have hρW : ∀ W, W ≠ Y → ρ W = ρ₂ W := fun W h => ite_eq_right h
      have hcong : ∀ M : Term F, (∀ W, M.vars W → (e.U.vars W ∨ e.V.vars W)) →
          (M.subst (Term.upd Term.idS Y N)).subst ρ₂ = M.subst ρ := by
        intro M hM
        rw [Term.subst_subst]
        apply Term.subst_congr
        intro W hW
        simp only [Term.comp]
        by_cases hWY : W = Y
        · subst hWY
          rw [Term.upd_same, hρY]
          conv => rhs; rw [← Term.subst_id N]
          apply Term.subst_congr
          intro Z hZ
          exact hNfix Z hZ (hM _ hW)
        · rw [Term.upd_other _ _ hWY, hρW W hWY]
          exact Term.subst_var _ _
      refine ⟨ρ, fun X hX hnk => ?_, fun p hp => ?_, ?_⟩
      · have hXY : X ≠ Y := fun h => hnk _ hYs h.symm
        rw [hρW X hXY]
        have hXe : X ≤ e.maxVar :=
          EFact.le_maxVar (by rcases hX with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
        have h₂ : e₂.U.vars X ∨ e₂.V.vars X := by
          rw [hU₂, hV₂]
          rcases hX with h | h
          · exact Or.inl (vars_subst_upd_of h hXY)
          · exact Or.inr (vars_subst_upd_of h hXY)
        rw [hoff₂ X h₂ (fun p hp => by rw [hS₂] at hp; exact hnk p (hmem p hp))]
        show (if X ≤ e.maxVar then _ else _) = _
        rw [ite_eq_left hXe]
      · rw [hside] at hp
        rcases mem_remove_or hp with rfl | hp'
        · show Gen kb.facts (ρ Y) (s.subst σ)
          rw [hρY, hsσ]; exact hN
        · rw [hρW p.1 (hY p hp')]
          exact hgs₂ p (by rw [hS₂]; exact hp')
      · rw [← hcong e.U (fun W h => Or.inl h), ← hcong e.V (fun W h => Or.inr h), ← hU₂, ← hV₂]
        exact heq₂
    have hng : ∀ gch, opt = some gch → ¬ s.Ground := fun gch h1 h2 => hopt ⟨gch, h1, h2⟩
    obtain ⟨W, hW⟩ : Generated kb.facts (s.subst σ) := hg _ hYs
    obtain ⟨f₁, hf₁, hs₁, τ, ρ₁, -, hsτ, -, hgen₁⟩ := hW.inv (subst_not_var hsv σ)
    have hc₁ := hwf.canon f₁ hf₁ hs₁
    have hd₁ := hwf.distinct f₁ hf₁
    obtain ⟨π₁, hπ₁, hfar⟩ := rename_apart f₁ e.maxVar
    obtain ⟨π₁', hl₁, hr₁⟩ := hπ₁
    have hfar' : ∀ y, f₁.Vars y → e.maxVar < π₁ y :=
      fun y hy => hfar _ (DFact.vars_rename_of hy)
    let θ : Nat → Term F := fun y => if y ≤ e.maxVar then σ y else τ (π₁' y)
    have hθe : ∀ u : Term F, (∀ y, u.vars y → y ≤ e.maxVar) → u.subst θ = u.subst σ := by
      intro u hu; apply Term.subst_congr; intro y hy
      show (if y ≤ e.maxVar then _ else _) = _
      rw [ite_eq_left (hu y hy)]
    have hθf : ∀ u : Term F, (∀ y, u.vars y → f₁.Vars y) →
        (u.subst (Term.ren π₁)).subst θ = u.subst τ := by
      intro u hu; rw [subst_ren]; apply Term.subst_congr; intro y hy
      have := hfar' y (hu y hy)
      show (if π₁ y ≤ e.maxVar then _ else _) = _
      rw [ite_eq_right (by omega), hl₁]
    have hunif : s.subst θ = (f₁.rename π₁).t.subst θ := by
      rw [hθe s (fun y hy => heV _ hYs y hy)]
      show _ = (f₁.t.subst (Term.ren π₁)).subst θ
      rw [hθf f₁.t (fun y hy => Or.inr (Or.inl hy))]
      exact hsτ
    obtain ⟨σm, hσm⟩ := exists_mgu ⟨θ, hunif⟩
    obtain ⟨σ', hσ'⟩ := hσm.2.1 θ hunif
    have hσθ : ∀ u : Term F, (u.subst σm).subst σ' = u.subst θ := by
      intro u; rw [Term.subst_subst]; apply Term.subst_congr; intro x _; exact (hσ' x).symm
    have hstep := OptStep.mkESolving (R := R) (ch := ch) (opt := opt) e (f₁.rename π₁) he
      ⟨f₁, hf₁, π₁, ⟨π₁', hl₁, hr₁⟩, rfl⟩ (Side.solved_rename' hs₁ π₁) pre post Y s hside hY
      hsv hng σm hσm (fun x hx hx' => by have := EFact.le_maxVar hx; have := hfar x hx'; omega)
    obtain ⟨g₂, hg₂, π₂, hπ₂, he₂⟩ := (hsat _ hstep).2 _ (List.mem_cons_self ..)
    obtain ⟨e₂, he₂def⟩ : ∃ e₂ : EFact F, e₂ =
        ⟨e.U.subst (Term.upd Term.idS Y (f₁.rename π₁).R),
          e.V.subst (Term.upd Term.idS Y (f₁.rename π₁).R),
          Side.subst σm (pre ++ post) ++ (f₁.rename π₁).side.subst σm⟩ := ⟨_, rfl⟩
    have hm₂ : EMemRen e₂ kb.eqs := by rw [he₂def]; exact ⟨g₂, hg₂, π₂, hπ₂, he₂⟩
    have hU₂ : e₂.U = e.U.subst (Term.upd Term.idS Y (f₁.rename π₁).R) := by rw [he₂def]
    have hV₂ : e₂.V = e.V.subst (Term.upd Term.idS Y (f₁.rename π₁).R) := by rw [he₂def]
    have hS₂ : e₂.side = Side.subst σm (pre ++ post) ++ (f₁.rename π₁).side.subst σm := by
      rw [he₂def]
    have hside₂ : ∀ p ∈ e₂.side, (∃ q ∈ pre ++ post, p = (q.1, q.2.subst σm)) ∨
        (∃ q ∈ f₁.side, p = (π₁ q.1, (q.2.subst (Term.ren π₁)).subst σm)) := by
      intro p hp
      rw [hS₂] at hp
      rcases side_mem_app hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · exact Or.inl ⟨q, hq, rfl⟩
      · obtain ⟨q₀, hq₀, rfl⟩ := Side.mem_rename_iff.1 hq
        exact Or.inr ⟨q₀, hq₀, rfl⟩
    have hval₁ : ∀ q ∈ pre ++ post, (q.2.subst σm).subst σ' = q.2.subst σ := fun q hq => by
      rw [hσθ]; exact hθe _ (heV q (hmem q hq))
    have hval₂ : ∀ q ∈ f₁.side,
        ((q.2.subst (Term.ren π₁)).subst σm).subst σ' = q.2.subst τ := fun q hq => by
      rw [hσθ]; exact hθf _ (fun y hy => Or.inr (Or.inr ⟨q, hq, Or.inr hy⟩))
    have hkey₁ : ∀ q ∈ pre ++ post, (q.1, q.2.subst σm) ∈ e₂.side := fun q hq => by
      rw [hS₂]; exact List.mem_append_left _ (Side.mem_subst_of hq)
    have hkey₂ : ∀ q ∈ f₁.side,
        (π₁ q.1, (q.2.subst (Term.ren π₁)).subst σm) ∈ e₂.side := fun q hq => by
      rw [hS₂]
      exact List.mem_append_right _ (Side.mem_subst_of (Side.mem_rename_iff.2 ⟨q, hq, rfl⟩))
    -- the measure decreases
    have hlt : (e₂.side.map fun p => tsz (p.2.subst σ')).sum ≤ n := by
      have h1 := side_sum_lt hc₁ hd₁ τ
      rw [← hsτ] at h1
      have A : ((Side.subst σm (pre ++ post)).map fun p => tsz (p.2.subst σ')).sum =
          ((pre ++ post).map fun p => tsz (p.2.subst σ)).sum := by
        simp only [Side.subst, List.map_map]
        exact sum_map_congr fun q hq => by
          show tsz ((q.2.subst σm).subst σ') = tsz (q.2.subst σ)
          rw [hval₁ q hq]
      have B : ((Side.subst σm (f₁.rename π₁).side).map fun p => tsz (p.2.subst σ')).sum =
          (f₁.side.map fun p => tsz (p.2.subst τ)).sum := by
        simp only [Side.subst, DFact.rename, Side.rename, List.map_map]
        exact sum_map_congr fun q hq => by
          show tsz (((q.2.subst (Term.ren π₁)).subst σm).subst σ') = tsz (q.2.subst τ)
          rw [hval₂ q hq]
      have C : (e.side.map fun p => tsz (p.2.subst σ)).sum =
          ((pre ++ post).map fun p => tsz (p.2.subst σ)).sum + tsz (s.subst σ) := by
        rw [hside]
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
        omega
      rw [hS₂, List.map_append, List.sum_append, A, B]
      omega
    have hg₂ : ∀ p ∈ e₂.side, Generated kb.facts (p.2.subst σ') := by
      intro p hp
      rcases hside₂ p hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · show Generated kb.facts ((q.2.subst σm).subst σ')
        rw [hval₁ q hq]; exact hg q (hmem q hq)
      · show Generated kb.facts (((q.2.subst (Term.ren π₁)).subst σm).subst σ')
        rw [hval₂ q hq]
        exact ⟨_, hgen₁ q hq⟩
    let ρ₀₂ : Nat → Term F := fun Z => if Z ≤ e.maxVar then ρ₀ Z else .var Z
    obtain ⟨ρ₂, hoff₂, hgs₂, heq₂⟩ := ih e₂ hm₂ σ' ρ₀₂ hlt hg₂
    let K₂ : Nat → Prop := fun Z => ∃ p ∈ e₂.side, p.1 = Z
    let ρ₂' : Nat → Term F := fun Z => if K₂ Z then ρ₂ Z else .var Z
    have hρ₂'gen : ∀ Z, ∃ u, Gen kb.facts (ρ₂' Z) u := by
      intro Z
      by_cases hZ : K₂ Z
      · have e1 : ρ₂' Z = ρ₂ Z := ite_eq_left hZ
        obtain ⟨p, hp, hpZ⟩ := hZ
        rw [e1, ← hpZ]; exact ⟨_, hgs₂ p hp⟩
      · have e1 : ρ₂' Z = .var Z := ite_eq_right hZ
        rw [e1]; exact ⟨_, .var Z⟩
    let ρ : Nat → Term F := fun W => if W = Y then (f₁.rename π₁).R.subst ρ₂' else ρ₂ W
    have hρY : ρ Y = (f₁.rename π₁).R.subst ρ₂' := ite_eq_left rfl
    have hρW : ∀ W, W ≠ Y → ρ W = ρ₂ W := fun W h => ite_eq_right h
    refine ⟨ρ, fun X hX hnk => ?_, fun p hp => ?_, ?_⟩
    · -- the other variables of `U, V`
      have hXY : X ≠ Y := fun h => hnk _ hYs h.symm
      rw [hρW X hXY]
      have hXe : X ≤ e.maxVar :=
        EFact.le_maxVar (by rcases hX with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
      have h₂ : e₂.U.vars X ∨ e₂.V.vars X := by
        rw [hU₂, hV₂]
        rcases hX with h | h
        · exact Or.inl (vars_subst_upd_of h hXY)
        · exact Or.inr (vars_subst_upd_of h hXY)
      have hnk₂ : ∀ p ∈ e₂.side, p.1 ≠ X := by
        intro p hp hpX
        rcases hside₂ p hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
        · exact hnk q (hmem q hq) hpX
        · have := hfar' q.1 (Or.inr (Or.inr ⟨q, hq, Or.inl rfl⟩))
          have : π₁ q.1 = X := hpX
          omega
      rw [hoff₂ X h₂ hnk₂]
      show (if X ≤ e.maxVar then _ else _) = _
      rw [ite_eq_left hXe]
    · -- side conditions
      rw [hside] at hp
      rcases mem_remove_or hp with rfl | hp'
      · show Gen kb.facts (ρ Y) (s.subst σ)
        rw [hρY]
        show Gen kb.facts ((f₁.R.subst (Term.ren π₁)).subst ρ₂') (s.subst σ)
        rw [subst_ren, hsτ]
        refine Gen.fact f₁ hf₁ hs₁ τ (fun X => ρ₂' (π₁ X))
          (fun X => Classical.choose (hρ₂'gen (π₁ X)))
          (fun X _ => Classical.choose_spec (hρ₂'gen (π₁ X))) (fun q hq => ?_)
        have hK : K₂ (π₁ q.1) := ⟨_, hkey₂ q hq, rfl⟩
        show Gen kb.facts (if K₂ (π₁ q.1) then _ else _) _
        rw [ite_eq_left hK, ← hval₂ q hq]
        exact hgs₂ _ (hkey₂ q hq)
      · rw [hρW p.1 (hY p hp')]
        have := hgs₂ _ (hkey₁ p hp')
        have e1 : (p.1, p.2.subst σm).2.subst σ' = p.2.subst σ := hval₁ p hp'
        rw [e1] at this
        exact this
    · -- the equation
      have hcong : ∀ M : Term F,
          (∀ Z, (M.subst (Term.upd Term.idS Y (f₁.rename π₁).R)).vars Z →
            e₂.U.vars Z ∨ e₂.V.vars Z) →
          (M.subst (Term.upd Term.idS Y (f₁.rename π₁).R)).subst ρ₂ = M.subst ρ := by
        intro M hM
        rw [Term.subst_subst]
        apply Term.subst_congr
        intro W hW
        simp only [Term.comp]
        by_cases hWY : W = Y
        · rw [hWY] at hW ⊢
          rw [Term.upd_same, hρY]
          apply Term.subst_congr
          intro Z hZ
          by_cases hK : K₂ Z
          · exact (ite_eq_left hK : ρ₂' Z = ρ₂ Z).symm
          · have h1 : ρ₂' Z = .var Z := ite_eq_right hK
            rw [h1]
            have hZM : (M.subst (Term.upd Term.idS Y (f₁.rename π₁).R)).vars Z :=
              Term.occ_bind.2 ⟨.var Y, hW, by simp only [Term.substAtom_var, Term.upd_same]; exact hZ⟩
            have hnk : ∀ p ∈ e₂.side, p.1 ≠ Z := fun p hp e => hK ⟨p, hp, e⟩
            rw [hoff₂ Z (hM Z hZM) hnk]
            have : e.maxVar < Z := hfar Z (Or.inl hZ)
            show (if Z ≤ e.maxVar then _ else _) = _
            rw [ite_eq_right (by omega)]
        · rw [Term.upd_other _ _ hWY, hρW W hWY]
          show (Term.var W).subst ρ₂ = _
          rw [Term.subst_var]
      rw [← hcong e.U (fun Z hZ => Or.inl (by rw [hU₂]; exact hZ)),
        ← hcong e.V (fun Z hZ => Or.inr (by rw [hV₂]; exact hZ))]
      rw [hU₂, hV₂] at heq₂
      exact heq₂

/-! ### Proposition 1 -/

/-- **Proposition 1** (completeness, equation), for well-formed saturated knowledge bases,
by induction on the size of `t`. -/
theorem prop1_core {opt : Option (GroundChoice F)} (hwf : kb.WF) (hsat : Closed R ch opt kb)
    (hgch : OptOK opt) (n : Nat) :
    ∀ (M N t : Term F), tsz t ≤ n → Gen kb.facts M t → Gen kb.facts N t →
      EqCons kb.eqs M N := by
  induction n with
  | zero => intro M N t hn; have := tsz_pos t; omega
  | succ n ih =>
    intro M N t hn hM hN
    by_cases ht : ∃ y, t = .var y
    · obtain ⟨y, rfl⟩ := ht
      rw [hwf.gen_var hM, hwf.gen_var hN]; exact .refl _
    have ht : ∀ y, t ≠ .var y := fun y h => ht ⟨y, h⟩
    obtain ⟨f₁, hf₁, hs₁, σ₁, ρ₁, rfl, ht₁, -, hgen₁⟩ := hM.inv ht
    obtain ⟨f₂, hf₂, hs₂, σ₂, ρ₂, rfl, ht₂, -, hgen₂⟩ := hN.inv ht
    have hc₁ := hwf.canon f₁ hf₁ hs₁
    have hc₂ := hwf.canon f₂ hf₂ hs₂
    obtain ⟨π, hπ, hfar⟩ := rename_apart f₂ f₁.maxVar
    obtain ⟨π', hl, hr⟩ := hπ
    have hfar' : ∀ y, f₂.Vars y → f₁.maxVar < π y :=
      fun y hy => hfar _ (DFact.vars_rename_of hy)
    let θ : Nat → Term F := fun y => if y ≤ f₁.maxVar then σ₁ y else σ₂ (π' y)
    have hθ₁ : ∀ u : Term F, (∀ y, u.vars y → f₁.Vars y) → u.subst θ = u.subst σ₁ := by
      intro u hu; apply Term.subst_congr; intro y hy
      show (if y ≤ f₁.maxVar then _ else _) = _
      rw [ite_eq_left (DFact.le_maxVar (hu y hy))]
    have hθ₂ : ∀ u : Term F, (∀ y, u.vars y → f₂.Vars y) →
        (u.subst (Term.ren π)).subst θ = u.subst σ₂ := by
      intro u hu; rw [subst_ren]; apply Term.subst_congr; intro y hy
      have := hfar' y (hu y hy)
      show (if π y ≤ f₁.maxVar then _ else _) = _
      rw [ite_eq_right (by omega), hl]
    have hunif : (f₂.rename π).t.subst θ = f₁.t.subst θ := by
      show (f₂.t.subst (Term.ren π)).subst θ = _
      rw [hθ₂ _ (fun y hy => Or.inr (Or.inl hy)), hθ₁ _ (fun y hy => Or.inr (Or.inl hy)),
        ← ht₁, ← ht₂]
    obtain ⟨σm, hσm⟩ := exists_mgu ⟨θ, hunif⟩
    obtain ⟨σ', hσ'⟩ := hσm.2.1 θ hunif
    have hσθ : ∀ u : Term F, (u.subst σm).subst σ' = u.subst θ := by
      intro u; rw [Term.subst_subst]; apply Term.subst_congr; intro x _; exact (hσ' x).symm
    have hstep := OptStep.mkUnifying (R := R) (ch := ch) (opt := opt) f₁ (f₂.rename π) (memRen_self hf₁)
      ⟨f₂, hf₂, π, ⟨π', hl, hr⟩, rfl⟩ hs₁ (Side.solved_rename' hs₂ π) σm hσm
      (fun x hx hx' => by have := DFact.le_maxVar hx; have := hfar x hx'; omega)
    obtain ⟨g₃, hg₃, π₃, hπ₃, he₃⟩ := (hsat _ hstep).2 _ (List.mem_cons_self ..)
    obtain ⟨e₃, he₃def⟩ : ∃ e₃ : EFact F, e₃ = ⟨f₁.R, (f₂.rename π).R,
        f₁.side.subst σm ++ (f₂.rename π).side.subst σm⟩ := ⟨_, rfl⟩
    have hm₃ : EMemRen e₃ kb.eqs := by rw [he₃def]; exact ⟨g₃, hg₃, π₃, hπ₃, he₃⟩
    have hS₃ : e₃.side = f₁.side.subst σm ++ (f₂.rename π).side.subst σm := by rw [he₃def]
    have hU₃ : e₃.U = f₁.R := by rw [he₃def]
    have hV₃ : e₃.V = (f₂.rename π).R := by rw [he₃def]
    have hval₁ : ∀ q ∈ f₁.side, (q.2.subst σm).subst σ' = q.2.subst σ₁ := fun q hq => by
      rw [hσθ]; exact hθ₁ _ (fun y hy => Or.inr (Or.inr ⟨q, hq, Or.inr hy⟩))
    have hval₂ : ∀ q ∈ f₂.side,
        ((q.2.subst (Term.ren π)).subst σm).subst σ' = q.2.subst σ₂ := fun q hq => by
      rw [hσθ]; exact hθ₂ _ (fun y hy => Or.inr (Or.inr ⟨q, hq, Or.inr hy⟩))
    have hmem₁ : ∀ q ∈ f₁.side, (q.1, q.2.subst σm) ∈ e₃.side := fun q hq => by
      rw [hS₃]; exact List.mem_append_left _ (Side.mem_subst_of hq)
    have hmem₂ : ∀ q ∈ f₂.side, (π q.1, (q.2.subst (Term.ren π)).subst σm) ∈ e₃.side :=
      fun q hq => by
        rw [hS₃]
        exact List.mem_append_right _ (Side.mem_subst_of (Side.mem_rename_iff.2 ⟨q, hq, rfl⟩))
    have hcl : ∀ p ∈ e₃.side, (∃ q ∈ f₁.side, p = (q.1, q.2.subst σm)) ∨
        (∃ q ∈ f₂.side, p = (π q.1, (q.2.subst (Term.ren π)).subst σm)) := by
      intro p hp
      rw [hS₃] at hp
      rcases side_mem_app hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · exact Or.inl ⟨q, hq, rfl⟩
      · obtain ⟨q₀, hq₀, rfl⟩ := Side.mem_rename_iff.1 hq
        exact Or.inr ⟨q₀, hq₀, rfl⟩
    -- the terms of the side conditions are strict subterms of `t`
    have hsmall : ∀ (f : DFact F) (σ : Nat → Term F), f.Canon → f.Solved → t = f.t.subst σ →
        ∀ q ∈ f.side, tsz (q.2.subst σ) < tsz t := by
      intro f σ hc hs hft q hq
      obtain ⟨x, hx, hxt⟩ := hc.2.1 q hq
      rw [hx, Term.subst_var]
      have := sum_vars_lt σ hc.1 (xs := [x]) (List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩)
        (fun y hy => by simp at hy; subst hy; exact hxt)
      rw [hft]; simpa using this
    let ρ₀ : Nat → Term F := fun X => if X ≤ f₁.maxVar then ρ₁ X else ρ₂ (π' X)
    have hg₃ : ∀ p ∈ e₃.side, Generated kb.facts (p.2.subst σ') := by
      intro p hp
      rcases hcl p hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · show Generated kb.facts ((q.2.subst σm).subst σ')
        rw [hval₁ q hq]; exact ⟨_, hgen₁ q hq⟩
      · show Generated kb.facts (((q.2.subst (Term.ren π)).subst σm).subst σ')
        rw [hval₂ q hq]; exact ⟨_, hgen₂ q hq⟩
    obtain ⟨ρ, hoff, hside, heq⟩ := lemma3_core hwf hsat hgch _ e₃ hm₃ σ' ρ₀ (Nat.le_refl _) hg₃
    rw [hU₃, hV₃] at heq hoff
    have hL : EqCons kb.eqs (f₁.R.subst ρ₁) (f₁.R.subst ρ) := by
      apply EqCons.subst_congr
      intro X hX
      by_cases hk : ∃ q ∈ f₁.side, q.1 = X
      · obtain ⟨q, hq, rfl⟩ := hk
        have h1 := hside _ (hmem₁ q hq)
        have h2 := hsmall f₁ σ₁ hc₁ hs₁ ht₁ q hq
        change Gen kb.facts (ρ q.1) ((q.2.subst σm).subst σ') at h1
        rw [hval₁ q hq] at h1
        exact ih _ _ _ (by omega) (hgen₁ q hq) h1
      · have hX' : X ≤ f₁.maxVar := DFact.le_maxVar (Or.inl hX)
        have hnk : ∀ p ∈ e₃.side, p.1 ≠ X := by
          intro p hp hpX
          rcases hcl p hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
          · exact hk ⟨q, hq, hpX⟩
          · have := hfar' q.1 (Or.inr (Or.inr ⟨q, hq, Or.inl rfl⟩))
            have : π q.1 = X := hpX
            omega
        rw [hoff X (Or.inl hX) hnk]
        show EqCons _ _ (if X ≤ f₁.maxVar then _ else _)
        rw [ite_eq_left hX']; exact .refl _
    have hR : EqCons kb.eqs (f₂.R.subst ρ₂) ((f₂.rename π).R.subst ρ) := by
      have e1 : f₂.R.subst ρ₂ = (f₂.rename π).R.subst (fun Z => ρ₂ (π' Z)) := by
        show _ = (f₂.R.subst (Term.ren π)).subst _
        rw [subst_ren]; simp only [hl]
      rw [e1]
      apply EqCons.subst_congr
      intro Z hZ
      obtain ⟨X, hX, rfl⟩ := vars_ren hZ
      show EqCons _ (ρ₂ (π' (π X))) _
      rw [hl]
      by_cases hk : ∃ q ∈ f₂.side, q.1 = X
      · obtain ⟨q, hq, rfl⟩ := hk
        have h1 := hside _ (hmem₂ q hq)
        have h2 := hsmall f₂ σ₂ hc₂ hs₂ ht₂ q hq
        change Gen kb.facts (ρ (π q.1)) (((q.2.subst (Term.ren π)).subst σm).subst σ') at h1
        rw [hval₂ q hq] at h1
        exact ih _ _ _ (by omega) (hgen₂ q hq) h1
      · have hX' := hfar' X (Or.inl hX)
        have hnk : ∀ p ∈ e₃.side, p.1 ≠ π X := by
          intro p hp hpX
          rcases hcl p hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
          · have := DFact.le_maxVar (f := f₁) (Or.inr (Or.inr ⟨q, hq, Or.inl rfl⟩))
            have : q.1 = π X := hpX
            omega
          · have h' : π q.1 = π X := hpX
            have := congrArg π' h'
            rw [hl, hl] at this
            exact hk ⟨q, hq, this⟩
        rw [hoff (π X) (Or.inr hZ) hnk]
        show EqCons _ _ (if π X ≤ f₁.maxVar then _ else _)
        rw [ite_eq_right (by omega), hl]; exact .refl _
    exact hL.trans (heq.trans hR.symm)

end

end CK
