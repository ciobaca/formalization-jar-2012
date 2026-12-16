import ComputingKnowledge.Procedure

/-!
# Existence of most general unifiers

Not in the paper (which takes unification for granted): if two terms are unifiable, they
have an idempotent most general unifier whose domain and range only involve their
variables (`IsMGU`).  The proof follows the Martelli–Montanari transformation rules on
lists of equations, by well-founded induction on (number of variables, size).
-/

namespace CK

variable {F : Type}

open Classical

/-! ### Unification problems -/

abbrev Problem (F : Type) := List (Term F × Term F)

def Unifies (θ : Nat → Term F) (E : Problem F) : Prop := ∀ p ∈ E, p.1.subst θ = p.2.subst θ

def EVars (E : Problem F) (x : Nat) : Prop := ∃ p ∈ E, p.1.vars x ∨ p.2.vars x

/-- `σ` is an idempotent most general unifier of `E` with domain and range in `var(E)`. -/
def MGUList (σ : Nat → Term F) (E : Problem F) : Prop :=
  Unifies σ E ∧
    (∀ θ, Unifies θ E → ∃ θ', ∀ x, θ x = (σ x).subst θ') ∧
    (∀ x, ¬ EVars E x → σ x = .var x) ∧
    (∀ x, EVars E x → ∀ y, (σ x).vars y → EVars E y) ∧
    (∀ x, (σ x).subst σ = σ x)

theorem MGUList.transfer {σ : Nat → Term F} {E E' : Problem F} (h : MGUList σ E')
    (hu : ∀ θ, Unifies θ E ↔ Unifies θ E') (hv : ∀ y, EVars E' y → EVars E y) : MGUList σ E := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨(hu σ).2 h1, fun θ hθ => h2 θ ((hu θ).1 hθ), fun x hx => h3 x (fun h => hx (hv x h)),
    fun x hx y hy => ?_, h5⟩
  by_cases hx' : EVars E' x
  · exact hv y (h4 x hx' y hy)
  · rw [h3 x hx'] at hy
    simp [Term.vars] at hy; subst hy; exact hx

/-! ### Measures -/

/-- Size counting variables as well. -/
def tsz : Term F → Nat
  | .atom _ => 1
  | .app _ ts => 1 + (ts.map tsz).sum

theorem tsz_app (f : F) (ts : List (Term F)) : tsz (.app f ts) = 1 + (ts.map tsz).sum := by
  simp [tsz]

theorem le_sum_map {l : List (Term F)} {u : Term F} (h : u ∈ l) : tsz u ≤ (l.map tsz).sum := by
  induction l with
  | nil => simp at h
  | cons v l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem tsz_lt_app {f : F} {ts : List (Term F)} {u : Term F} (h : u ∈ ts) :
    tsz u < tsz (.app f ts) := by
  have := le_sum_map h; rw [tsz_app]; omega

/-- The occurs check: a variable is strictly smaller than a term in which it occurs. -/
theorem occurs_lt {x : Nat} {t : Term F} (hx : t.vars x) (ht : t ≠ .var x) (θ : Nat → Term F) :
    tsz (θ x) < tsz (t.subst θ) := by
  induction t using Term.ind with
  | ha a =>
    simp [Term.vars] at hx; subst hx; exact absurd rfl ht
  | happ f ts ih =>
    simp only [Term.vars, Term.occ_app] at hx
    obtain ⟨u, hu, hxu⟩ := hx
    rw [Term.subst_app]
    have hlt : tsz (u.subst θ) < tsz (.app f (ts.map (Term.subst θ))) :=
      tsz_lt_app (List.mem_map_of_mem hu)
    by_cases hux : u = .var x
    · subst hux; simpa using hlt
    · exact Nat.lt_trans (ih u hu hxu hux) hlt

def eqSize (E : Problem F) : Nat := (E.map fun p => tsz p.1 + tsz p.2).sum

noncomputable def count (N : Nat) (E : Problem F) : Nat := (List.range N).countP fun y => decide (EVars E y)

theorem countP_le_of {l : List Nat} {p q : Nat → Bool} (h : ∀ a ∈ l, q a → p a) :
    l.countP q ≤ l.countP p := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons]
    have := ih fun b hb => h b (by simp [hb])
    have ha := h a (by simp)
    split <;> split <;> simp_all <;> omega

theorem countP_lt_of {l : List Nat} {p q : Nat → Bool} (h : ∀ a ∈ l, q a → p a)
    (hlt : ∃ a ∈ l, p a ∧ ¬ q a) : l.countP q < l.countP p := by
  induction l with
  | nil => simp at hlt
  | cons a l ih =>
    simp only [List.countP_cons]
    have hle := countP_le_of (l := l) fun b hb => h b (by simp [hb])
    obtain ⟨b, hb, hpb, hqb⟩ := hlt
    rcases List.mem_cons.1 hb with rfl | hb
    · simp [hpb, hqb]; omega
    · have := ih (fun c hc => h c (by simp [hc])) ⟨b, hb, hpb, hqb⟩
      have ha := h a (by simp)
      split <;> split <;> simp_all <;> omega

theorem count_le {N : Nat} {E E' : Problem F} (h : ∀ y, EVars E' y → EVars E y) :
    count N E' ≤ count N E :=
  countP_le_of fun a _ ha => by simpa using h a (by simpa using ha)

theorem count_lt {N : Nat} {E E' : Problem F} (h : ∀ y, EVars E' y → EVars E y) {x : Nat}
    (hx : EVars E x) (hx' : ¬ EVars E' x) (hN : x < N) : count N E' < count N E :=
  countP_lt_of (fun a _ ha => by simpa using h a (by simpa using ha))
    ⟨x, List.mem_range.2 hN, by simpa using hx, by simpa using hx'⟩

theorem lex_of {a a' b b' : Nat} (ha : a' ≤ a) (hb : b' < b) :
    Prod.Lex (· < ·) (· < ·) (a', b') (a, b) := by
  rcases Nat.lt_or_eq_of_le ha with h | rfl
  · exact .left _ _ h
  · exact .right _ hb

/-! ### Elimination of a variable -/

theorem vars_subst_upd {x : Nat} {t u : Term F} {z : Nat}
    (h : (u.subst (Term.upd Term.idS x t)).vars z) : (u.vars z ∧ z ≠ x) ∨ t.vars z := by
  obtain ⟨b, hb, hz⟩ := Term.occ_bind.1 h
  cases b with
  | var y =>
    by_cases hy : y = x
    · subst hy; right; simpa [Term.vars] using hz
    · simp [Term.upd, hy, Term.idS] at hz; subst hz; exact Or.inl ⟨hb, hy⟩
  | name n => simp at hz
  | param w => simp at hz

theorem subst_upd_of_not_vars {x : Nat} {t u : Term F} (h : ¬ u.vars x) :
    u.subst (Term.upd Term.idS x t) = u := by
  conv => rhs; rw [← Term.subst_id u]
  apply Term.subst_congr
  intro y hy
  have : y ≠ x := by rintro rfl; exact h hy
  simp [Term.upd, this]

/-- One step of variable elimination: `(x, t) :: E` with `x ∉ var(t)`. -/
theorem mgu_elim {x : Nat} {t : Term F} {E : Problem F} (hxt : ¬ t.vars x)
    {σ' : Nat → Term F}
    (hσ' : MGUList σ' (E.map fun p => (p.1.subst (Term.upd Term.idS x t),
      p.2.subst (Term.upd Term.idS x t)))) :
    MGUList (Term.comp (Term.upd Term.idS x t) σ') ((.var x, t) :: E) := by
  let σ₀ : Nat → Term F := Term.upd Term.idS x t
  let E' : Problem F := E.map fun p => (p.1.subst σ₀, p.2.subst σ₀)
  obtain ⟨h1, h2, h3, h4, h5⟩ := hσ'
  have hσ₀t : t.subst σ₀ = t := subst_upd_of_not_vars hxt
  -- variables of `E'`
  have hvE' : ∀ z, EVars E' z → EVars ((.var x, t) :: E) z ∧ z ≠ x := by
    rintro z ⟨p, hp, hz⟩
    simp only [E', List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    have hzx : ∀ u : Term F, (u.subst σ₀).vars z → z ≠ x := by
      intro u hu
      rcases vars_subst_upd hu with ⟨_, h⟩ | h
      · exact h
      · rintro rfl; exact hxt h
    have hmem : ∀ u : Term F, (u.subst σ₀).vars z → u.vars z ∨ t.vars z := fun u hu =>
      (vars_subst_upd hu).imp (fun h => h.1) id
    rcases hz with hz | hz
    · refine ⟨?_, hzx _ hz⟩
      rcases hmem _ hz with h | h
      · exact ⟨q, List.mem_cons_of_mem _ hq, Or.inl h⟩
      · exact ⟨_, List.mem_cons_self .., Or.inr h⟩
    · refine ⟨?_, hzx _ hz⟩
      rcases hmem _ hz with h | h
      · exact ⟨q, List.mem_cons_of_mem _ hq, Or.inr h⟩
      · exact ⟨_, List.mem_cons_self .., Or.inr h⟩
  -- every unifier `θ` of the problem satisfies `θ = σ₀ ; θ`
  have hθ : ∀ θ : Nat → Term F, θ x = t.subst θ → Term.comp σ₀ θ = θ := by
    intro θ hθx
    funext y
    by_cases hy : y = x
    · subst hy; simp [Term.comp, σ₀, hθx]
    · simp [Term.comp, σ₀, Term.upd, hy, Term.idS]
  have hσx : ∀ y, y ≠ x → ¬ (σ' y).vars x := by
    intro y hyx hy
    by_cases hey : EVars E' y
    · exact (hvE' x (h4 y hey x hy)).2 rfl
    · rw [h3 y hey] at hy; simp [Term.vars] at hy; exact hyx hy.symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- unifier
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp only [Term.subst_var, Term.comp, σ₀, Term.upd_same]
      rw [← Term.subst_subst, hσ₀t]
    · rw [← Term.subst_subst, ← Term.subst_subst]
      exact h1 _ (List.mem_map_of_mem hp)
  · -- most general
    intro θ hθu
    have hθx : θ x = t.subst θ := by simpa using hθu _ (List.mem_cons_self ..)
    have hθE' : Unifies θ E' := by
      intro p hp
      simp only [E', List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      simp only [Term.subst_subst, hθ θ hθx]
      exact hθu q (List.mem_cons_of_mem _ hq)
    obtain ⟨θ', hθ'⟩ := h2 θ hθE'
    have hc : Term.comp σ' θ' = θ := funext fun y => (hθ' y).symm
    refine ⟨θ', fun y => ?_⟩
    have := congrFun (hθ θ hθx) y
    simp only [Term.comp] at this ⊢
    rw [Term.subst_subst, hc, this]
  · -- domain
    intro y hy
    have hyx : y ≠ x := by rintro rfl; exact hy ⟨_, List.mem_cons_self .., Or.inl (by
      simp [Term.vars])⟩
    have : ¬ EVars E' y := fun h => hy (hvE' y h).1
    simp [Term.comp, σ₀, Term.upd, hyx, Term.idS, h3 y this]
  · -- range
    intro y hy z hz
    simp only [Term.comp] at hz
    obtain ⟨b, hb, hzb⟩ := Term.occ_bind.1 hz
    cases b with
    | name n => simp at hzb
    | param w => simp at hzb
    | var w =>
      simp only [Term.substAtom_var] at hzb
      have hw : EVars ((.var x, t) :: E) w := by
        by_cases hyx : y = x
        · subst hyx
          simp only [σ₀, Term.upd_same] at hb
          exact ⟨_, List.mem_cons_self .., Or.inr hb⟩
        · simp [σ₀, Term.upd, hyx, Term.idS] at hb; subst hb; exact hy
      by_cases hew : EVars E' w
      · exact (hvE' z (h4 w hew z hzb)).1
      · rw [h3 w hew] at hzb; simp [Term.vars] at hzb; subst hzb; exact hw
  · -- idempotent
    intro y
    simp only [Term.comp]
    rw [Term.subst_subst]
    apply Term.subst_congr
    intro w hw
    have hwx : w ≠ x := by
      intro e
      rw [e] at hw
      by_cases hyx : y = x
      · rw [hyx, Term.upd_same] at hw; exact hxt hw
      · rw [Term.upd_other _ _ hyx] at hw
        simp [Term.idS, Term.vars] at hw; exact hyx hw.symm
    simp only [Term.comp]
    rw [← Term.subst_subst, subst_upd_of_not_vars (hσx w hwx), h5]

/-! ### Auxiliary lemmas for the main recursion -/

theorem tsz_pos (t : Term F) : 0 < tsz t := by
  cases t <;> simp [tsz] <;> omega

theorem eqSize_cons (s t : Term F) (E : Problem F) :
    eqSize ((s, t) :: E) = tsz s + tsz t + eqSize E := by simp [eqSize]

theorem eqSize_append (E E' : Problem F) : eqSize (E ++ E') = eqSize E + eqSize E' := by
  simp [eqSize, List.sum_append]

theorem eqSize_zip : ∀ (ss ts : List (Term F)), ss.length = ts.length →
    eqSize (ss.zip ts) = (ss.map tsz).sum + (ts.map tsz).sum
  | [], [], _ => by simp [eqSize]
  | s :: ss, t :: ts, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have := eqSize_zip ss ts h
    simp only [List.zip_cons_cons, eqSize_cons, List.map_cons, List.sum_cons] at this ⊢
    omega
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem map_eq_iff_zip (θ : Nat → Term F) : ∀ (ss ts : List (Term F)), ss.length = ts.length →
    (ss.map (Term.subst θ) = ts.map (Term.subst θ) ↔ Unifies θ (ss.zip ts))
  | [], [], _ => by simp [Unifies]
  | s :: ss, t :: ts, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.map_cons, List.cons.injEq, List.zip_cons_cons, map_eq_iff_zip θ ss ts h]
    simp [Unifies]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem unifies_cons {θ : Nat → Term F} {s t : Term F} {E : Problem F} :
    Unifies θ ((s, t) :: E) ↔ s.subst θ = t.subst θ ∧ Unifies θ E := by
  simp [Unifies]

theorem evars_cons {s t : Term F} {E : Problem F} {x : Nat} :
    EVars ((s, t) :: E) x ↔ s.vars x ∨ t.vars x ∨ EVars E x := by
  simp [EVars, or_assoc]

theorem subst_nonvar_atom {a : Atom} (ha : ∀ x, a ≠ .var x) (θ : Nat → Term F) :
    (Term.atom a : Term F).subst θ = .atom a := by
  cases a with
  | var x => exact absurd rfl (ha x)
  | _ => simp

/-- The problem obtained by eliminating `x ↦ t`. -/
def elimProblem (x : Nat) (t : Term F) (E : Problem F) : Problem F :=
  E.map fun p => (p.1.subst (Term.upd Term.idS x t), p.2.subst (Term.upd Term.idS x t))

theorem elim_evars {x : Nat} {t : Term F} {E : Problem F} (hxt : ¬ t.vars x) :
    ∀ z, EVars (elimProblem x t E) z → EVars ((.var x, t) :: E) z ∧ z ≠ x := by
  rintro z ⟨p, hp, hz⟩
  simp only [elimProblem, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  have aux : ∀ u : Term F, (u.subst (Term.upd Term.idS x t)).vars z →
      (u.vars z ∨ t.vars z) ∧ z ≠ x := by
    intro u hu
    rcases vars_subst_upd hu with ⟨h1, h2⟩ | h
    · exact ⟨Or.inl h1, h2⟩
    · exact ⟨Or.inr h, by rintro rfl; exact hxt h⟩
  rcases hz with hz | hz <;> obtain ⟨h | h, hzx⟩ := aux _ hz <;> refine ⟨?_, hzx⟩
  · exact ⟨q, List.mem_cons_of_mem _ hq, Or.inl h⟩
  · exact ⟨_, List.mem_cons_self .., Or.inr h⟩
  · exact ⟨q, List.mem_cons_of_mem _ hq, Or.inr h⟩
  · exact ⟨_, List.mem_cons_self .., Or.inr h⟩

theorem elim_unifies {x : Nat} {t : Term F} {E : Problem F} {θ : Nat → Term F}
    (h : Unifies θ ((.var x, t) :: E)) : Unifies θ (elimProblem x t E) := by
  have hθx : θ x = t.subst θ := by simpa using h _ (List.mem_cons_self ..)
  have hc : Term.comp (Term.upd Term.idS x t) θ = θ := by
    funext y
    by_cases hy : y = x
    · subst hy; simp [Term.comp, hθx]
    · simp [Term.comp, Term.upd, hy, Term.idS]
  intro p hp
  simp only [elimProblem, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  simp only [Term.subst_subst, hc]
  exact h q (List.mem_cons_of_mem _ hq)

/-! ### The main recursion -/

theorem mgu_exists_aux (N : Nat) (E : Problem F) (hN : ∀ x, EVars E x → x < N)
    (hu : ∃ θ, Unifies θ E) : ∃ σ, MGUList σ E := by
  induction E using (invImage (fun E : Problem F => (count N E, eqSize E))
    Prod.instWellFoundedRelation).wf.induction with
  | h E IH =>
  have ih : ∀ E', Prod.Lex (· < ·) (· < ·) (count N E', eqSize E') (count N E, eqSize E) →
      (∀ x, EVars E' x → x < N) → (∃ θ, Unifies θ E') → ∃ σ, MGUList σ E' :=
    fun E' h => IH E' h
  clear IH
  match E with
  | [] =>
    refine ⟨Term.idS, fun _ h => by simp at h, fun θ _ => ⟨θ, fun x => by simp [Term.idS]⟩,
      fun _ _ => rfl, fun x hx => ?_, fun x => by simp [Term.idS]⟩
    obtain ⟨_, h, _⟩ := hx; simp at h
  | (s, t) :: E =>
    by_cases hst : s = t
    · -- delete
      subst hst
      have hv : ∀ y, EVars E y → EVars ((s, s) :: E) y := fun y h => evars_cons.2 (Or.inr (Or.inr h))
      have hdec : Prod.Lex (· < ·) (· < ·) (count N E, eqSize E)
          (count N ((s, s) :: E), eqSize ((s, s) :: E)) :=
        lex_of (count_le hv) (by rw [eqSize_cons]; have := tsz_pos s; omega)
      obtain ⟨θ, hθ⟩ := hu
      obtain ⟨σ, hσ⟩ := ih E hdec (fun x hx => hN x (hv x hx))
        ⟨θ, (unifies_cons.1 hθ).2⟩
      exact ⟨σ, hσ.transfer (fun θ => ⟨fun h => (unifies_cons.1 h).2,
        fun h => unifies_cons.2 ⟨rfl, h⟩⟩) hv⟩
    by_cases hsv : ∃ x, s = .var x
    · obtain ⟨x, rfl⟩ := hsv
      obtain ⟨θ, hθ⟩ := hu
      by_cases hx : t.vars x
      · exfalso
        have h1 := (unifies_cons.1 hθ).1
        have := occurs_lt hx (Ne.symm hst) θ
        rw [Term.subst_var] at h1
        rw [h1] at this; omega
      · have hv := elim_evars (E := E) hx
        have hdec : Prod.Lex (· < ·) (· < ·) (count N (elimProblem x t E), eqSize (elimProblem x t E))
            (count N ((.var x, t) :: E), eqSize ((.var x, t) :: E)) :=
          .left _ _ (count_lt (fun y h => (hv y h).1) (evars_cons.2 (Or.inl (by simp [Term.vars])))
            (fun h => (hv x h).2 rfl) (hN x (evars_cons.2 (Or.inl (by simp [Term.vars])))))
        obtain ⟨σ', hσ'⟩ := ih (elimProblem x t E) hdec
          (fun y hy => hN y (hv y hy).1) ⟨θ, elim_unifies hθ⟩
        exact ⟨_, mgu_elim hx hσ'⟩
    by_cases htv : ∃ x, t = .var x
    · obtain ⟨x, rfl⟩ := htv
      obtain ⟨θ, hθ⟩ := hu
      have hsym : ∀ θ : Nat → Term F, Unifies θ ((s, .var x) :: E) ↔ Unifies θ ((.var x, s) :: E) :=
        fun θ => by simp only [unifies_cons]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, h2⟩
      have hvsym : ∀ y, EVars ((.var x, s) :: E) y → EVars ((s, .var x) :: E) y := by
        intro y h; simp only [evars_cons] at h ⊢; rcases h with h | h | h <;> simp [h]
      by_cases hx : s.vars x
      · exfalso
        have h1 := (unifies_cons.1 hθ).1
        have := occurs_lt hx hst θ
        rw [Term.subst_var] at h1
        rw [← h1] at this; omega
      · have hv := elim_evars (E := E) hx
        have hdec : Prod.Lex (· < ·) (· < ·) (count N (elimProblem x s E), eqSize (elimProblem x s E))
            (count N ((s, .var x) :: E), eqSize ((s, .var x) :: E)) :=
          .left _ _ (count_lt (fun y h => hvsym y (hv y h).1)
            (evars_cons.2 (Or.inr (Or.inl (by simp [Term.vars]))))
            (fun h => (hv x h).2 rfl) (hN x (evars_cons.2 (Or.inr (Or.inl (by simp [Term.vars]))))))
        obtain ⟨σ', hσ'⟩ := ih (elimProblem x s E) hdec
          (fun y hy => hN y (hvsym y (hv y hy).1)) ⟨θ, elim_unifies ((hsym θ).1 hθ)⟩
        exact ⟨_, (mgu_elim hx hσ').transfer hsym hvsym⟩
    -- both sides are not variables
    obtain ⟨θ, hθ⟩ := hu
    have h1 := (unifies_cons.1 hθ).1
    have hsv' : ∀ a x, s = .atom a → a ≠ .var x := by
      rintro a x rfl rfl; exact hsv ⟨x, rfl⟩
    have htv' : ∀ a x, t = .atom a → a ≠ .var x := by
      rintro a x rfl rfl; exact htv ⟨x, rfl⟩
    cases s with
    | atom a =>
      exfalso
      rw [subst_nonvar_atom (hsv' a · rfl)] at h1
      cases t with
      | atom b => rw [subst_nonvar_atom (htv' b · rfl)] at h1; exact hst h1
      | app g ts => simp at h1
    | app f ss =>
      cases t with
      | atom b => exfalso; rw [subst_nonvar_atom (htv' b · rfl)] at h1; simp at h1
      | app g ts =>
        simp only [Term.subst_app, Term.app.injEq] at h1
        obtain ⟨rfl, hmap⟩ := h1
        have hlen : ss.length = ts.length := by
          have := congrArg List.length hmap; simpa using this
        let E'' : Problem F := ss.zip ts ++ E
        have hu'' : ∀ θ : Nat → Term F, Unifies θ ((.app f ss, .app f ts) :: E) ↔ Unifies θ E'' := by
          intro θ
          simp only [unifies_cons, Term.subst_app, Term.app.injEq, true_and,
            map_eq_iff_zip θ ss ts hlen, E'']
          simp [Unifies, or_imp, forall_and]
        have hv : ∀ y, EVars E'' y → EVars ((.app f ss, .app f ts) :: E) y := by
          rintro y ⟨p, hp, hy⟩
          simp only [E'', List.mem_append] at hp
          rcases hp with hp | hp
          · have hp1 := List.of_mem_zip hp
            refine evars_cons.2 ?_
            rcases hy with hy | hy
            · exact Or.inl (Term.Occ.arg hp1.1 hy)
            · exact Or.inr (Or.inl (Term.Occ.arg hp1.2 hy))
          · exact evars_cons.2 (Or.inr (Or.inr ⟨p, hp, hy⟩))
        have hdec : Prod.Lex (· < ·) (· < ·) (count N E'', eqSize E'')
            (count N ((.app f ss, .app f ts) :: E), eqSize ((.app f ss, .app f ts) :: E)) := by
          apply lex_of (count_le hv)
          simp only [E'', eqSize_append, eqSize_zip ss ts hlen, eqSize_cons, tsz_app]
          omega
        obtain ⟨σ, hσ⟩ := ih E'' hdec (fun y hy => hN y (hv y hy))
          ⟨θ, (hu'' θ).1 hθ⟩
        exact ⟨σ, hσ.transfer hu'' hv⟩

/-- **Existence of most general unifiers**: unifiable terms have an `IsMGU`. -/
theorem exists_mgu {s t : Term F} (h : ∃ θ : Nat → Term F, s.subst θ = t.subst θ) :
    ∃ σ, IsMGU σ s t := by
  have hev : ∀ x, EVars [(s, t)] x ↔ s.vars x ∨ t.vars x := by simp [EVars]
  obtain ⟨σ, h1, h2, h3, h4, h5⟩ := mgu_exists_aux (max s.maxVar t.maxVar + 1) [(s, t)]
    (fun x hx => by
      rcases (hev x).1 hx with hx | hx
      · have := Term.le_maxVar hx; omega
      · have := Term.le_maxVar hx; omega)
    (by obtain ⟨θ, hθ⟩ := h; exact ⟨θ, by simpa [Unifies] using hθ⟩)
  refine ⟨σ, by simpa [Unifies] using h1, fun θ hθ => h2 θ (by simpa [Unifies] using hθ),
    fun x hs ht => h3 x (fun h => by rcases (hev x).1 h with h | h <;> contradiction),
    fun x hx y hy => (hev y).1 (h4 x ((hev x).2 hx) y hy), h5⟩

end CK

/-! ### Renaming facts apart -/

namespace CK

variable {F : Type}

/-- The involution swapping `[0, N)` and `[N, 2N)`. -/
def shiftPerm (N : Nat) (x : Nat) : Nat :=
  if x < N then x + N else if x < 2 * N then x - N else x

theorem shiftPerm_bijective (N : Nat) : Bijective (shiftPerm N) :=
  ⟨shiftPerm N, fun x => by unfold shiftPerm; repeat (first | omega | split),
    fun x => by unfold shiftPerm; repeat (first | omega | split)⟩

theorem vars_ren {π : Nat → Nat} {t : Term F} {z : Nat} (h : (t.subst (Term.ren π)).vars z) :
    ∃ y, t.vars y ∧ z = π y := by
  obtain ⟨b, hb, hz⟩ := Term.occ_bind.1 h
  cases b with
  | var y => simp [Term.ren] at hz; exact ⟨y, hb, hz⟩
  | name n => simp at hz
  | param w => simp at hz

def sideMaxVar (Δ : Side F) : Nat := Δ.foldr (fun p m => max (max p.1 p.2.maxVar) m) 0

theorem le_sideMaxVar {Δ : Side F} {x : Nat} (h : ∃ p ∈ Δ, p.1 = x ∨ p.2.vars x) :
    x ≤ sideMaxVar Δ := by
  induction Δ with
  | nil => simp at h
  | cons q Δ ih =>
    obtain ⟨p, hp, hx⟩ := h
    simp only [sideMaxVar, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 hp with rfl | hp
    · rcases hx with rfl | hx
      · omega
      · have := Term.le_maxVar hx; omega
    · have := ih ⟨p, hp, hx⟩; omega

def DFact.maxVar (f : DFact F) : Nat := max (max f.R.maxVar f.t.maxVar) (sideMaxVar f.side)
def EFact.maxVar (e : EFact F) : Nat := max (max e.U.maxVar e.V.maxVar) (sideMaxVar e.side)

theorem DFact.le_maxVar {f : DFact F} {x : Nat} (h : f.Vars x) : x ≤ f.maxVar := by
  unfold DFact.maxVar
  rcases h with h | h | h
  · have := Term.le_maxVar h; omega
  · have := Term.le_maxVar h; omega
  · have := le_sideMaxVar h; omega

theorem EFact.le_maxVar {e : EFact F} {x : Nat} (h : e.Vars x) : x ≤ e.maxVar := by
  unfold EFact.maxVar
  rcases h with h | h | h
  · have := Term.le_maxVar h; omega
  · have := Term.le_maxVar h; omega
  · have := le_sideMaxVar h; omega

theorem DFact.vars_rename {f : DFact F} {π : Nat → Nat} {z : Nat} (h : (f.rename π).Vars z) :
    ∃ y, f.Vars y ∧ z = π y := by
  rcases h with h | h | ⟨p, hp, hz⟩
  · obtain ⟨y, hy, rfl⟩ := vars_ren h; exact ⟨y, Or.inl hy, rfl⟩
  · obtain ⟨y, hy, rfl⟩ := vars_ren h; exact ⟨y, Or.inr (Or.inl hy), rfl⟩
  · simp only [DFact.rename, Side.rename, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    rcases hz with hz | hz
    · exact ⟨q.1, Or.inr (Or.inr ⟨q, hq, Or.inl rfl⟩), hz.symm⟩
    · obtain ⟨y, hy, rfl⟩ := vars_ren hz; exact ⟨y, Or.inr (Or.inr ⟨q, hq, Or.inr hy⟩), rfl⟩

/-- Renaming a deduction fact apart from a given bound. -/
theorem rename_apart (g : DFact F) (B : Nat) :
    ∃ π, Bijective π ∧ ∀ z, (g.rename π).Vars z → B < z := by
  let N := max B g.maxVar + 1
  refine ⟨shiftPerm N, shiftPerm_bijective N, fun z hz => ?_⟩
  obtain ⟨y, hy, rfl⟩ := DFact.vars_rename hz
  have := DFact.le_maxVar hy
  unfold shiftPerm; split <;> omega

end CK
