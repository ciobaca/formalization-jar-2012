import ComputingKnowledge.Termination

/-!
# Section 5.2.1 — Subterm convergent theories

The saturation terminates for subterm convergent theories (Lemma 10, Appendix B.1), by
Proposition 3 with

* `Q(ϕ)`: the projections `[t | ∅]` for `t ∈ st_{R_E}(ϕ)` and `[f(x₁, …, xₖ) | x₁, …, xₖ]`;
* `m_f(f) = (#var(t₁, …, tₙ), Σ |tᵢ|)` (and the same for `m_e`), ordered lexicographically.

As in the paper, the rewrite system is over the signature: its right-hand sides use the
function symbols of `sig` with their arities (in the paper, `F` is the signature).

The key invariant (the "type 3" facts of the paper) says that the term `t` of an unsolved
deduction fact is a subterm of a public context `D[t₁, …, tₖ, u₁, …, uₙ]` whose holes are filled
with its side terms `tᵢ` and with terms `uⱼ` of facts `[uⱼ | ∅]` of the knowledge base.
-/

namespace CK

variable {F : Type}

open Classical

/-! ### Subterms -/

/-- `u ⊴ t`. -/
def Sub (u t : Term F) : Prop := ∃ C : Ctx F, t = C.fill u

theorem Sub.refl (t : Term F) : Sub t t := ⟨.hole, rfl⟩

theorem Sub.trans {u v w : Term F} (h1 : Sub u v) (h2 : Sub v w) : Sub u w := by
  obtain ⟨D, rfl⟩ := h1
  obtain ⟨C, rfl⟩ := h2
  exact ⟨C.comp D, (Ctx.comp_fill C D u).symm⟩

theorem Sub.arg {f : F} {ts : List (Term F)} {u : Term F} (h : u ∈ ts) : Sub u (.app f ts) := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem h
  exact ⟨.app f pre .hole post, rfl⟩

theorem Sub.subst {u t : Term F} (h : Sub u t) (σ : Nat → Term F) :
    Sub (u.subst σ) (t.subst σ) := by
  obtain ⟨C, rfl⟩ := h
  exact ⟨C.subst σ, Ctx.subst_fill σ C u⟩

theorem Sub.cases {v : Term F} {f : F} {ts : List (Term F)} (h : Sub v (.app f ts)) :
    v = .app f ts ∨ ∃ t ∈ ts, Sub v t := by
  obtain ⟨C, hC⟩ := h
  cases C with
  | hole => exact Or.inl hC.symm
  | app g pre C post =>
    simp only [Ctx.fill, Term.app.injEq] at hC
    obtain ⟨rfl, rfl⟩ := hC
    exact Or.inr ⟨C.fill v, by simp, C, rfl⟩

theorem Sub.atom {v : Term F} {a : Atom} (h : Sub v (.atom a)) : v = .atom a := by
  obtain ⟨C, hC⟩ := h
  cases C with
  | hole => exact hC.symm
  | app => simp [Ctx.fill] at hC

theorem Sub.occ {u t : Term F} (h : Sub u t) {a : Atom} (ha : Term.Occ a u) : Term.Occ a t := by
  obtain ⟨C, rfl⟩ := h
  exact Ctx.fill_occ ha

theorem Term.Ground.sub {u t : Term F} (h : t.Ground) (hs : Sub u t) : u.Ground :=
  fun a ha => h a (hs.occ ha)

theorem Ctx.subst_id (C : Ctx F) : C.subst Term.idS = C := by
  induction C with
  | hole => rfl
  | app f pre C post ih =>
    simp only [Ctx.subst, Ctx.bind] at ih ⊢
    rw [ih]
    simp only [Ctx.app.injEq, true_and]
    refine ⟨?_, ?_⟩
    · conv => rhs; rw [← List.map_id pre]
      exact List.map_congr_left fun t _ => Term.subst_id t
    · conv => rhs; rw [← List.map_id post]
      exact List.map_congr_left fun t _ => Term.subst_id t

theorem Ctx.subst_ground {C : Ctx F} {u : Term F} (h : (C.fill u).Ground) (σ : Nat → Term F) :
    C.subst σ = C := by
  rw [Ctx.subst_congr (τ := Term.idS) (u := u) fun z hz => ?_, Ctx.subst_id]
  obtain ⟨n, hn⟩ := h _ hz; cases hn

/-! ### Terms built by a public context -/

/-- `Built sig T v`: `v = D[u₁, …, uₙ]` for a public context `D` (function symbols of `sig`
with their arities) and terms `uᵢ` satisfying `T`. -/
inductive Built (sig : Signature F) (T : Term F → Prop) : Term F → Prop
  | base {t : Term F} : T t → Built sig T t
  | app (f : F) (ts : List (Term F)) : f ∈ sig.syms → ts.length = sig.ar f →
      (∀ t ∈ ts, Built sig T t) → Built sig T (.app f ts)

theorem Built.mono {sig : Signature F} {T T' : Term F → Prop} (h : ∀ t, T t → T' t) {v : Term F}
    (hv : Built sig T v) : Built sig T' v := by
  induction hv with
  | base ht => exact .base (h _ ht)
  | app f ts hf hl _ ih => exact .app f ts hf hl ih

/-- Substituting the leaves of a built term by built terms. -/
theorem Built.subst {sig : Signature F} {T T' : Term F → Prop} {σ : Nat → Term F}
    (h : ∀ t, T t → Built sig T' (t.subst σ)) {v : Term F} (hv : Built sig T v) :
    Built sig T' (v.subst σ) := by
  induction hv with
  | base ht => exact h _ ht
  | app f ts hf hl _ ih =>
    rw [Term.subst_app]
    exact .app f _ hf (by simpa using hl) fun t ht => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht; exact ih u hu

/-- A subterm of a built term is built, or a subterm of a leaf. -/
theorem Built.sub {sig : Signature F} {T : Term F → Prop} {v w : Term F} (hw : Built sig T w)
    (h : Sub v w) : Built sig T v ∨ ∃ τ, T τ ∧ Sub v τ := by
  induction hw with
  | base ht => exact Or.inr ⟨_, ht, h⟩
  | app f ts hf hl hts ih =>
    rcases h.cases with rfl | ⟨t, ht, hs⟩
    · exact Or.inl (.app f ts hf hl hts)
    · exact ih t ht hs

/-- A term over the signature without atoms is built from anything. -/
theorem Built.of_over {sig : Signature F} {T : Term F → Prop} {r : Term F} (h : sig.Over r)
    (hr : ∀ a, ¬ Term.Occ a r) : Built sig T r := by
  induction h with
  | atom a => exact absurd .here (hr a)
  | app f ts hf hl _ ih => exact .app f ts hf hl fun t ht => ih t ht fun a ha => hr a (.arg ht ha)

/-! ### Extended subterms -/

theorem ExtSubterm.sub {R : RewriteSystem F} {t v u : Term F} (h : ExtSubterm R t v)
    (hs : Sub u v) : ExtSubterm R t u := by
  obtain ⟨C, rfl⟩ := hs
  induction C with
  | hole => exact h
  | app f pre C post ih => exact ih (.arg h (by simp))

theorem Step.ground {R : RewriteSystem F} {u v : Term F} (h : Step R u v) (hu : u.Ground) :
    v.Ground := fun a ha => hu a (h.occ ha)

theorem ExtSubterm.ground {R : RewriteSystem F} {t v : Term F} (h : ExtSubterm R t v)
    (ht : t.Ground) : v.Ground := by
  induction h with
  | self => exact ht
  | arg _ hu ih => exact ih.sub (Sub.arg hu)
  | step _ hs ih => exact hs.ground ih

theorem subst_agree {σ τ : Nat → Term F} {l : Term F} (h : l.subst σ = l.subst τ) :
    ∀ x, l.vars x → σ x = τ x := by
  induction l using Term.ind with
  | ha a =>
    intro x hx
    simp only [Term.vars, Term.occ_atom] at hx; subst hx
    simpa using h
  | happ f ts ih =>
    intro x hx
    simp only [Term.vars, Term.occ_app] at hx
    obtain ⟨u, hu, hx⟩ := hx
    simp only [Term.subst_app, Term.app.injEq, true_and] at h
    exact ih u hu (List.map_inj_left.1 h u hu) x hx

/-- A term has finitely many one-step reducts. -/
theorem reducts_finite (R : RewriteSystem F) (t : Term F) :
    ∃ L : List (Term F), ∀ u, Step R t u → u ∈ L := by
  let res : Ctx F × Term F → Rule F → List (Term F) := fun cu lr =>
    if h : ∃ σ, cu.2 = lr.1.subst σ then [cu.1.fill (lr.2.subst (Classical.choose h))] else []
  refine ⟨(decomps t).flatMap fun cu => R.rules.flatMap (res cu), fun u hu => ?_⟩
  cases hu with
  | mk C l r σ hlr =>
    simp only [List.mem_flatMap]
    refine ⟨(C, l.subst σ), mem_decomps rfl, (l, r), hlr, ?_⟩
    have hex : ∃ σ', l.subst σ = l.subst σ' := ⟨σ, rfl⟩
    simp only [res, hex, dite_true, List.mem_singleton]
    have := subst_agree (Classical.choose_spec hex)
    rw [Term.subst_congr fun x hx => this x (R.varsRhs _ hlr x hx)]

/-- With a terminating rewrite system, a term has finitely many reducts. -/
theorem reach_finite {R : RewriteSystem F} (hterm : Terminating R) (t : Term F) :
    ∃ L : List (Term F), ∀ u, Star (Step R) t u → u ∈ L := by
  induction t using hterm.induction with
  | _ t ih =>
    obtain ⟨L, hL⟩ := reducts_finite R t
    let G : Term F → List (Term F) := fun u =>
      if h : Step R t u then Classical.choose (ih u h) else []
    refine ⟨t :: L.flatMap G, fun u hu => ?_⟩
    obtain rfl | ⟨v, h1, h2⟩ := star_head hu
    · exact List.mem_cons_self ..
    · refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨v, hL v h1, ?_⟩)
      simp only [G, h1, dite_true]
      exact Classical.choose_spec (ih v h1) u h2
where
  star_head {a b : Term F} (h : Star (Step R) a b) : a = b ∨ ∃ c, Step R a c ∧ Star (Step R) c b := by
    induction h with
    | refl => exact Or.inl rfl
    | tail _ hs ih =>
      rcases ih with rfl | ⟨c, h1, h2⟩
      · exact Or.inr ⟨_, hs, .refl _⟩
      · exact Or.inr ⟨c, h1, .tail h2 hs⟩

/-- A term has finitely many subterms. -/
theorem subterms_finite (t : Term F) : ∃ L : List (Term F), ∀ u, Sub u t → u ∈ L := by
  obtain ⟨L, hL⟩ := decomp_finite t
  exact ⟨L.map Prod.snd, fun u ⟨C, hC⟩ => List.mem_map.2 ⟨(C, u), hL C u hC, rfl⟩⟩

theorem ExtSubterm.reach {R : RewriteSystem F} {t v : Term F} (h : ExtSubterm R t v) :
    ∃ u, Star (Step R) t u ∧ Sub v u := by
  induction h with
  | self => exact ⟨_, .refl _, .refl _⟩
  | arg _ hu ih =>
    obtain ⟨u, h1, h2⟩ := ih
    exact ⟨u, h1, (Sub.arg hu).trans h2⟩
  | step _ hs ih =>
    obtain ⟨u, h1, C, rfl⟩ := ih
    exact ⟨_, .tail h1 (hs.fill C), C, rfl⟩

/-- A term has finitely many extended subterms. -/
theorem extSubterm_finite {R : RewriteSystem F} (hterm : Terminating R) (t : Term F) :
    ∃ L : List (Term F), ∀ v, ExtSubterm R t v → v ∈ L := by
  obtain ⟨L, hL⟩ := reach_finite hterm t
  let G : Term F → List (Term F) := fun u => Classical.choose (subterms_finite u)
  refine ⟨L.flatMap G, fun v hv => ?_⟩
  obtain ⟨u, h1, h2⟩ := hv.reach
  exact List.mem_flatMap.2 ⟨u, hL u h1, Classical.choose_spec (subterms_finite u) v h2⟩

theorem extSubtermFrame_finite {R : RewriteSystem F} (hterm : Terminating R) (ϕ : Frame F) :
    ∃ L : List (Term F), ∀ v, ExtSubtermFrame R ϕ v → v ∈ L := by
  let G : Term F → List (Term F) := fun t => Classical.choose (extSubterm_finite hterm t)
  refine ⟨ϕ.dom.flatMap fun w => G (ϕ.sub w), fun v ⟨w, hw, hv⟩ => ?_⟩
  exact List.mem_flatMap.2 ⟨w, hw, Classical.choose_spec (extSubterm_finite hterm _) v hv⟩

/-! ### The measure `(#var(t₁, …, tₙ), Σ |tᵢ|)` -/

/-- Removing duplicates. -/
def dedup : List Nat → List Nat
  | [] => []
  | x :: l => if x ∈ l then dedup l else x :: dedup l

theorem mem_dedup {x : Nat} : ∀ {l : List Nat}, x ∈ dedup l ↔ x ∈ l
  | [] => by simp [dedup]
  | y :: l => by
    by_cases hy : y ∈ l
    · simp only [dedup, hy, if_true, mem_dedup, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | h) <;> assumption
    · simp [dedup, hy, mem_dedup]

theorem nodup_dedup : ∀ (l : List Nat), (dedup l).Nodup
  | [] => by simp [dedup]
  | y :: l => by
    by_cases hy : y ∈ l
    · simp only [dedup, hy, if_true]; exact nodup_dedup l
    · simp only [dedup, hy, if_false]
      exact List.nodup_cons.2 ⟨fun h => hy (mem_dedup.1 h), nodup_dedup l⟩

/-- The number of distinct variables of a list of terms. -/
def varCount (L : List (Term F)) : Nat := (dedup (listVarList L)).length

theorem varCount_le {L L' : List (Term F)} (h : ∀ x, listVars L x → listVars L' x) :
    varCount L ≤ varCount L' :=
  List.Nodup.length_le_of_subset (nodup_dedup _) fun x hx => by
    rw [mem_dedup, mem_listVarList] at hx ⊢; exact h x hx

theorem varCount_lt {L L' : List (Term F)} (h : ∀ x, listVars L x → listVars L' x) {y : Nat}
    (hy : listVars L' y) (hny : ¬ listVars L y) : varCount L < varCount L' := by
  have hm : y ∈ dedup (listVarList L') := by rw [mem_dedup, mem_listVarList]; exact hy
  have := List.Nodup.length_le_of_subset (l₂ := (dedup (listVarList L')).erase y)
    (nodup_dedup (listVarList L)) fun x hx => by
      rw [mem_dedup, mem_listVarList] at hx
      have hxy : x ≠ y := fun e => hny (e ▸ hx)
      exact (List.mem_erase_of_ne hxy).2 (by rw [mem_dedup, mem_listVarList]; exact h x hx)
  rw [List.length_erase_of_mem hm] at this
  have := List.length_pos_of_mem hm
  unfold varCount; omega

theorem varCount_congr {L L' : List (Term F)} (h : ∀ x, listVars L x ↔ listVars L' x) :
    varCount L = varCount L' :=
  Nat.le_antisymm (varCount_le fun x hx => (h x).1 hx) (varCount_le fun x hx => (h x).2 hx)

theorem varCount_ren {π : Nat → Nat} (hπ : Bijective π) (L : List (Term F)) :
    varCount (L.map (Term.subst (Term.ren π))) = varCount L := by
  have hmem : ∀ x, x ∈ (dedup (listVarList L)).map π ↔
      x ∈ dedup (listVarList (L.map (Term.subst (Term.ren π)))) := by
    intro x
    simp only [List.mem_map, mem_dedup, mem_listVarList]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact listVars_ren_of hy
    · intro hx; obtain ⟨y, hy, rfl⟩ := listVars_ren hx; exact ⟨y, hy, rfl⟩
  have hnd : ((dedup (listVarList L)).map π).Nodup :=
    nodup_map_of_inj (fun _ _ h => hπ.injective h) (nodup_dedup _)
  have h1 := List.Nodup.length_le_of_subset hnd fun x hx => (hmem x).1 hx
  have h2 := List.Nodup.length_le_of_subset (nodup_dedup _) fun x hx => (hmem x).2 hx
  unfold varCount; rw [List.length_map] at h1 h2; omega

theorem Term.size_ren (π : Nat → Nat) (t : Term F) : (t.subst (Term.ren π)).size = t.size := by
  induction t using Term.ind with
  | ha a => cases a <;> simp [Term.ren, Term.size]
  | happ f ts ih =>
    simp only [Term.subst_app, Term.size, List.map_map]
    congr 2
    exact List.map_congr_left fun t ht => ih t ht

/-- The total size of a list of terms. -/
def sizeSum (L : List (Term F)) : Nat := (L.map Term.size).sum

theorem sizeSum_ren (π : Nat → Nat) (L : List (Term F)) :
    sizeSum (L.map (Term.subst (Term.ren π))) = sizeSum L := by
  simp only [sizeSum, List.map_map]
  congr 1
  exact List.map_congr_left fun t _ => Term.size_ren π t

/-- `m(t₁, …, tₙ) = (#var(t₁, …, tₙ), Σ |tᵢ|)`. -/
def termMeasure (L : List (Term F)) : Nat × Nat := (varCount L, sizeSum L)

/-- The measure `m_f(f) = (#var(t₁, …, tₙ), Σ |tᵢ|)` of Section 5.2, for side conditions
`X₁ ▷ t₁, …, Xₙ ▷ tₙ`. -/
def sideMeasure (Δ : Side F) : Nat × Nat := termMeasure (Δ.map Prod.snd)

/-- Lexicographic order on pairs of naturals. -/
def LexLt (a b : Nat × Nat) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

theorem lexLt_wf : WellFounded LexLt := by
  constructor
  intro ⟨a, b⟩
  induction a using Nat.strongRecOn generalizing b with
  | _ a iha =>
    induction b using Nat.strongRecOn with
    | _ b ihb =>
      constructor
      rintro ⟨a', b'⟩ (h | ⟨h1, h2⟩)
      · exact iha a' h b'
      · simp only at h1 h2; subst h1; exact ihb b' h2

theorem sideMeasure_rename {π : Nat → Nat} (hπ : Bijective π) (Δ : Side F) :
    sideMeasure (Δ.rename π) = sideMeasure Δ := by
  have : (Δ.rename π).map Prod.snd = (Δ.map Prod.snd).map (Term.subst (Term.ren π)) := by
    simp [Side.rename]
  simp only [sideMeasure, termMeasure, this, varCount_ren hπ, sizeSum_ren]

theorem Term.size_pos {u : Term F} (hu : ∀ x, u ≠ .var x) : 0 < u.size := by
  cases u with
  | atom a => cases a with
    | var x => exact absurd rfl (hu x)
    | _ => simp [Term.size]
  | app f ts => simp only [Term.size]; omega

theorem IsMGU.symm {σ : Nat → Term F} {s t : Term F} (h : IsMGU σ s t) : IsMGU σ t s :=
  ⟨h.1.symm, fun θ hθ => h.2.1 θ hθ.symm, fun x h1 h2 => h.2.2.1 x h2 h1,
    fun x hx y hy => (h.2.2.2.1 x hx.symm y hy).symm, h.2.2.2.2⟩

theorem sideMeasure_split (pre post : Side F) (X : Nat) (u : Term F) :
    sideMeasure (pre ++ (X, u) :: post) =
      (varCount (u :: (pre ++ post).map Prod.snd), u.size + sizeSum ((pre ++ post).map Prod.snd)) := by
  simp only [sideMeasure, termMeasure, Prod.mk.injEq]
  constructor
  · exact varCount_congr fun x => by simp [listVars, or_left_comm]
  · simp [sizeSum, List.sum_append]; omega

theorem listVars_cons {u : Term F} {L : List (Term F)} {x : Nat} :
    listVars (u :: L) x ↔ u.vars x ∨ listVars L x := by simp [listVars]

/-- Solving `X ▷ u` with a ground fact `[v | ∅]` decreases the measure. -/
theorem measure_type1 {pre post : Side F} {X : Nat} {u v : Term F} {σ : Nat → Term F}
    (hv : v.Ground) (hσ : IsMGU σ v u) (hu : ∀ x, u ≠ .var x) :
    LexLt (sideMeasure (Side.subst σ (pre ++ post))) (sideMeasure (pre ++ (X, u) :: post)) := by
  rw [sideMeasure_split]
  obtain ⟨P, hP⟩ : ∃ P, P = (pre ++ post).map Prod.snd := ⟨_, rfl⟩
  rw [← hP]
  have hvars : ∀ z, ¬ v.vars z := fun z hz => by obtain ⟨n, hn⟩ := hv _ hz; cases hn
  have hfix : ∀ y, ¬ u.vars y → σ y = .var y := fun y hy => hσ.2.2.1 y (hvars y) hy
  have hgr : ∀ y, u.vars y → ∀ z, ¬ (σ y).vars z := by
    intro y hy z hz
    have : (u.subst σ).vars z := Term.occ_bind.2 ⟨_, hy, hz⟩
    rw [← hσ.1, Term.subst_ground hv] at this
    exact hvars z this
  have hS : (Side.subst σ (pre ++ post)).map Prod.snd = P.map (Term.subst σ) := by
    simp only [Side.subst, hP, List.map_map]; rfl
  have hsub : ∀ x, listVars (P.map (Term.subst σ)) x → listVars P x ∧ ¬ u.vars x := by
    intro x hx
    obtain ⟨t, ht, hx⟩ := hx
    obtain ⟨t, htP, rfl⟩ := List.mem_map.1 ht
    obtain ⟨b, hb, hxb⟩ := Term.occ_bind.1 hx
    cases b with
    | name n => simp [Term.vars] at hxb
    | param w => simp [Term.vars] at hxb
    | var y =>
      by_cases hy : u.vars y
      · exact absurd hxb (hgr y hy x)
      · simp only [Term.substAtom_var, hfix y hy, Term.vars, Term.occ_atom, Atom.var.injEq] at hxb
        subst hxb; exact ⟨⟨t, htP, hb⟩, hy⟩
  simp only [sideMeasure, termMeasure, hS]
  by_cases hex : ∃ y, u.vars y
  · obtain ⟨y, hy⟩ := hex
    left
    exact varCount_lt (fun x hx => listVars_cons.2 (Or.inr (hsub x hx).1))
      (listVars_cons.2 (Or.inl hy)) fun h => (hsub y h).2 hy
  · simp only [not_exists] at hex
    have hPσ : P.map (Term.subst σ) = P := by
      conv => rhs; rw [← List.map_id P]
      exact List.map_congr_left fun t _ =>
        (Term.subst_congr (τ := Term.idS) fun y _ => hfix y (hex y)).trans (Term.subst_id t)
    right
    rw [hPσ]
    refine ⟨varCount_congr fun x => ?_, ?_⟩
    · rw [listVars_cons]; exact ⟨Or.inr, fun h => h.resolve_left (hex x)⟩
    · have := Term.size_pos hu; simp only; omega

theorem zip_unify {θ : Nat → Term F} : ∀ (ys : List Nat) (ss : List (Term F)),
    (ys.map Term.var).map (Term.subst θ) = ss.map (Term.subst θ) →
      ∀ p ∈ ys.zip ss, θ p.1 = p.2.subst θ
  | [], _, _ => by simp
  | _ :: _, [], h => by simp at h
  | y :: ys, s :: ss, h => by
    simp only [List.map_cons, List.cons.injEq, Term.subst_var] at h
    intro p hp
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact h.1
    · exact zip_unify ys ss h.2 p hp

theorem Side.toSubst_cons_ne {y z : Nat} {s : Term F} {Δ : Side F} (h : z ≠ y) :
    Side.toSubst ((y, s) :: Δ) z = Side.toSubst Δ z := by
  have : (z == y) = false := by simpa using h
  simp [Side.toSubst, List.lookup, this]

theorem toSubst_zip : ∀ (ys : List Nat) (ss : List (Term F)), ys.Nodup → ys.length = ss.length →
    (ys.map Term.var).map (Term.subst (Side.toSubst (ys.zip ss))) = ss
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | y :: ys, s :: ss, hnd, hl => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.zip_cons_cons, Term.subst_var, List.cons.injEq]
    refine ⟨by simp [Side.toSubst, List.lookup], ?_⟩
    conv => rhs; rw [← toSubst_zip ys ss hnd.2 (by simpa using hl)]
    refine List.map_congr_left fun t ht => ?_
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ht
    simp only [Term.subst_var]
    exact Side.toSubst_cons_ne fun (e : z = y) => hnd.1 (by rw [← e]; exact hz)

theorem exists_zip : ∀ {ys : List Nat} {ss : List (Term F)} {x : Nat}, x ∈ ys →
    ys.length = ss.length → ∃ s, (x, s) ∈ ys.zip ss
  | [], _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | y :: ys, s :: ss, x, hx, hl => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨s, by simp⟩
    · obtain ⟨s', hs'⟩ := exists_zip (ss := ss) hx (by simpa using hl)
      exact ⟨s', by simp [hs']⟩

/-- Solving `X ▷ u` with a fact `[f(y₁, …, yₖ) | y₁, …, yₖ]` decreases the measure. -/
theorem measure_type2 {pre post : Side F} {X : Nat} {u : Term F} {σ : Nat → Term F} {g : F}
    {ys : List Nat} (hnd : ys.Nodup)
    (hdisj : ∀ y ∈ ys, ¬ listVars (u :: (pre ++ post).map Prod.snd) y)
    (hσ : IsMGU σ (.app g (ys.map .var)) u) (hu : ∀ x, u ≠ .var x) {Δ₂ : Side F}
    (hΔ₂ : Δ₂.map Prod.snd = ys.map .var) :
    LexLt (sideMeasure (Side.subst σ (pre ++ post) ++ Δ₂.subst σ))
      (sideMeasure (pre ++ (X, u) :: post)) := by
  -- `u = g(s₁, …, sₖ)`
  obtain ⟨ss, rfl, hl⟩ : ∃ ss, u = .app g ss ∧ ys.length = ss.length := by
    have h1 := hσ.1
    cases u with
    | atom a => cases a with
      | var x => exact absurd rfl (hu x)
      | name n => simp at h1
      | param w => simp at h1
    | app h ss =>
      simp only [Term.subst_app, Term.app.injEq] at h1
      obtain ⟨rfl, h2⟩ := h1
      exact ⟨ss, rfl, by simpa using congrArg List.length h2⟩
  rw [sideMeasure_split]
  obtain ⟨P, hP⟩ : ∃ P, P = (pre ++ post).map Prod.snd := ⟨_, rfl⟩
  rw [← hP] at hdisj ⊢
  have hss : ∀ y ∈ ys, ∀ s ∈ ss, ¬ s.vars y := fun y hy s hs h =>
    hdisj y hy (listVars_cons.2 (Or.inl (Term.occ_app.2 ⟨s, hs, h⟩)))
  let σ₀ := Side.toSubst (ys.zip ss)
  have hd0 : Side.Distinct (ys.zip ss) := by
    unfold Side.Distinct; rw [List.map_fst_zip (by omega)]; exact hnd
  have fix0 : ∀ z, z ∉ ys → σ₀ z = .var z := fun z hz =>
    toSubst_of_not_key fun p hp e => hz (e ▸ (List.of_mem_zip hp).1)
  have hid : ∀ t : Term F, (∀ y ∈ ys, ¬ t.vars y) → t.subst σ₀ = t := fun t ht =>
    (Term.subst_congr (τ := Term.idS) fun z hz => fix0 z fun h => ht z h hz).trans (Term.subst_id t)
  have hsσ₀ : ss.map (Term.subst σ₀) = ss := by
    conv => rhs; rw [← List.map_id ss]
    exact List.map_congr_left fun s hs => hid s fun y hy => hss y hy s hs
  have hmgu0 : IsMGU σ₀ (.app g (ys.map .var)) (.app g ss) := by
    refine ⟨?_, fun θ hθ => ⟨θ, fun x => ?_⟩, fun x hx _ => ?_, fun x hx y hy => ?_, fun x => ?_⟩
    · simp only [Term.subst_app, hsσ₀]; exact congrArg _ (toSubst_zip ys ss hnd hl)
    · simp only [Term.subst_app, Term.app.injEq, true_and] at hθ
      by_cases hxy : x ∈ ys
      · obtain ⟨s, hs⟩ := exists_zip hxy hl
        rw [show σ₀ x = s from lookup_of_mem hd0 hs]
        exact zip_unify ys ss hθ _ hs
      · rw [fix0 x hxy, Term.subst_var]
    · exact fix0 x fun h => hx (Term.occ_app.2 ⟨_, List.mem_map_of_mem h, .here⟩)
    · by_cases hxy : x ∈ ys
      · obtain ⟨s, hs⟩ := exists_zip hxy hl
        rw [show σ₀ x = s from lookup_of_mem hd0 hs] at hy
        exact Or.inr (Term.occ_app.2 ⟨s, (List.of_mem_zip hs).2, hy⟩)
      · rw [fix0 x hxy] at hy
        simp only [Term.vars, Term.occ_atom, Atom.var.injEq] at hy; subst hy; exact hx
    · by_cases hxy : x ∈ ys
      · obtain ⟨s, hs⟩ := exists_zip hxy hl
        rw [show σ₀ x = s from lookup_of_mem hd0 hs]
        exact hid s fun y hy => hss y hy s (List.of_mem_zip hs).2
      · rw [fix0 x hxy, Term.subst_var, fix0 x hxy]
  have hσ' : IsMGU σ ((Term.app g (ys.map Term.var)).subst (Term.ren fun x => x))
      ((Term.app g ss).subst (Term.ren fun x => x)) := by
    rw [Term.ren_id, Term.ren_id]; exact hσ
  obtain ⟨δ, hδ, hv⟩ := mgu_variant Bijective.id hmgu0 hσ' (P ++ ss)
  rw [map_ren_id] at hv
  have hL0 : (P ++ ss).map (Term.subst σ₀) = P ++ ss := by
    rw [List.map_append, hsσ₀]
    congr 1
    conv => rhs; rw [← List.map_id P]
    exact List.map_congr_left fun t ht => hid t fun y hy h =>
      hdisj y hy (listVars_cons.2 (Or.inr ⟨t, ht, h⟩))
  rw [hL0] at hv
  have hres : (Side.subst σ (pre ++ post) ++ Δ₂.subst σ).map Prod.snd =
      (P ++ ss).map (Term.subst σ) := by
    have h1 := hσ.1
    simp only [Term.subst_app, Term.app.injEq, true_and] at h1
    have e2 : (Δ₂.subst σ).map Prod.snd = (Δ₂.map Prod.snd).map (Term.subst σ) := by
      simp only [Side.subst, List.map_map]; rfl
    rw [List.map_append, e2, hΔ₂, h1, hP, List.map_append]
    congr 1
    simp only [Side.subst, List.map_map]; rfl
  simp only [sideMeasure, termMeasure, hres, hv, varCount_ren hδ, sizeSum_ren]
  right
  refine ⟨varCount_congr fun x => ?_, ?_⟩
  · simp only [listVars, List.mem_append, List.mem_cons]
    constructor
    · rintro ⟨t, ht | ht, hx⟩
      · exact ⟨t, Or.inr ht, hx⟩
      · exact ⟨_, Or.inl rfl, Term.occ_app.2 ⟨t, ht, hx⟩⟩
    · rintro ⟨t, rfl | ht, hx⟩
      · obtain ⟨s, hs, hx⟩ := Term.occ_app.1 hx; exact ⟨s, Or.inr hs, hx⟩
      · exact ⟨t, Or.inl ht, hx⟩
  · simp only [sizeSum, List.map_append, List.sum_append, Term.size]; omega

/-! ### Subterm convergent theories -/

/-- `u` is a strict subterm of `t`. -/
def StrictSubterm (u t : Term F) : Prop := ∃ C : Ctx F, C ≠ .hole ∧ t = C.fill u

/-- `E` is subterm convergent: `R_E` is convergent and for each rule `l → r`, either `r` is
a strict subterm of `l`, or `r` is a ground term in normal form. -/
def SubtermConvergent (R : RewriteSystem F) : Prop :=
  Convergent R ∧ ∀ lr ∈ R.rules, StrictSubterm lr.2 lr.1 ∨ (lr.2.Ground ∧ NormalForm R lr.2)

/-- The projections `[f(x₁, …, xₖ) | x₁, …, xₖ]`. -/
def symProj (g : F) (k : Nat) : Proj F := (symFact g k).proj

/-- The set `Q(ϕ)` used for subterm convergent theories (as a list):
`[t | ∅]` for `t ∈ st_{R_E}(ϕ)` and `[f(x₁, …, xₖ) | x₁, …, xₖ]`. -/
noncomputable def QSC (R : RewriteSystem F) (sig : Signature F) (hterm : Terminating R)
    (ϕ : Frame F) : List (Proj F) :=
  (Classical.choose (extSubtermFrame_finite hterm ϕ)).map (fun t => ⟨t, []⟩) ++
    sig.syms.map fun g => symProj g (sig.ar g)

/-- A terminating system has no rule with a variable left-hand side. -/
theorem lhs_not_var {R : RewriteSystem F} (ht : Terminating R) {l r : Term F}
    (hlr : (l, r) ∈ R.rules) (x : Nat) : l ≠ .var x := by
  rintro rfl
  have hs : ∀ t, Step R t (r.subst fun _ => t) := fun t => by
    have := Step.mk .hole (.var x) r (fun _ => t) hlr
    simpa [Ctx.fill] using this
  have key : ∀ t, Acc (fun b a => Step R a b) t → False := by
    intro t h
    induction h with
    | intro t _ ih => exact ih _ (hs t)
  exact key r (ht.apply r)

theorem lhs_app {R : RewriteSystem F} (ht : Terminating R) {l r : Term F}
    (hlr : (l, r) ∈ R.rules) : ∃ h ls, l = .app h ls := by
  have hl := (R.onlyVars _ hlr).1
  cases l with
  | atom a =>
    obtain ⟨x, rfl⟩ := hl a .here
    exact absurd rfl (lhs_not_var ht hlr x)
  | app h ls => exact ⟨h, ls, rfl⟩

theorem StrictSubterm.app {r : Term F} {h : F} {ls : List (Term F)}
    (hs : StrictSubterm r (.app h ls)) : ∃ lj ∈ ls, Sub r lj := by
  obtain ⟨C, hC, he⟩ := hs
  cases C with
  | hole => exact absurd rfl hC
  | app h' pre C post =>
    simp only [Ctx.fill, Term.app.injEq] at he
    exact ⟨C.fill r, by rw [he.2]; simp, C, rfl⟩

theorem side_subst_snd (σ : Nat → Term F) (Δ : Side F) :
    (Side.subst σ Δ).map Prod.snd = (Δ.map Prod.snd).map (Term.subst σ) := by
  simp only [Side.subst, List.map_map]; rfl

theorem occ_sub {a : Atom} {t : Term F} (h : Term.Occ a t) : Sub (.atom a) t := by
  induction t using Term.ind with
  | ha b => rw [Term.occ_atom.1 h]; exact .refl _
  | happ f ts ih =>
    obtain ⟨u, hu, ha⟩ := Term.occ_app.1 h
    exact (ih u hu ha).trans (Sub.arg hu)

theorem ExtSubtermFrame.ground {R : RewriteSystem F} {ϕ : Frame F} {t : Term F}
    (h : ExtSubtermFrame R ϕ t) : t.Ground := by
  obtain ⟨w, _, h⟩ := h; exact h.ground (ϕ.ground w)

theorem ExtSubtermFrame.sub {R : RewriteSystem F} {ϕ : Frame F} {u v : Term F}
    (h : ExtSubtermFrame R ϕ v) (hs : Sub u v) : ExtSubtermFrame R ϕ u :=
  let ⟨w, hw, h⟩ := h; ⟨w, hw, h.sub hs⟩

theorem Generated.mono {Fs Fs' : List (DFact F)} (hsub : ∀ f ∈ Fs, f ∈ Fs') {t : Term F}
    (h : Generated Fs t) : Generated Fs' t :=
  let ⟨N, hN⟩ := h; ⟨N, hN.mono hsub⟩

theorem Proj.Equiv.refl (p : Proj F) : Proj.Equiv p p :=
  ⟨fun x => x, Bijective.id, by rw [Term.ren_id, map_ren_id]⟩

theorem proj_rename {π : Nat → Nat} (hπ : Bijective π) (f : DFact F) :
    Proj.Equiv f.proj (f.rename π).proj :=
  ⟨π, hπ, by simp [DFact.proj, DFact.rename, Side.rename, List.map_map]⟩

theorem symProj_equiv {g : F} {k : Nat} {p : Proj F} (h : Proj.Equiv (symProj g k) p) :
    ∃ ys : List Nat, ys.Nodup ∧ ys.length = k ∧ p.t = .app g (ys.map Term.var) ∧
      p.side = ys.map Term.var := by
  obtain ⟨π, hπ, rfl⟩ := h
  refine ⟨(List.range k).map fun i => π (2 * i + 1),
    nodup_map_of_inj (fun a b e => by have := hπ.injective e; omega) List.nodup_range,
    by simp, ?_, ?_⟩
  · simp [symProj, symFact, DFact.proj, List.map_map, Term.ren]
  · simp [symProj, symFact, DFact.proj, List.map_map, Term.ren]

/-- Built terms whose leaves are generated are generated. -/
theorem gen_app {sig : Signature F} {ϕ : Frame F} {kb : KB F}
    (hcov : ∀ f ∈ initFacts sig ϕ, Covered kb f) {g : F} (hg : g ∈ sig.syms)
    {ts : List (Term F)} (hl : ts.length = sig.ar g) (hts : ∀ t ∈ ts, Generated kb.facts t) :
    Generated kb.facts (.app g ts) := by
  let M : Term F := .app g ((List.range ts.length).map Term.var)
  have hM : sig.Over M := .app g _ hg (by simp [hl]) fun t ht => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 ht; exact .atom _
  obtain ⟨N, hN, _⟩ := gen_recipe hcov hM (fun w hw => by
      simp only [M, Term.params, Term.occ_app, List.mem_map, List.mem_range] at hw
      obtain ⟨_, ⟨a, _, rfl⟩, h⟩ := hw; cases h)
    (fun n hn => by
      simp only [M, Term.names, Term.occ_app, List.mem_map, List.mem_range] at hn
      obtain ⟨_, ⟨a, _, rfl⟩, h⟩ := hn; cases h)
  have hMa : ϕ.apply M = M := by simp [M, List.map_map]
  rw [hMa] at hN
  have hgd : ∀ y, Generated kb.facts (ts.getD y (.var 0)) := fun y =>
    (getD_mem_or ts y _).elim (hts _) (fun e => by rw [e]; exact ⟨_, Gen.var 0⟩)
  have := hN.subst (ρ := fun y => Classical.choose (hgd y)) (σ := fun y => ts.getD y (.var 0))
    (fun y => Classical.choose_spec (hgd y))
  have e : M.subst (fun y => ts.getD y (.var 0)) = .app g ts := by
    simp only [M, Term.subst_app, List.map_map]
    congr 1
    conv => rhs; rw [← List.map_id ts, ← range_getD_map ts (.var 0) id]
    apply List.map_congr_left
    intro i _
    simp [Function.comp]
  rw [e] at this; exact ⟨_, this⟩

theorem gen_built {sig : Signature F} {ϕ : Frame F} {kb : KB F}
    (hcov : ∀ f ∈ initFacts sig ϕ, Covered kb f) {T : Term F → Prop}
    (hT : ∀ τ, T τ → Generated kb.facts τ) {v : Term F} (hv : Built sig T v) :
    Generated kb.facts v := by
  induction hv with
  | base ht => exact hT _ ht
  | app f ts hf hl _ ih => exact gen_app hcov hf hl ih

/-! ### The invariant of Lemma 10 -/

section Invariant

variable (R : RewriteSystem F) (sig : Signature F) (ϕ : Frame F)

/-- The leaves allowed in the public contexts of facts of type 3: the side terms, and the
extended subterms of the frame that are generated. -/
def Leaf (Fs : List (DFact F)) (S : List (Term F)) (τ : Term F) : Prop :=
  τ ∈ S ∨ (ExtSubtermFrame R ϕ τ ∧ Generated Fs τ)

/-- The invariant of Lemma 10: solved facts are of type 1 (`[t | ∅]` with `t ∈ st_{R_E}(ϕ)`)
or of type 2 (`[f(x₁, …, xₖ) | x₁, …, xₖ]`); for an unsolved fact `[t | t₁, …, tₖ]`, `t` is a
subterm of a public context whose holes are filled with the `tᵢ` and with generated
extended subterms of the frame. -/
def SCInv (Fs : List (DFact F)) : Prop :=
  (∀ f ∈ Fs, f.Solved → (f.side = [] ∧ ExtSubtermFrame R ϕ f.t) ∨
      ∃ g ∈ sig.syms, Proj.Equiv (symProj g (sig.ar g)) f.proj) ∧
  (∀ f ∈ Fs, ¬ f.Solved → ∃ w, Built sig (Leaf R ϕ Fs (f.side.map Prod.snd)) w ∧ Sub f.t w)

/-- What we show of a fact `f₀` produced by Narrowing or F-Solving. -/
def Good (Fs : List (DFact F)) (f₀ : DFact F) : Prop :=
  (f₀.Solved → Generated Fs f₀.t ∨ ExtSubtermFrame R ϕ f₀.t) ∧
  (¬ f₀.Solved → ∃ w, Built sig (Leaf R ϕ Fs (f₀.side.map Prod.snd)) w ∧ Sub f₀.t w)

variable {R sig ϕ}

theorem Leaf.mono {Fs Fs' : List (DFact F)} (hsub : ∀ f ∈ Fs, f ∈ Fs') {S : List (Term F)}
    {τ : Term F} (h : Leaf R ϕ Fs S τ) : Leaf R ϕ Fs' S τ :=
  h.imp_right fun ⟨a, b⟩ => ⟨a, b.mono hsub⟩

theorem good_of_pre {kb : KB F} (hcov : ∀ f ∈ initFacts sig ϕ, Covered kb f) {f₀ : DFact F}
    (h : ∃ w, Built sig (Leaf R ϕ kb.facts (f₀.side.map Prod.snd)) w ∧ Sub f₀.t w) :
    Good R sig ϕ kb.facts f₀ := by
  refine ⟨fun hs => ?_, fun _ => h⟩
  obtain ⟨w, hw, hsub⟩ := h
  have hleaf : ∀ τ, Leaf R ϕ kb.facts (f₀.side.map Prod.snd) τ →
      (∃ x, τ = .var x) ∨ (ExtSubtermFrame R ϕ τ ∧ Generated kb.facts τ) := by
    rintro τ (hτ | hτ)
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hτ; exact Or.inl (hs p hp)
    · exact Or.inr hτ
  rcases hw.sub hsub with hb | ⟨τ, hτ, hs'⟩
  · left
    refine gen_built hcov (fun τ hτ => ?_) hb
    rcases hleaf τ hτ with ⟨x, rfl⟩ | ⟨_, hg⟩
    · exact ⟨_, .var x⟩
    · exact hg
  · rcases hleaf τ hτ with ⟨x, rfl⟩ | ⟨he, _⟩
    · left; rw [Sub.atom hs']; exact ⟨_, .var x⟩
    · right; exact he.sub hs'

theorem Star.canon_solved {f g : DFact F} (h : Star CanonStep f g) (hf : f.Solved) : g.Solved := by
  induction h with
  | refl => exact hf
  | tail _ h ih => exact h.solved ih

theorem inv_update {ch : RecipeChoice F} {kb kb' : KB F} {f₀ : DFact F}
    (hinv : SCInv R sig ϕ kb.facts) (hu : Update ch kb f₀ kb') (hwf : kb'.WF)
    (hg : Good R sig ϕ kb.facts f₀) : SCInv R sig ϕ kb'.facts := by
  have hle := hu.le
  have mono : ∀ f ∈ kb.facts, ¬ f.Solved →
      ∃ w, Built sig (Leaf R ϕ kb'.facts (f.side.map Prod.snd)) w ∧ Sub f.t w := fun f hf hs => by
    obtain ⟨w, hw, h⟩ := hinv.2 f hf hs
    exact ⟨w, hw.mono fun τ hτ => hτ.mono hle.1, h⟩
  cases hu with
  | useful hs hng f' hc =>
    refine ⟨fun f hf hfs => ?_, fun f hf hfs => ?_⟩
    · rcases List.mem_cons.1 hf with rfl | hf
      · left
        have ht : f.t = f₀.t := Star.canon_t hc.1
        have he : ExtSubtermFrame R ϕ f₀.t := (hg.1 hs).resolve_left hng
        refine ⟨?_, ht ▸ he⟩
        have hcan := hwf.canon f (List.mem_cons_self ..) hfs
        cases hside : f.side with
        | nil => rfl
        | cons p rest =>
          obtain ⟨x, _, hxt⟩ := hcan.2.1 p (by rw [hside]; exact List.mem_cons_self ..)
          rw [ht] at hxt
          obtain ⟨n, hn⟩ := he.ground _ hxt; cases hn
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
      · obtain ⟨w, hw, h⟩ := hg.2 hs
        exact ⟨w, hw.mono fun τ hτ => hτ.mono hle.1, h⟩
      · exact mono f hf hfs

/-- The shape of a solved fact (of type 1 or 2). -/
theorem solved_shape {Fs : List (DFact F)} (hinv : SCInv R sig ϕ Fs) {f : DFact F}
    (hf : MemRen f Fs) (hs : f.Solved) :
    (f.side = [] ∧ ExtSubtermFrame R ϕ f.t ∧ Generated Fs f.t) ∨
    ∃ g ∈ sig.syms, ∃ ys : List Nat, ys.Nodup ∧ ys.length = sig.ar g ∧
      f.t = .app g (ys.map Term.var) ∧ f.side.map Prod.snd = ys.map Term.var := by
  obtain ⟨x, hx, β, hβ, rfl⟩ := hf
  have hxs : x.Solved := Side.solved_rename hs
  rcases hinv.1 x hx hxs with ⟨h1, h2⟩ | ⟨g, hg, hq⟩
  · left
    have ht : (x.rename β).t = x.t := Term.subst_ground h2.ground _
    refine ⟨by simp [DFact.rename, Side.rename, h1], ht ▸ h2, ht ▸ ⟨x.R.subst Term.idS, ?_⟩⟩
    have := Gen.fact x hx hxs Term.idS Term.idS Term.idS (fun X _ => Gen.var X) (by simp [h1])
    simpa only [Term.subst_id] using this
  · right
    obtain ⟨ys, h1, h2, h3, h4⟩ := symProj_equiv (hq.trans (proj_rename hβ x))
    exact ⟨g, hg, ys, h1, h2, h3, h4⟩

theorem good_narrowing (hR : SubtermConvergent R)
    (hsig : ∀ lr ∈ R.rules, lr.2.Ground → sig.Over lr.2)
    {kb : KB F} (hinv : SCInv R sig ϕ kb.facts) (hcov : ∀ f ∈ initFacts sig ϕ, Covered kb f)
    {f : DFact F} (hf : MemRen f kb.facts) (hs : f.Solved) {C : Ctx F} {t : Term F}
    (hft : f.t = C.fill t) (htv : ∀ x, t ≠ .var x) {l r : Term F} (hlr : (l, r) ∈ R.rules)
    {σ : Nat → Term F} (hσ : IsMGU σ l t) :
    Good R sig ϕ kb.facts ⟨f.R, (C.fill r).subst σ, f.side.subst σ⟩ := by
  rcases solved_shape hinv hf hs with ⟨h1, h2, _⟩ | ⟨g, hg, ys, _, _, h3, h4⟩
  · -- type 1: a rewriting step on an extended subterm
    have hgr : (C.fill t).Ground := hft ▸ h2.ground
    have htg : t.Ground := hgr.sub ⟨C, rfl⟩
    have e : l.subst σ = t := hσ.1.trans (Term.subst_ground htg σ)
    have hstep : Step R f.t ((C.fill r).subst σ) := by
      rw [Ctx.subst_fill, Ctx.subst_ground hgr σ, hft]
      have := Step.mk C l r σ hlr
      rwa [e] at this
    refine ⟨fun _ => Or.inr ?_, fun hns => absurd ?_ hns⟩
    · obtain ⟨w, hw, he⟩ := h2; exact ⟨w, hw, .step he hstep⟩
    · intro p hp; simp [Side.subst, h1] at hp
  · -- type 2: narrowing at the head of `f(x₁, …, xₖ)`
    apply good_of_pre hcov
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
    obtain ⟨h, ls, rfl⟩ := lhs_app hR.1.1 hlr
    have e1 := hσ.1
    rw [← hft, h3] at e1
    simp only [Term.subst_app, Term.app.injEq] at e1
    have hS : ((f.side.subst σ).map Prod.snd) = ls.map (Term.subst σ) := by
      rw [side_subst_snd, h4, e1.2]
    rw [hS]
    rcases hR.2 _ hlr with hst | ⟨hrg, _⟩
    · obtain ⟨lj, hlj, hsub⟩ := StrictSubterm.app hst
      exact ⟨lj.subst σ, .base (Or.inl (List.mem_map_of_mem hlj)), hsub.subst σ⟩
    · refine ⟨r, Built.of_over (hsig _ hlr hrg) fun a ha => ?_, ?_⟩
      · obtain ⟨x, rfl⟩ := (R.onlyVars _ hlr).2 a ha
        obtain ⟨n, hn⟩ := hrg _ ha; cases hn
      · rw [Term.subst_ground hrg]; exact .refl _

theorem good_fSolving {kb : KB F} (hinv : SCInv R sig ϕ kb.facts)
    (hcov : ∀ f ∈ initFacts sig ϕ, Covered kb f) {f₁ f₂ : DFact F}
    (h₁ : MemRen f₁ kb.facts) (h₂ : MemRen f₂ kb.facts) (hs₂ : f₂.Solved) {pre post : Side F}
    {X : Nat} {u : Term F} (hside : f₁.side = pre ++ (X, u) :: post) (huv : ∀ x, u ≠ .var x)
    {σ : Nat → Term F} (hσ : IsMGU σ f₂.t u) :
    Good R sig ϕ kb.facts ⟨f₁.R.subst (Term.upd Term.idS X f₂.R), f₁.t.subst σ,
      Side.subst σ (pre ++ post) ++ f₂.side.subst σ⟩ := by
  apply good_of_pre hcov
  obtain ⟨x, hx, α, hα, rfl⟩ := h₁
  have hxs : ¬ x.Solved := fun h => by
    obtain ⟨y, hy⟩ := Side.solved_rename' h α (X, u) (by
      rw [show (x.rename α).side = x.side.rename α from rfl] at hside; rw [hside]; simp)
    exact huv y hy
  obtain ⟨w, hw, hsub⟩ := hinv.2 x hx hxs
  let θ : Nat → Term F := Term.comp (Term.ren α) σ
  have key : ∀ v : Term F, (v.subst (Term.ren α)).subst σ = v.subst θ :=
    fun v => Term.subst_subst _ _ v
  simp only [List.map_append, side_subst_snd]
  refine ⟨w.subst θ, hw.subst (fun τ hτ => ?_), ?_⟩
  · rcases hτ with hτ | ⟨he, hgen⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hτ
      have hp' : (α p.1, p.2.subst (Term.ren α)) ∈ pre ++ (X, u) :: post := by
        rw [← hside]; exact List.mem_map_of_mem (f := fun p => (α p.1, p.2.subst (Term.ren α))) hp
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
        rcases solved_shape hinv h₂ hs₂ with ⟨_, h2, h3⟩ | ⟨g, hg, ys, _, hl, h3, h4⟩
        · rw [Term.subst_ground h2.ground]; exact .base (Or.inr ⟨h2, h3⟩)
        · rw [h3, Term.subst_app]
          refine .app g _ hg (by simp [hl]) fun t ht => .base (Or.inl ?_)
          rw [← h4] at ht
          exact List.mem_append_right _ ht
      · refine .base (Or.inl (List.mem_append_left _ ?_))
        rw [← List.map_append, ← List.map_append]
        exact List.mem_map_of_mem (List.mem_map_of_mem (f := Prod.snd) hq)
    · rw [Term.subst_ground he.ground]; exact .base (Or.inr ⟨he, hgen⟩)
  · rw [show (x.rename α).t = x.t.subst (Term.ren α) from rfl, key]
    exact hsub.subst θ

theorem updateAll_facts {ch : RecipeChoice F} {kb kb' : KB F} {fs : List (DFact F)}
    (h : UpdateAll ch kb fs kb') (hc : ∀ f ∈ fs, ∀ g, ¬ CanonStep f g) :
    ∀ f ∈ kb'.facts, f ∈ kb.facts ∨ f ∈ fs := by
  induction h with
  | nil => exact fun f hf => Or.inl hf
  | cons hu _ ih =>
    intro f hf
    rcases ih (fun g hg => hc g (List.mem_cons_of_mem _ hg)) f hf with h | h
    · cases hu with
      | useful hs hng f' hcan =>
        rcases List.mem_cons.1 h with rfl | h
        · right; rw [star_canon_self (hc _ (List.mem_cons_self ..)) hcan.1]
          exact List.mem_cons_self ..
        · exact Or.inl h
      | redundant => exact Or.inl h
      | unsolved =>
        rcases List.mem_cons.1 h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem no_canon_nil {R t : Term F} : ∀ g, ¬ CanonStep (⟨R, t, []⟩ : DFact F) g := by
  intro g h
  generalize hS : (⟨R, t, []⟩ : DFact F) = S at h
  cases h <;> simp at hS

theorem inv_init {ch : RecipeChoice F} {kb₀ : KB F} (hinit : Init ch sig ϕ kb₀) :
    SCInv R sig ϕ kb₀.facts := by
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
  refine ⟨fun f hf _ => ?_, fun f hf hs => absurd (hsol f (hmem f hf)) hs⟩
  have hf := hmem f hf
  simp only [initFacts, List.mem_append, List.mem_map] at hf
  rcases hf with (⟨w, hw, rfl⟩ | ⟨n, hn, rfl⟩) | ⟨g, hg, rfl⟩
  · exact Or.inl ⟨rfl, w, hw, .self⟩
  · refine Or.inl ⟨rfl, ?_⟩
    simp only [Frame.freeNames, List.mem_filter, List.mem_flatten, List.mem_map] at hn
    obtain ⟨⟨_, ⟨w, hw, rfl⟩, hn⟩, _⟩ := hn
    exact ⟨w, hw, ExtSubterm.self.sub (occ_sub (mem_nameList.1 hn))⟩
  · exact Or.inr ⟨g, hg, Proj.Equiv.refl _⟩

theorem inv_reach (hR : SubtermConvergent R) (hsig : ∀ lr ∈ R.rules, lr.2.Ground → sig.Over lr.2)
    {ch : RecipeChoice F} {kb₀ kb : KB F} (hinit : Init ch sig ϕ kb₀)
    (hsat : SatStar R ch kb₀ kb) : SCInv R sig ϕ kb.facts := by
  induction hsat with
  | refl => exact inv_init hinit
  | tail a hs ih =>
    have hwf := reachable_wf hinit (.tail a hs)
    have hcov := reachable_covered hinit a
    cases hs with
    | narrowing f hf hs C t hft htv l r hlr σ hσ _ hu =>
      exact inv_update ih hu hwf (good_narrowing hR hsig ih hcov hf hs hft htv hlr hσ)
    | fSolving f₁ f₂ h₁ h₂ hs₂ pre post X u hside _ huv σ hσ _ hu =>
      exact inv_update ih hu hwf (good_fSolving ih hcov h₁ h₂ hs₂ hside huv hσ)
    | unifying => exact ih
    | eSolving => exact ih

/-- Solving a side condition with a solved fact (F-Solving or E-Solving) decreases the measure. -/
theorem measure_solve {Fs : List (DFact F)} (hinv : SCInv R sig ϕ Fs) {f : DFact F}
    (hf : MemRen f Fs) (hs : f.Solved) {pre post : Side F} {X : Nat} {u : Term F}
    {σ : Nat → Term F} (hσ : IsMGU σ f.t u) (hu : ∀ x, u ≠ .var x)
    (hdisj : ∀ y, f.Vars y → ¬ listVars (u :: (pre ++ post).map Prod.snd) y) :
    LexLt (sideMeasure (Side.subst σ (pre ++ post) ++ f.side.subst σ))
      (sideMeasure (pre ++ (X, u) :: post)) := by
  rcases solved_shape hinv hf hs with ⟨h1, h2, _⟩ | ⟨g, _, ys, hnd, _, h3, h4⟩
  · rw [h1]
    simpa [Side.subst] using measure_type1 (pre := pre) (post := post) (X := X) h2.ground hσ hu
  · rw [h3] at hσ
    refine measure_type2 hnd (fun y hy => hdisj y (Or.inr (Or.inl ?_))) hσ hu h4
    rw [h3]; exact Term.occ_app.2 ⟨_, List.mem_map_of_mem hy, .here⟩

theorem side_vars_of_listVars {Δ pre post : Side F} {X : Nat} {u : Term F}
    (hside : Δ = pre ++ (X, u) :: post) {y : Nat}
    (h : listVars (u :: (pre ++ post).map Prod.snd) y) : ∃ p ∈ Δ, p.2.vars y := by
  obtain ⟨t, ht, hy⟩ := h
  subst hside
  rcases List.mem_cons.1 ht with rfl | ht
  · exact ⟨(X, t), by simp, hy⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
    refine ⟨p, ?_, hy⟩
    simp only [List.mem_append, List.mem_cons] at hp ⊢
    rcases hp with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

end Invariant

/-- **Section 5.2.1** (Lemma 10 and Proposition 3): the saturation terminates for subterm
convergent theories.  As in the paper, the ground right-hand sides of the rules are terms over
the signature. -/
theorem subtermConvergent_terminates (R : RewriteSystem F) (sig : Signature F)
    (ch : RecipeChoice F) (hR : SubtermConvergent R)
    (hsig : ∀ lr ∈ R.rules, lr.2.Ground → sig.Over lr.2) (huni : Uniform ch) :
    SatTerminates R ch sig := by
  have hterm := hR.1.1
  refine proposition3 R ch sig huni (fun ϕ => QSC R sig hterm ϕ) (fun f => sideMeasure f.side)
    (fun e => sideMeasure e.side) LexLt LexLt lexLt_wf lexLt_wf
    (fun f π hπ => sideMeasure_rename hπ f.side) (fun e π hπ => sideMeasure_rename hπ e.side)
    ?_ ?_ ?_
  · intro ϕ kb₀ kb hinit hsat f hf hs
    rcases (inv_reach hR hsig hinit hsat).1 f hf hs with ⟨h1, h2⟩ | ⟨g, hg, hq⟩
    · refine ⟨⟨f.t, []⟩, List.mem_append_left _ (List.mem_map_of_mem
        (Classical.choose_spec (extSubtermFrame_finite hterm ϕ) _ h2)), ?_⟩
      have : f.proj = ⟨f.t, []⟩ := by simp [DFact.proj, h1]
      rw [this]; exact Proj.Equiv.refl _
    · exact ⟨_, List.mem_append_right _ (List.mem_map_of_mem hg), hq⟩
  · intro ϕ kb₀ kb hinit hsat f₁ f₀ hi
    obtain ⟨f₂, pre, post, X, u, σ, _, h₂, hs₂, hside, _, hu, hσ, hd, rfl⟩ := hi
    show LexLt (sideMeasure _) (sideMeasure f₁.side)
    rw [hside]
    exact measure_solve (inv_reach hR hsig hinit hsat) h₂ hs₂ hσ hu fun y hy hl =>
      hd y (by
        obtain ⟨p, hp, h⟩ := side_vars_of_listVars hside hl
        exact Or.inr (Or.inr ⟨p, hp, Or.inr h⟩)) hy
  · intro ϕ kb₀ kb hinit hsat e₁ e₀ hi
    obtain ⟨f, pre, post, Y, s, σ, _, hf, hs, hside, _, hsv, hσ, hd, rfl⟩ := hi
    show LexLt (sideMeasure _) (sideMeasure e₁.side)
    rw [hside]
    exact measure_solve (inv_reach hR hsig hinit hsat) hf hs hσ.symm hsv fun y hy hl =>
      hd y (by
        obtain ⟨p, hp, h⟩ := side_vars_of_listVars hside hl
        exact Or.inr (Or.inr ⟨p, hp, Or.inr h⟩)) hy

end CK
