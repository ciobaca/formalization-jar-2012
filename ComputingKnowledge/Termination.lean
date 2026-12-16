import ComputingKnowledge.Completeness
import ComputingKnowledge.Renaming

/-!
# Section 5.1 — Generic termination (Proposition 3)

Definitions 7 and 8 and the generic termination criterion, Proposition 3.

Facts are identified up to bijective renaming of variables, as in the paper.  Accordingly,
uniformity of `⊕` is stated up to renaming, and the measures `m_f`, `m_e` are required to
be invariant under renaming (the measure of Section 5.2 is).

The proof follows the paper:

1. a solved deduction fact is added only if its projection is new; projections of solved
   facts lie in the finite set `Q(ϕ)`, so only finitely many solved facts are added;
2. afterwards, Narrowing produces finitely many facts up to renaming (most general unifiers
   are unique up to renaming, `Renaming.lean`), and F-Solving builds finitely branching
   trees along which `m_f` decreases: hence only finitely many deduction facts are added;
3. afterwards, the same argument applies to equational facts, with `m_e` and E-Solving.
-/

namespace CK

variable {F : Type}

open Classical

/-! ### Termination of the saturation -/

/-- The saturation terminates (for a given recipe choice): from `Init(ϕ)` there is no
infinite sequence of rule applications each of which adds something new. -/
def SatTerminates (R : RewriteSystem F) (ch : RecipeChoice F) (sig : Signature F) : Prop :=
  ∀ ϕ kb₀, Init ch sig ϕ kb₀ →
    ¬ ∃ s : Nat → KB F, s 0 = kb₀ ∧ ∀ i, SatStep R ch (s i) (s (i + 1)) ∧
      ¬ KB.Subsumed (s (i + 1)) (s i)

/-- `⊕` is *uniform*: the same recipe `R₀` is used for all redundant solved deduction facts
that have the same canonical form.  As facts are identified up to renaming, "the same" is
up to renaming: if the canonical forms are renamings of each other, so are the recipes. -/
def Uniform (ch : RecipeChoice F) : Prop :=
  ∀ Fs (f g f' g' : DFact F) (π : Nat → Nat), Bijective π → IsCanonical f f' →
    IsCanonical g g' → g' = f'.rename π → ch Fs g = (ch Fs f).subst (Term.ren π)

/-- **Definition 7** (projection) `f̂ = [t | {t₁, …, tₙ}]` of `f = [R ▷ t | X₁ ▷ t₁, …, Xₙ ▷ tₙ]`. -/
structure Proj (F : Type) where
  t : Term F
  side : List (Term F)

def DFact.proj (f : DFact F) : Proj F := ⟨f.t, f.side.map Prod.snd⟩

/-- Projections are identified up to bijective renaming of variables. -/
def Proj.Equiv (p q : Proj F) : Prop :=
  ∃ π, Bijective π ∧ q = ⟨p.t.subst (Term.ren π), p.side.map (Term.subst (Term.ren π))⟩

/-- **Definition 8** (extended subterms) `st_{R_E}(t)`. -/
inductive ExtSubterm (R : RewriteSystem F) (t : Term F) : Term F → Prop
  | self : ExtSubterm R t t
  | arg {f ts u} : ExtSubterm R t (.app f ts) → u ∈ ts → ExtSubterm R t u
  | step {u v} : ExtSubterm R t u → Step R u v → ExtSubterm R t v

/-- Extended subterms of a frame. -/
def ExtSubtermFrame (R : RewriteSystem F) (ϕ : Frame F) (u : Term F) : Prop :=
  ∃ w ∈ ϕ.dom, ExtSubterm R (ϕ.sub w) u

/-! ### The instances of F-Solving and E-Solving -/

/-- `f₀` is obtained from `f₁` by rule F-Solving in `kb` (the premises of Figure 1). -/
def FSolvingInstance (kb : KB F) (f₁ f₀ : DFact F) : Prop :=
  ∃ (f₂ : DFact F) (pre post : Side F) (X : Nat) (u : Term F) (σ : Nat → Term F),
    MemRen f₁ kb.facts ∧ MemRen f₂ kb.facts ∧ f₂.Solved ∧ f₁.side = pre ++ (X, u) :: post ∧
    (∀ p ∈ pre ++ post, p.1 ≠ X) ∧ (∀ x, u ≠ .var x) ∧ IsMGU σ f₂.t u ∧
    (∀ x, f₁.Vars x → ¬ f₂.Vars x) ∧
    f₀ = ⟨f₁.R.subst (Term.upd Term.idS X f₂.R), f₁.t.subst σ,
      Side.subst σ (pre ++ post) ++ f₂.side.subst σ⟩

/-- `e₀` is obtained from `e₁` by rule E-Solving in `kb`. -/
def ESolvingInstance (kb : KB F) (e₁ e₀ : EFact F) : Prop :=
  ∃ (f : DFact F) (pre post : Side F) (Y : Nat) (s : Term F) (σ : Nat → Term F),
    EMemRen e₁ kb.eqs ∧ MemRen f kb.facts ∧ f.Solved ∧ e₁.side = pre ++ (Y, s) :: post ∧
    (∀ p ∈ pre ++ post, p.1 ≠ Y) ∧ (∀ x, s ≠ .var x) ∧ IsMGU σ s f.t ∧
    (∀ x, e₁.Vars x → ¬ f.Vars x) ∧
    e₀ = ⟨e₁.U.subst (Term.upd Term.idS Y f.R), e₁.V.subst (Term.upd Term.idS Y f.R),
      Side.subst σ (pre ++ post) ++ f.side.subst σ⟩

/-! ### Finiteness arguments on infinite runs -/

/-- If every step of a set `P` is labelled by an element of a finite list `L`, and every
label is used at most once, then `P` is bounded. -/
theorem count_bound {ι : Type} (L : List ι) :
    ∀ (P : Nat → Prop) (Q : ι → Nat → Prop), (∀ j, P j → ∃ a ∈ L, Q a j) →
      (∀ a j j', Q a j → Q a j' → j = j') → ∃ B, ∀ j, P j → j < B := by
  induction L with
  | nil => intro P Q hP _; exact ⟨0, fun j hj => by obtain ⟨a, ha, _⟩ := hP j hj; simp at ha⟩
  | cons a L ih =>
    intro P Q hP hu
    obtain ⟨B, hB⟩ := ih (fun j => P j ∧ ¬ Q a j) Q (fun j ⟨hj, hq⟩ => by
      obtain ⟨b, hb, hqb⟩ := hP j hj
      rcases List.mem_cons.1 hb with rfl | hb
      · exact absurd hqb hq
      · exact ⟨b, hb, hqb⟩) hu
    by_cases hex : ∃ j, Q a j
    · obtain ⟨j0, hj0⟩ := hex
      refine ⟨max B (j0 + 1), fun j hj => ?_⟩
      by_cases hq : Q a j
      · have := hu a j j0 hq hj0; omega
      · have := hB j ⟨hj, hq⟩; omega
    · exact ⟨B, fun j hj => hB j ⟨hj, fun hq => hex ⟨j, hq⟩⟩⟩

theorem le_sum_of_mem {α : Type} {l : List α} {a : α} (f : α → Nat) (h : a ∈ l) :
    f a ≤ (l.map f).sum := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

/-- Descendants in a tree of steps: `Child x j` means that the element added at step `j`
was produced from `x`. -/
inductive Desc {α : Type} (item : Nat → α) (Child : α → Nat → Prop) (x : α) : Nat → Prop
  | base {j} : Child x j → Desc item Child x j
  | step {i j} : Desc item Child x i → Child (item i) j → Desc item Child x j

theorem Desc.first {α : Type} {item : Nat → α} {Child : α → Nat → Prop} {x : α} {j : Nat}
    (h : Desc item Child x j) : ∃ i, Child x i ∧ (i = j ∨ Desc item Child (item i) j) := by
  induction h with
  | base h => exact ⟨_, h, Or.inl rfl⟩
  | step _ hc ih =>
    obtain ⟨i0, h0, rfl | hd⟩ := ih
    · exact ⟨_, h0, Or.inr (.base hc)⟩
    · exact ⟨_, h0, Or.inr (.step hd hc)⟩

/-- A finitely branching tree along which a well-founded measure decreases is finite. -/
theorem tree_bound {α β : Type} (item : Nat → α) (Child : α → Nat → Prop) (m : α → β)
    {lt : β → β → Prop} (hwf : WellFounded lt) (hb : ∀ x, ∃ B, ∀ j, Child x j → j < B)
    (hd : ∀ x j, Child x j → lt (m (item j)) (m x)) :
    ∀ x, ∃ B, ∀ j, Desc item Child x j → j < B := by
  intro x
  refine (InvImage.wf m hwf).induction (C := fun x => ∃ B, ∀ j, Desc item Child x j → j < B) x ?_
  intro x ih
  obtain ⟨B0, hB0⟩ := hb x
  let Bf : Nat → Nat := fun i =>
    if h : Child x i then Classical.choose (ih (item i) (hd x i h)) else 0
  refine ⟨B0 + ((List.range B0).map Bf).sum, fun j hj => ?_⟩
  obtain ⟨i, hi, rfl | hd'⟩ := hj.first
  · have := hB0 _ hi; omega
  · have h1 : j < Bf i := by
      simp only [Bf, hi, dite_true]
      exact Classical.choose_spec (ih (item i) (hd x i hi)) j hd'
    have h2 := le_sum_of_mem Bf (List.mem_range.2 (hB0 i hi))
    omega

/-- Forests: the elements added along a run are bounded if each is a root (finitely many),
or a child of a base element or of an earlier element, in finitely branching trees along
which a well-founded measure decreases. -/
theorem forest_bound {α β : Type} (item : Nat → α) (Present Root : Nat → Prop) (Base : List α)
    (Child : α → Nat → Prop) (m : α → β) {lt : β → β → Prop} (hwf : WellFounded lt)
    (hroot : ∃ B, ∀ j, Root j → j < B) (hb : ∀ x, ∃ B, ∀ j, Child x j → j < B)
    (hd : ∀ x j, Child x j → lt (m (item j)) (m x))
    (hsrc : ∀ j, Present j → Root j ∨ (∃ x ∈ Base, Child x j) ∨
      (∃ i, i < j ∧ Present i ∧ Child (item i) j)) :
    ∃ B, ∀ j, Present j → j < B := by
  have claim : ∀ j, Present j → Root j ∨ (∃ x ∈ Base, Desc item Child x j) ∨
      (∃ i, Root i ∧ Desc item Child (item i) j) := by
    intro j
    induction j using Nat.strongRecOn with
    | _ j ih =>
      intro hj
      rcases hsrc j hj with h | ⟨x, hx, h⟩ | ⟨i, hij, hi, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨x, hx, .base h⟩)
      · rcases ih i hij hi with h' | ⟨x, hx, h'⟩ | ⟨k, hk, h'⟩
        · exact Or.inr (Or.inr ⟨i, h', .base h⟩)
        · exact Or.inr (Or.inl ⟨x, hx, .step h' h⟩)
        · exact Or.inr (Or.inr ⟨k, hk, .step h' h⟩)
  obtain ⟨Br, hBr⟩ := hroot
  have ht := tree_bound item Child m hwf hb hd
  let T : α → Nat := fun x => Classical.choose (ht x)
  have hT : ∀ x j, Desc item Child x j → j < T x := fun x => Classical.choose_spec (ht x)
  refine ⟨Br + (Base.map T).sum + ((List.range Br).map fun i => T (item i)).sum, fun j hj => ?_⟩
  rcases claim j hj with h | ⟨x, hx, h⟩ | ⟨i, hi, h⟩
  · have := hBr j h; omega
  · have := hT x j h; have := le_sum_of_mem T hx; omega
  · have := hT _ j h
    have := le_sum_of_mem (fun i => T (item i)) (List.mem_range.2 (hBr i hi))
    omega

/-! ### Renaming and the update -/

theorem CanonStep.rename {f g : DFact F} (h : CanonStep f g) {π : Nat → Nat}
    (hπ : Bijective π) : CanonStep (f.rename π) (g.rename π) := by
  cases h with
  | merge R t pre post Xi Xj x hs hj hfresh =>
    have e1 : (pre ++ (Xi, Term.var x) :: post).rename π =
        pre.rename π ++ (π Xi, .var (π x)) :: post.rename π := by
      simp [Side.rename, Term.ren]
    simp only [DFact.rename, e1, Side.rename_append, subst_upd_ren hπ, Term.subst_var, Term.ren]
    refine CanonStep.merge _ _ _ _ _ _ _ ?_ ?_ ?_
    · have := Side.solved_rename' hs π
      rw [e1] at this; exact this
    · rw [← Side.rename_append]
      exact List.mem_map.2 ⟨_, hj, by simp [Term.ren]⟩
    · intro p hp
      rw [← Side.rename_append] at hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact fun e => hfresh q hq (hπ.injective e)
  | drop R t pre post Xi x hs ht hother =>
    have e1 : (pre ++ (Xi, Term.var x) :: post).rename π =
        pre.rename π ++ (π Xi, .var (π x)) :: post.rename π := by
      simp [Side.rename, Term.ren]
    simp only [DFact.rename, e1, Side.rename_append]
    refine CanonStep.drop _ _ _ _ _ _ ?_ ?_ ?_
    · have := Side.solved_rename' hs π
      rw [e1] at this; exact this
    · intro h'
      obtain ⟨y, hy, e⟩ := vars_ren h'
      exact ht (hπ.injective e ▸ hy)
    · intro p hp h'
      rw [← Side.rename_append] at hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      obtain ⟨y, hy, e⟩ := vars_ren h'
      exact hother q hq (hπ.injective e ▸ hy)

theorem IsCanonical.rename {f f' : DFact F} (h : IsCanonical f f') {π : Nat → Nat}
    (hπ : Bijective π) : IsCanonical (f.rename π) (f'.rename π) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun g hg => h2 _ (by simpa [DFact.rename_inv] using hg.rename hπ.inv_bij)⟩
  clear h2
  induction h1 with
  | refl => exact .refl _
  | tail _ hs ih => exact .tail ih (hs.rename hπ)

/-- Uniformity implies that the recipe choice commutes with renaming. -/
theorem Uniform.rename {ch : RecipeChoice F} (hu : Uniform ch) (Fs : List (DFact F))
    (f : DFact F) {π : Nat → Nat} (hπ : Bijective π) :
    ch Fs (f.rename π) = (ch Fs f).subst (Term.ren π) := by
  obtain ⟨f', hf'⟩ := exists_canonical f
  exact hu Fs f _ f' _ π hπ hf' (hf'.rename hπ) rfl

theorem Side.lookup_rename {π : Nat → Nat} (hπ : Bijective π) (Δ : Side F) (X : Nat) :
    (Δ.rename π).lookup (π X) = (Δ.lookup X).map (Term.subst (Term.ren π)) := by
  induction Δ with
  | nil => rfl
  | cons p Δ ih =>
    obtain ⟨Y, u⟩ := p
    by_cases hXY : X = Y
    · subst hXY; simp [Side.rename, List.lookup]
    · have h1 : (X == Y) = false := by simpa using hXY
      have h2 : (π X == π Y) = false := by simpa using fun e => hXY (hπ.injective e)
      simp only [Side.rename, List.map_cons, List.lookup, h1, h2] at ih ⊢
      exact ih

theorem Side.toSubst_rename {π : Nat → Nat} (hπ : Bijective π) (Δ : Side F) (X : Nat) :
    (Δ.rename π).toSubst (π X) = (Δ.toSubst X).subst (Term.ren π) := by
  unfold Side.toSubst
  rw [Side.lookup_rename hπ]
  cases Δ.lookup X <;> simp [Term.ren]

/-- The equational fact added by `⊕` for a redundant fact. -/
def redEq (ch : RecipeChoice F) (Fs : List (DFact F)) (f : DFact F) : EFact F :=
  ⟨ch Fs f, f.R.subst f.side.toSubst, []⟩

theorem redEq_rename {ch : RecipeChoice F} (hu : Uniform ch) (Fs : List (DFact F)) (f : DFact F)
    {π : Nat → Nat} (hπ : Bijective π) : redEq ch Fs (f.rename π) = (redEq ch Fs f).rename π := by
  simp only [redEq, EFact.rename, hu.rename Fs f hπ, Side.rename, List.map_nil, EFact.mk.injEq,
    true_and, and_true]
  simp only [DFact.rename, Term.subst_subst]
  refine Term.subst_congr fun z _ => ?_
  simp only [Term.comp, Term.ren, Term.subst_var]
  exact Side.toSubst_rename hπ f.side z

theorem redEq_equiv {ch : RecipeChoice F} (hu : Uniform ch) (Fs : List (DFact F)) {f g : DFact F}
    (h : DFact.Equiv f g) : EFact.Equiv (redEq ch Fs f) (redEq ch Fs g) := by
  obtain ⟨π, hπ, rfl⟩ := h
  exact ⟨π, hπ, redEq_rename hu Fs f hπ⟩

/-- The possible outcomes of an update. -/
theorem Update.cases' {ch : RecipeChoice F} {kb kb' : KB F} {f : DFact F}
    (h : Update ch kb f kb') :
    (∃ f', kb' = ⟨f' :: kb.facts, kb.eqs⟩ ∧ f'.Solved ∧ ¬ Generated kb.facts f'.t) ∨
      kb' = ⟨kb.facts, redEq ch kb.facts f :: kb.eqs⟩ ∨
      (¬ f.Solved ∧ kb' = ⟨f :: kb.facts, kb.eqs⟩) := by
  cases h with
  | useful hs hng f' hc =>
    refine Or.inl ⟨f', rfl, ?_, by rw [Star.canon_t hc.1]; exact hng⟩
    have := hc.1
    clear hc hng
    induction this with
    | refl => exact hs
    | tail _ h ih => exact h.solved ih
  | redundant => exact Or.inr (Or.inl rfl)
  | unsolved hs => exact Or.inr (Or.inr ⟨hs, rfl⟩)

/-! ### Projections -/

theorem Proj.Equiv.symm {p q : Proj F} (h : Proj.Equiv p q) : Proj.Equiv q p := by
  obtain ⟨π, hπ, rfl⟩ := h
  refine ⟨hπ.inv, hπ.inv_bij, ?_⟩
  obtain ⟨t, side⟩ := p
  simp only [Term.ren_inv hπ, Proj.mk.injEq, true_and, map_ren_comp]
  conv => lhs; rw [← map_ren_id side]
  exact map_ren_congr fun z _ => (hπ.inv_left z).symm

theorem Proj.Equiv.trans {p q r : Proj F} (h1 : Proj.Equiv p q) (h2 : Proj.Equiv q r) :
    Proj.Equiv p r := by
  obtain ⟨π, hπ, rfl⟩ := h1
  obtain ⟨ρ, hρ, rfl⟩ := h2
  exact ⟨_, hρ.comp hπ, by simp only [Term.ren_comp, map_ren_comp]⟩

/-- A solved fact generates all the renamings of its term. -/
theorem gen_of_proj {Fs : List (DFact F)} {g : DFact F} (hg : g ∈ Fs) (hs : g.Solved)
    (hd : g.side.Distinct) {p : Proj F} (h : Proj.Equiv g.proj p) : Generated Fs p.t := by
  obtain ⟨π, _, rfl⟩ := h
  refine ⟨_, Gen.fact g hg hs (Term.ren π) (Term.comp g.side.toSubst (Term.ren π))
    (Term.ren π) (fun X hX => ?_) (fun q hq => ?_)⟩
  · simp only [Term.comp, toSubst_of_not_key hX, Term.subst_var, Term.ren]; exact .var _
  · obtain ⟨x, hx⟩ := hs q hq
    have : (q.1, q.2) ∈ g.side := hq
    simp only [Term.comp, lookup_of_mem hd this, hx, Term.subst_var, Term.ren]
    exact .var _

/-! ### Positions of renamed terms -/

theorem fill_ren_decomp {π : Nat → Nat} :
    ∀ (C : Ctx F) (s t : Term F), s.subst (Term.ren π) = C.fill t →
      ∃ (C₀ : Ctx F) (t₀ : Term F), s = C₀.fill t₀ ∧ C = C₀.subst (Term.ren π) ∧
        t = t₀.subst (Term.ren π)
  | .hole, s, t, h => ⟨.hole, s, rfl, rfl, h.symm⟩
  | .app f pre C post, s, t, h => by
    cases s with
    | atom a => cases a <;> simp [Term.ren, Ctx.fill] at h
    | app g ts =>
      simp only [Term.subst_app, Ctx.fill, Term.app.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨l₁, l₂, rfl, h1, h2⟩ := List.map_eq_append_iff.1 h
      obtain ⟨u, l₃, rfl, h3, h4⟩ := List.map_eq_cons_iff.1 h2
      obtain ⟨C₀, t₀, rfl, rfl, rfl⟩ := fill_ren_decomp C u t h3
      exact ⟨.app g l₁ C₀ l₃, t₀, rfl, by simp [Ctx.subst, Ctx.bind, ← h1, ← h4]; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩, rfl⟩

/-- The splittings `l = pre ++ a :: post` of a list. -/
def splits {α : Type} : List α → List (List α × α × List α)
  | [] => []
  | a :: l => ([], a, l) :: (splits l).map fun (p, b, q) => (a :: p, b, q)

theorem mem_splits {α : Type} : ∀ (pre : List α) (a : α) (post : List α),
    (pre, a, post) ∈ splits (pre ++ a :: post)
  | [], a, post => by simp [splits]
  | b :: pre, a, post => by
    simp only [List.cons_append, splits, List.mem_cons, List.mem_map]
    exact Or.inr ⟨(pre, a, post), mem_splits pre a post, rfl⟩

/-- A term has finitely many decompositions `C[u]`. -/
theorem decomp_finite (t : Term F) : ∃ L : List (Ctx F × Term F),
    ∀ C u, t = C.fill u → (C, u) ∈ L := by
  induction t using Term.ind with
  | ha a => exact ⟨[(.hole, .atom a)], fun C u h => by
      cases C with
      | hole => simp [Ctx.fill] at h; simp [h]
      | app => simp [Ctx.fill] at h⟩
  | happ f ts ih =>
    let Lf : Term F → List (Ctx F × Term F) := fun t =>
      if h : ∃ L : List (Ctx F × Term F), ∀ C u, t = C.fill u → (C, u) ∈ L then
        Classical.choose h else []
    refine ⟨(.hole, .app f ts) :: (splits ts).flatMap (fun (pre, t, post) =>
      (Lf t).map fun (C, u) => (.app f pre C post, u)), fun C u h => ?_⟩
    cases C with
    | hole => simp [Ctx.fill] at h; simp [h]
    | app g pre C post =>
      simp only [Ctx.fill, Term.app.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hm : C.fill u ∈ pre ++ C.fill u :: post := by simp
      have hL : (C, u) ∈ Lf (C.fill u) := by
        simp only [Lf, ih _ hm, dite_true]
        exact Classical.choose_spec (ih _ hm) C u rfl
      simp only [List.mem_cons, List.mem_flatMap, List.mem_map]
      refine Or.inr ⟨(pre, C.fill u, post), mem_splits _ _ _, (C, u), hL, rfl⟩

/-! ### Infinite runs -/

/-- An infinite run of the saturation in which every step adds something new. -/
structure Run (R : RewriteSystem F) (ch : RecipeChoice F) (sig : Signature F) where
  ϕ : Frame F
  s : Nat → KB F
  init : Init ch sig ϕ (s 0)
  step : ∀ i, SatStep R ch (s i) (s (i + 1))
  new : ∀ i, ¬ KB.Subsumed (s (i + 1)) (s i)

namespace Run

variable {R : RewriteSystem F} {ch : RecipeChoice F} {sig : Signature F} (ρ : Run R ch sig)

/-- Step `j` adds the deduction fact `d`. -/
def AddD (j : Nat) (d : DFact F) : Prop := ρ.s (j + 1) = ⟨d :: (ρ.s j).facts, (ρ.s j).eqs⟩

/-- Step `j` adds the equational fact `e`. -/
def AddE (j : Nat) (e : EFact F) : Prop := ρ.s (j + 1) = ⟨(ρ.s j).facts, e :: (ρ.s j).eqs⟩

theorem reach (j : Nat) : SatStar R ch (ρ.s 0) (ρ.s j) := by
  induction j with
  | zero => exact .refl _
  | succ j ih => exact .tail ih (ρ.step j)

theorem wf (j : Nat) : (ρ.s j).WF := reachable_wf ρ.init (ρ.reach j)

theorem step_upd {kb kb' : KB F} (h : SatStep R ch kb kb') :
    (∃ f, Update ch kb f kb') ∨ (∃ e, kb' = ⟨kb.facts, e :: kb.eqs⟩) := by
  cases h with
  | narrowing _ _ _ _ _ _ _ _ _ _ _ _ _ hu => exact Or.inl ⟨_, hu⟩
  | fSolving _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu => exact Or.inl ⟨_, hu⟩
  | unifying => exact Or.inr ⟨_, rfl⟩
  | eSolving => exact Or.inr ⟨_, rfl⟩

theorem add (j : Nat) : (∃ d, ρ.AddD j d) ∨ (∃ e, ρ.AddE j e) := by
  rcases step_upd (ρ.step j) with ⟨f, hu⟩ | ⟨e, he⟩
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

theorem AddD.new {j : Nat} {d : DFact F} (h : ρ.AddD j d) :
    ∀ g ∈ (ρ.s j).facts, ¬ DFact.Equiv g d := by
  intro g hg he
  refine ρ.new j ⟨fun f hf => ?_, fun e he' => ?_⟩
  · rw [h] at hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact ⟨g, hg, he⟩
    · exact ⟨f, hf, .refl f⟩
  · rw [h] at he'; exact ⟨e, he', .refl e⟩

theorem AddE.new {j : Nat} {e : EFact F} (h : ρ.AddE j e) :
    ∀ g ∈ (ρ.s j).eqs, ¬ EFact.Equiv g e := by
  intro g hg he
  refine ρ.new j ⟨fun f hf => ?_, fun e' he' => ?_⟩
  · rw [h] at hf; exact ⟨f, hf, .refl f⟩
  · rw [h] at he'
    rcases List.mem_cons.1 he' with rfl | he'
    · exact ⟨g, hg, he⟩
    · exact ⟨e', he', .refl e'⟩

theorem succ_facts (j : Nat) {g : DFact F} (hg : g ∈ (ρ.s j).facts) : g ∈ (ρ.s (j + 1)).facts := by
  rcases ρ.add j with ⟨d, h⟩ | ⟨e, h⟩ <;> rw [h]
  · exact List.mem_cons_of_mem _ hg
  · exact hg

theorem succ_eqs (j : Nat) {g : EFact F} (hg : g ∈ (ρ.s j).eqs) : g ∈ (ρ.s (j + 1)).eqs := by
  rcases ρ.add j with ⟨d, h⟩ | ⟨e, h⟩ <;> rw [h]
  · exact hg
  · exact List.mem_cons_of_mem _ hg

theorem facts_mono {i j : Nat} (hij : i ≤ j) {g : DFact F} (hg : g ∈ (ρ.s i).facts) :
    g ∈ (ρ.s j).facts := by
  induction hij with
  | refl => exact hg
  | step _ ih => exact ρ.succ_facts _ ih

theorem eqs_mono {i j : Nat} (hij : i ≤ j) {g : EFact F} (hg : g ∈ (ρ.s i).eqs) :
    g ∈ (ρ.s j).eqs := by
  induction hij with
  | refl => exact hg
  | step _ ih => exact ρ.succ_eqs _ ih

theorem facts_src {N j : Nat} (hN : N ≤ j) {g : DFact F} (hg : g ∈ (ρ.s j).facts) :
    g ∈ (ρ.s N).facts ∨ ∃ i, N ≤ i ∧ i < j ∧ ρ.AddD i g := by
  induction hN with
  | refl => exact Or.inl hg
  | @step j hNj ih =>
    rcases ρ.add j with ⟨d, h⟩ | ⟨e, h⟩
    · have hg' := hg; rw [h] at hg'
      rcases List.mem_cons.1 hg' with rfl | hg'
      · exact Or.inr ⟨j, hNj, by omega, h⟩
      · rcases ih hg' with h1 | ⟨i, h1, h2, h3⟩
        · exact Or.inl h1
        · exact Or.inr ⟨i, h1, by omega, h3⟩
    · have hg' := hg; rw [h] at hg'
      rcases ih hg' with h1 | ⟨i, h1, h2, h3⟩
      · exact Or.inl h1
      · exact Or.inr ⟨i, h1, by omega, h3⟩

theorem eqs_src {N j : Nat} (hN : N ≤ j) {g : EFact F} (hg : g ∈ (ρ.s j).eqs) :
    g ∈ (ρ.s N).eqs ∨ ∃ i, N ≤ i ∧ i < j ∧ ρ.AddE i g := by
  induction hN with
  | refl => exact Or.inl hg
  | @step j hNj ih =>
    rcases ρ.add j with ⟨d, h⟩ | ⟨e, h⟩
    · have hg' := hg; rw [h] at hg'
      rcases ih hg' with h1 | ⟨i, h1, h2, h3⟩
      · exact Or.inl h1
      · exact Or.inr ⟨i, h1, by omega, h3⟩
    · have hg' := hg; rw [h] at hg'
      rcases List.mem_cons.1 hg' with rfl | hg'
      · exact Or.inr ⟨j, hNj, by omega, h⟩
      · rcases ih hg' with h1 | ⟨i, h1, h2, h3⟩
        · exact Or.inl h1
        · exact Or.inr ⟨i, h1, by omega, h3⟩

theorem AddD.mem {j : Nat} {d : DFact F} (h : ρ.AddD j d) : d ∈ (ρ.s (j + 1)).facts := by
  rw [h]; exact List.mem_cons_self ..

theorem AddE.mem {j : Nat} {e : EFact F} (h : ρ.AddE j e) : e ∈ (ρ.s (j + 1)).eqs := by
  rw [h]; exact List.mem_cons_self ..

/-- The deduction facts added along the run are pairwise inequivalent. -/
theorem AddD.inj {i j : Nat} {d d' : DFact F} (hi : ρ.AddD i d) (hj : ρ.AddD j d')
    (he : DFact.Equiv d d') : i = j := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact absurd he (hj.new d (ρ.facts_mono h hi.mem))
  · exact h
  · exact absurd he.symm (hi.new d' (ρ.facts_mono h hj.mem))

theorem AddE.inj {i j : Nat} {e e' : EFact F} (hi : ρ.AddE i e) (hj : ρ.AddE j e')
    (he : EFact.Equiv e e') : i = j := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact absurd he (hj.new e (ρ.eqs_mono h hi.mem))
  · exact h
  · exact absurd he.symm (hi.new e' (ρ.eqs_mono h hj.mem))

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

/-- The deduction fact added at step `j`. -/
noncomputable def itemD (ρ : Run R ch sig) (j : Nat) : DFact F :=
  if h : ∃ d, ρ.AddD j d then Classical.choose h else ⟨.var 0, .var 0, []⟩

/-- The equational fact added at step `j`. -/
noncomputable def itemE (ρ : Run R ch sig) (j : Nat) : EFact F :=
  if h : ∃ e, ρ.AddE j e then Classical.choose h else ⟨.var 0, .var 0, []⟩

theorem AddD.item {j : Nat} {d : DFact F} (h : ρ.AddD j d) : ρ.itemD j = d := by
  have hex : ∃ d, ρ.AddD j d := ⟨d, h⟩
  simp only [itemD, hex, dite_true]
  exact (Classical.choose_spec hex).unique h

theorem AddE.item {j : Nat} {e : EFact F} (h : ρ.AddE j e) : ρ.itemE j = e := by
  have hex : ∃ e, ρ.AddE j e := ⟨e, h⟩
  simp only [itemE, hex, dite_true]
  exact (Classical.choose_spec hex).unique h

/-! #### What each step adds -/

/-- Narrowing at step `j`, on a renaming of `g` at position `C₀` with rule `(l, r)`,
produces `f₀`. -/
def NarrOut (ρ : Run R ch sig) (j : Nat) : DFact F × Ctx F × Term F × Rule F → DFact F → Prop
  | (g, C₀, t₀, (l, r)), f₀ => g ∈ (ρ.s j).facts ∧ g.Sep ∧ g.Solved ∧ g.t = C₀.fill t₀ ∧
      (l, r) ∈ R.rules ∧
      ∃ π σ, Bijective π ∧ IsMGU σ l (t₀.subst (Term.ren π)) ∧
        (∀ z, (g.rename π).Vars z → ¬ l.vars z) ∧
        f₀ = nOut (g.rename π) (C₀.subst (Term.ren π)) r σ ∧ Update ch (ρ.s j) f₀ (ρ.s (j + 1))

/-- F-Solving at step `j`, on a renaming of `x` and a renaming of the solved fact `g`, on the
side condition at position `k`, produces `f₀`. -/
def FSOut (ρ : Run R ch sig) (x : DFact F) (j : Nat) : DFact F × Nat → DFact F → Prop
  | (g, k), f₀ => x ∈ (ρ.s j).facts ∧ x.Sep ∧ g ∈ (ρ.s j).facts ∧ g.Sep ∧ g.Solved ∧
      ∃ (α β : Nat → Nat) (pre post : Side F) (X : Nat) (u : Term F) (σ : Nat → Term F),
        Bijective α ∧ Bijective β ∧ (x.rename α).side = pre ++ (X, u) :: post ∧ pre.length = k ∧
        (∀ p ∈ pre ++ post, p.1 ≠ X) ∧ (∀ y, u ≠ .var y) ∧ IsMGU σ (g.rename β).t u ∧
        (∀ z, (x.rename α).Vars z → ¬ (g.rename β).Vars z) ∧
        f₀ = fsOut (x.rename α) (g.rename β) pre post X σ ∧ Update ch (ρ.s j) f₀ (ρ.s (j + 1))

/-- Unifying at step `j`, on renamings of `x` and `g`, adds `e`. -/
def UnOut (ρ : Run R ch sig) (j : Nat) : DFact F × DFact F → EFact F → Prop
  | (x, g), e => x ∈ (ρ.s j).facts ∧ x.Sep ∧ g ∈ (ρ.s j).facts ∧ g.Sep ∧
      ∃ (α β : Nat → Nat) (σ : Nat → Term F), Bijective α ∧ Bijective β ∧
        IsMGU σ (g.rename β).t (x.rename α).t ∧ (∀ z, (x.rename α).Vars z → ¬ (g.rename β).Vars z) ∧
        e = unOut (x.rename α) (g.rename β) σ ∧ ρ.AddE j e

/-- E-Solving at step `j`, on a renaming of `y` and a renaming of the solved fact `g`, on the
side condition at position `k`, adds `e`. -/
def ESOut (ρ : Run R ch sig) (y : EFact F) (j : Nat) : DFact F × Nat → EFact F → Prop
  | (g, k), e => y ∈ (ρ.s j).eqs ∧ y.Sep ∧ g ∈ (ρ.s j).facts ∧ g.Sep ∧ g.Solved ∧
      ∃ (α β : Nat → Nat) (pre post : Side F) (Y : Nat) (s : Term F) (σ : Nat → Term F),
        Bijective α ∧ Bijective β ∧ (y.rename α).side = pre ++ (Y, s) :: post ∧ pre.length = k ∧
        (∀ p ∈ pre ++ post, p.1 ≠ Y) ∧ (∀ x, s ≠ .var x) ∧ IsMGU σ s (g.rename β).t ∧
        (∀ z, (y.rename α).Vars z → ¬ (g.rename β).Vars z) ∧
        e = esOut (y.rename α) (g.rename β) pre post Y σ ∧ ρ.AddE j e

theorem NarrOut.unique {j j' : Nat} {a : DFact F × Ctx F × Term F × Rule F} {f₀ f₀' : DFact F}
    (h : ρ.NarrOut j a f₀) (h' : ρ.NarrOut j' a f₀') : DFact.Equiv f₀ f₀' := by
  obtain ⟨g, C₀, t₀, l, r⟩ := a
  obtain ⟨_, hgs, _, hgt, hlr, π, σ, hπ, hσ, hd, rfl, _⟩ := h
  obtain ⟨_, _, _, _, _, π', σ', hπ', hσ', hd', rfl, _⟩ := h'
  exact narrowing_unique hgs hgt (R.varsRhs _ hlr) hπ hσ hd hπ' hσ' hd'

theorem NarrOut.upd {j : Nat} {a : DFact F × Ctx F × Term F × Rule F} {f₀ : DFact F}
    (h : ρ.NarrOut j a f₀) : Update ch (ρ.s j) f₀ (ρ.s (j + 1)) := by
  obtain ⟨g, C₀, t₀, l, r⟩ := a
  exact h.2.2.2.2.2.choose_spec.choose_spec.2.2.2.2

theorem NarrOut.idx {j : Nat} {a : DFact F × Ctx F × Term F × Rule F} {f₀ : DFact F}
    (h : ρ.NarrOut j a f₀) : a.1 ∈ (ρ.s j).facts ∧ a.1.t = a.2.1.fill a.2.2.1 ∧
      a.2.2.2 ∈ R.rules ∧ a.1.Solved := by
  obtain ⟨g, C₀, t₀, l, r⟩ := a
  exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.1⟩

theorem FSOut.unique {x : DFact F} {j j' : Nat} {a : DFact F × Nat} {f₀ f₀' : DFact F}
    (h : ρ.FSOut x j a f₀) (h' : ρ.FSOut x j' a f₀') : DFact.Equiv f₀ f₀' := by
  obtain ⟨g, k⟩ := a
  obtain ⟨_, hxs, _, hgs, _, α, β, pre, post, X, u, σ, hα, hβ, hside, hk, _, _, hσ, hd, rfl, _⟩ := h
  obtain ⟨_, _, _, _, _, α', β', pre', post', X', u', σ', hα', hβ', hside', hk', _, _, hσ', hd',
    rfl, _⟩ := h'
  exact fSolving_unique hxs hgs hα hβ hside hσ hd hα' hβ' hside' hσ' hd' (hk.trans hk'.symm)

theorem FSOut.upd {x : DFact F} {j : Nat} {a : DFact F × Nat} {f₀ : DFact F}
    (h : ρ.FSOut x j a f₀) : Update ch (ρ.s j) f₀ (ρ.s (j + 1)) := by
  obtain ⟨g, k⟩ := a
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hu⟩ := h
  exact hu

theorem FSOut.idx {x : DFact F} {j : Nat} {a : DFact F × Nat} {f₀ : DFact F}
    (h : ρ.FSOut x j a f₀) : x ∈ (ρ.s j).facts ∧ a.1 ∈ (ρ.s j).facts ∧ a.2 < x.side.length := by
  obtain ⟨g, k⟩ := a
  obtain ⟨hx, _, hg, _, _, α, _, pre, post, _, _, _, _, _, hside, hk, _⟩ := h
  refine ⟨hx, hg, ?_⟩
  have := congrArg List.length hside
  simp [DFact.rename, Side.rename] at this
  simp only; omega

theorem FSOut.inst {x : DFact F} {j : Nat} {a : DFact F × Nat} {f₀ : DFact F}
    (h : ρ.FSOut x j a f₀) : ∃ α, Bijective α ∧ FSolvingInstance (ρ.s j) (x.rename α) f₀ := by
  obtain ⟨g, k⟩ := a
  obtain ⟨hx, _, hg, _, hgs, α, β, pre, post, X, u, σ, hα, hβ, hside, _, hX, hu, hσ, hd, rfl, _⟩ := h
  exact ⟨α, hα, g.rename β, pre, post, X, u, σ, ⟨x, hx, α, hα, rfl⟩, ⟨g, hg, β, hβ, rfl⟩,
    Side.solved_rename' hgs β, hside, hX, hu, hσ, hd, rfl⟩

theorem UnOut.unique {j j' : Nat} {a : DFact F × DFact F} {e e' : EFact F}
    (h : ρ.UnOut j a e) (h' : ρ.UnOut j' a e') : EFact.Equiv e e' := by
  obtain ⟨x, g⟩ := a
  obtain ⟨_, hxs, _, hgs, α, β, σ, hα, hβ, hσ, hd, rfl, _⟩ := h
  obtain ⟨_, _, _, _, α', β', σ', hα', hβ', hσ', hd', rfl, _⟩ := h'
  exact unifying_unique hxs hgs hα hβ hσ hd hα' hβ' hσ' hd'

theorem UnOut.add {j : Nat} {a : DFact F × DFact F} {e : EFact F} (h : ρ.UnOut j a e) :
    ρ.AddE j e := by
  obtain ⟨x, g⟩ := a
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h⟩ := h
  exact h

theorem UnOut.idx {j : Nat} {a : DFact F × DFact F} {e : EFact F} (h : ρ.UnOut j a e) :
    a.1 ∈ (ρ.s j).facts ∧ a.2 ∈ (ρ.s j).facts := by
  obtain ⟨x, g⟩ := a
  exact ⟨h.1, h.2.2.1⟩

theorem ESOut.unique {y : EFact F} {j j' : Nat} {a : DFact F × Nat} {e e' : EFact F}
    (h : ρ.ESOut y j a e) (h' : ρ.ESOut y j' a e') : EFact.Equiv e e' := by
  obtain ⟨g, k⟩ := a
  obtain ⟨_, hys, _, hgs, _, α, β, pre, post, Y, s, σ, hα, hβ, hside, hk, _, _, hσ, hd, rfl, _⟩ := h
  obtain ⟨_, _, _, _, _, α', β', pre', post', Y', s', σ', hα', hβ', hside', hk', _, _, hσ', hd',
    rfl, _⟩ := h'
  exact eSolving_unique hys hgs hα hβ hside hσ hd hα' hβ' hside' hσ' hd' (hk.trans hk'.symm)

theorem ESOut.add {y : EFact F} {j : Nat} {a : DFact F × Nat} {e : EFact F}
    (h : ρ.ESOut y j a e) : ρ.AddE j e := by
  obtain ⟨g, k⟩ := a
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := h
  exact h

theorem ESOut.idx {y : EFact F} {j : Nat} {a : DFact F × Nat} {e : EFact F}
    (h : ρ.ESOut y j a e) : y ∈ (ρ.s j).eqs ∧ a.1 ∈ (ρ.s j).facts ∧ a.2 < y.side.length := by
  obtain ⟨g, k⟩ := a
  obtain ⟨hy, _, hg, _, _, α, _, pre, post, _, _, _, _, _, hside, hk, _⟩ := h
  refine ⟨hy, hg, ?_⟩
  have := congrArg List.length hside
  simp [EFact.rename, Side.rename] at this
  simp only; omega

theorem ESOut.inst {y : EFact F} {j : Nat} {a : DFact F × Nat} {e : EFact F}
    (h : ρ.ESOut y j a e) : ∃ α, Bijective α ∧ ESolvingInstance (ρ.s j) (y.rename α) e := by
  obtain ⟨g, k⟩ := a
  obtain ⟨hy, _, hg, _, hgs, α, β, pre, post, Y, s, σ, hα, hβ, hside, _, hY, hs, hσ, hd, rfl, _⟩ := h
  exact ⟨α, hα, g.rename β, pre, post, Y, s, σ, ⟨y, hy, α, hα, rfl⟩, ⟨g, hg, β, hβ, rfl⟩,
    Side.solved_rename' hgs β, hside, hY, hs, hσ, hd, rfl⟩

variable (ρ)

/-- Every step is an instance of one of the four rules. -/
theorem step_src (j : Nat) :
    (∃ a f₀, ρ.NarrOut j a f₀) ∨ (∃ x a f₀, ρ.FSOut x j a f₀) ∨ (∃ a e, ρ.UnOut j a e) ∨
      (∃ y a e, ρ.ESOut y j a e) := by
  have hwf := ρ.wf j
  have h := ρ.step j
  generalize hk : ρ.s j = kb at h
  generalize hk' : ρ.s (j + 1) = kb' at h
  cases h with
  | narrowing f hf hs C t hft htv l r hlr σ hσ hdisj hu =>
    subst hk hk'
    obtain ⟨g, hg, π, hπ, rfl⟩ := hf
    obtain ⟨C₀, t₀, hgt, rfl, rfl⟩ := fill_ren_decomp C g.t t hft
    exact Or.inl ⟨(g, C₀, t₀, (l, r)), _, hg, hwf.sepD g hg, Side.solved_rename hs, hgt, hlr, π, σ,
      hπ, hσ, hdisj, rfl, hu⟩
  | fSolving f₁ f₂ h₁ h₂ hs₂ pre post X u hside hX huv σ hσ hdisj hu =>
    subst hk hk'
    obtain ⟨x, hx, α, hα, rfl⟩ := h₁
    obtain ⟨g, hg, β, hβ, rfl⟩ := h₂
    exact Or.inr (Or.inl ⟨x, (g, pre.length), _, hx, hwf.sepD x hx, hg, hwf.sepD g hg,
      Side.solved_rename hs₂, α, β, pre, post, X, u, σ, hα, hβ, hside, rfl, hX, huv, hσ, hdisj,
      rfl, hu⟩)
  | unifying f₁ f₂ h₁ h₂ hs₁ hs₂ σ hσ hdisj =>
    subst hk
    obtain ⟨x, hx, α, hα, rfl⟩ := h₁
    obtain ⟨g, hg, β, hβ, rfl⟩ := h₂
    exact Or.inr (Or.inr (Or.inl ⟨(x, g), _, hx, hwf.sepD x hx, hg, hwf.sepD g hg, α, β, σ, hα,
      hβ, hσ, hdisj, rfl, hk'⟩))
  | eSolving e f he hf hs pre post Y s hside hY hsv σ hσ hdisj =>
    subst hk
    obtain ⟨y, hy, α, hα, rfl⟩ := he
    obtain ⟨g, hg, β, hβ, rfl⟩ := hf
    exact Or.inr (Or.inr (Or.inr ⟨y, (g, pre.length), _, hy, hwf.sepE y hy, hg, hwf.sepD g hg,
      Side.solved_rename hs, α, β, pre, post, Y, s, σ, hα, hβ, hside, rfl, hY, hsv, hσ, hdisj,
      rfl, hk'⟩))

/-! #### Index sets -/

/-- The decompositions `C[u]` of a term. -/
noncomputable def _root_.CK.decomps (t : Term F) : List (Ctx F × Term F) :=
  Classical.choose (decomp_finite t)

theorem _root_.CK.mem_decomps {t u : Term F} {C : Ctx F} (h : t = C.fill u) : (C, u) ∈ decomps t :=
  Classical.choose_spec (decomp_finite t) C u h

/-- Possible narrowing steps on the facts of `Fs`. -/
noncomputable def _root_.CK.narrIdx (R : RewriteSystem F) (Fs : List (DFact F)) :
    List (DFact F × Ctx F × Term F × Rule F) :=
  Fs.flatMap fun g => (decomps g.t).flatMap fun ct => R.rules.map fun lr => (g, ct.1, ct.2, lr)

theorem _root_.CK.mem_narrIdx {Fs : List (DFact F)} {a : DFact F × Ctx F × Term F × Rule F}
    (h1 : a.1 ∈ Fs) (h2 : a.1.t = a.2.1.fill a.2.2.1) (h3 : a.2.2.2 ∈ R.rules) :
    a ∈ narrIdx R Fs := by
  obtain ⟨g, C₀, t₀, lr⟩ := a
  simp only [narrIdx, List.mem_flatMap, List.mem_map]
  exact ⟨g, h1, (C₀, t₀), mem_decomps h2, lr, h3, rfl⟩

def _root_.CK.pairIdx {α : Type} (Fs : List α) (n : Nat) : List (α × Nat) :=
  Fs.flatMap fun g => (List.range n).map fun k => (g, k)

theorem _root_.CK.mem_pairIdx {α : Type} {Fs : List α} {n : Nat} {a : α × Nat} (h1 : a.1 ∈ Fs)
    (h2 : a.2 < n) : a ∈ pairIdx Fs n := by
  obtain ⟨g, k⟩ := a
  simp only [pairIdx, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨g, h1, k, h2, rfl⟩

/-! #### Phase 1: solved deduction facts -/

/-- Only finitely many solved deduction facts are added. -/
theorem solved_bound (Q : Frame F → List (Proj F))
    (h1 : ∀ ϕ kb₀ kb, Init ch sig ϕ kb₀ → SatStar R ch kb₀ kb →
      ∀ f ∈ kb.facts, f.Solved → ∃ q ∈ Q ϕ, Proj.Equiv q f.proj) :
    ∃ N, ∀ j d, ρ.AddD j d → d.Solved → j < N := by
  have key : ∀ q i j d d', i < j → ρ.AddD i d → d.Solved → Proj.Equiv q d.proj → ρ.AddD j d' →
      d'.Solved → Proj.Equiv q d'.proj → False := by
    intro q i j d d' hij hi hs hq hj hs' hq'
    have hmem := ρ.facts_mono hij hi.mem
    have hgen := gen_of_proj hmem hs ((ρ.wf j).distinct d hmem) (hq.symm.trans hq')
    obtain ⟨f₀, hu⟩ : ∃ f₀, Update ch (ρ.s j) f₀ (ρ.s (j + 1)) := by
      rcases step_upd (ρ.step j) with h | ⟨e, he⟩
      · exact h
      · exact (not_AddD_AddE hj he).elim
    rcases upd_D hu hj with ⟨_, hng⟩ | ⟨hns, rfl⟩
    · exact hng hgen
    · exact hns hs'
  obtain ⟨N, hN⟩ := count_bound (Q ρ.ϕ) (fun j => ∃ d, ρ.AddD j d ∧ d.Solved)
    (fun q j => ∃ d, ρ.AddD j d ∧ d.Solved ∧ Proj.Equiv q d.proj)
    (by
      rintro j ⟨d, h, hs⟩
      obtain ⟨q, hq, he⟩ := h1 _ _ _ ρ.init (ρ.reach (j + 1)) d h.mem hs
      exact ⟨q, hq, d, h, hs, he⟩)
    (by
      rintro q j j' ⟨d, hj, hs, hq⟩ ⟨d', hj', hs', hq'⟩
      rcases Nat.lt_trichotomy j j' with h | h | h
      · exact (key q j j' d d' h hj hs hq hj' hs' hq').elim
      · exact h
      · exact (key q j' j d' d h hj' hs' hq' hj hs hq).elim)
  exact ⟨N, fun j d h hs => hN j ⟨d, h, hs⟩⟩

/-! #### Phase 2: deduction facts -/

/-- Afterwards, only finitely many (unsolved) deduction facts are added. -/
theorem ded_bound {α : Type} (mf : DFact F → α) {ltf : α → α → Prop} (hwf : WellFounded ltf)
    (hmf : ∀ f π, Bijective π → mf (f.rename π) = mf f)
    (h2 : ∀ ϕ kb₀ kb, Init ch sig ϕ kb₀ → SatStar R ch kb₀ kb →
      ∀ f₁ f₀, FSolvingInstance kb f₁ f₀ → ltf (mf f₀) (mf f₁))
    {N : Nat} (hN : ∀ j d, ρ.AddD j d → d.Solved → j < N) :
    ∃ N2, ∀ j d, ρ.AddD j d → j < N2 := by
  let S := (ρ.s N).facts
  have hS : ∀ j g, N ≤ j → g ∈ (ρ.s j).facts → g.Solved → g ∈ S := by
    intro j g hj hg hs
    rcases ρ.facts_src hj hg with h | ⟨i, hi, _, hi'⟩
    · exact h
    · exact absurd (hN i g hi' hs) (by omega)
  -- a deduction fact added after `N` is not solved
  have hD : ∀ j d f₀, N ≤ j → Update ch (ρ.s j) f₀ (ρ.s (j + 1)) → ρ.AddD j d → d = f₀ := by
    intro j d f₀ hj hu hd
    rcases upd_D hu hd with ⟨hs, _⟩ | ⟨_, h⟩
    · exact absurd (hN j d hd hs) (by omega)
    · exact h
  obtain ⟨B, hB⟩ := forest_bound ρ.itemD (fun j => N ≤ j ∧ ∃ d, ρ.AddD j d)
    (fun j => N ≤ j ∧ ∃ a d, ρ.NarrOut j a d ∧ ρ.AddD j d) S
    (fun x j => N ≤ j ∧ ∃ a d, ρ.FSOut x j a d ∧ ρ.AddD j d) mf hwf
    (count_bound (narrIdx R S) _ (fun a j => ∃ d, ρ.NarrOut j a d ∧ ρ.AddD j d)
      (by
        rintro j ⟨hj, a, d, h, hd⟩
        obtain ⟨h1, h2, h3, hgs⟩ := h.idx
        exact ⟨_, mem_narrIdx (hS j _ hj h1 hgs) h2 h3, d, h, hd⟩)
      (by
        rintro a j j' ⟨d, h, hd⟩ ⟨d', h', hd'⟩
        exact hd.inj hd' (h.unique h')))
    (fun x => count_bound (pairIdx S x.side.length) _ (fun a j => ∃ d, ρ.FSOut x j a d ∧ ρ.AddD j d)
      (by
        rintro j ⟨hj, a, d, h, hd⟩
        obtain ⟨_, h2, h3⟩ := h.idx
        obtain ⟨g, k⟩ := a
        have hgs : g.Solved := h.2.2.2.2.1
        exact ⟨_, mem_pairIdx (hS j g hj h2 hgs) h3, d, h, hd⟩)
      (by
        rintro a j j' ⟨d, h, hd⟩ ⟨d', h', hd'⟩
        exact hd.inj hd' (h.unique h')))
    (by
      rintro x j ⟨_, a, d, h, hd⟩
      rw [hd.item]
      obtain ⟨α, hα, hi⟩ := h.inst
      have := h2 _ _ _ ρ.init (ρ.reach j) _ _ hi
      rwa [hmf x α hα] at this)
    (by
      rintro j ⟨hj, d, hd⟩
      rcases ρ.step_src j with ⟨a, f₀, h⟩ | ⟨x, a, f₀, h⟩ | ⟨a, e, h⟩ | ⟨y, a, e, h⟩
      · obtain rfl := hD j d f₀ hj h.upd hd
        exact Or.inl ⟨hj, a, d, h, hd⟩
      · obtain rfl := hD j d f₀ hj h.upd hd
        rcases ρ.facts_src hj h.idx.1 with hx | ⟨i, hi, hij, hi'⟩
        · exact Or.inr (Or.inl ⟨x, hx, hj, a, d, h, hd⟩)
        · exact Or.inr (Or.inr ⟨i, hij, ⟨hi, x, hi'⟩, by rw [hi'.item]; exact ⟨hj, a, d, h, hd⟩⟩)
      · exact (not_AddD_AddE hd h.add).elim
      · exact (not_AddD_AddE hd h.add).elim)
  refine ⟨N + B, fun j d hd => ?_⟩
  by_cases hj : N ≤ j
  · have := hB j ⟨hj, d, hd⟩; omega
  · omega

/-! #### Phase 3: equational facts -/

/-- Once no more deduction facts are added, only finitely many equational facts are. -/
theorem eq_bound (huni : Uniform ch) {β : Type} (me : EFact F → β) {lte : β → β → Prop}
    (hwe : WellFounded lte) (hme : ∀ e π, Bijective π → me (e.rename π) = me e)
    (h3 : ∀ ϕ kb₀ kb, Init ch sig ϕ kb₀ → SatStar R ch kb₀ kb →
      ∀ e₁ e₀, ESolvingInstance kb e₁ e₀ → lte (me e₀) (me e₁))
    {N2 : Nat} (hN2 : ∀ j d, ρ.AddD j d → j < N2) :
    ∃ N3, ∀ j e, ρ.AddE j e → j < N3 := by
  let Fs := (ρ.s N2).facts
  have hFs : ∀ j, N2 ≤ j → (ρ.s j).facts = Fs := by
    intro j hj
    induction hj with
    | refl => rfl
    | @step j hj ih =>
      rcases ρ.add j with ⟨d, h⟩ | ⟨e, h⟩
      · have : N2 ≤ j := hj
        exact absurd (hN2 j d h) (by omega)
      · rw [h]; exact ih
  -- the three kinds of roots
  let RA := fun j => N2 ≤ j ∧ ∃ a f₀, ρ.NarrOut j a f₀ ∧ ρ.AddE j (redEq ch Fs f₀)
  let RB := fun j => N2 ≤ j ∧ ∃ x a f₀, ρ.FSOut x j a f₀ ∧ ρ.AddE j (redEq ch Fs f₀)
  let RC := fun j => N2 ≤ j ∧ ∃ a e, ρ.UnOut j a e
  obtain ⟨BA, hBA⟩ := count_bound (narrIdx R Fs) RA
    (fun a j => ∃ f₀, ρ.NarrOut j a f₀ ∧ ρ.AddE j (redEq ch Fs f₀))
    (by
      rintro j ⟨hj, a, f₀, h, he⟩
      obtain ⟨h1, h2, h3, _⟩ := h.idx
      rw [hFs j hj] at h1
      exact ⟨a, mem_narrIdx h1 h2 h3, f₀, h, he⟩)
    (by
      rintro a j j' ⟨f₀, h, he⟩ ⟨f₀', h', he'⟩
      exact he.inj he' (redEq_equiv huni Fs (h.unique h')))
  obtain ⟨BB, hBB⟩ := count_bound (Fs.flatMap fun x => (pairIdx Fs x.side.length).map fun a =>
      (x, a)) RB
    (fun b j => ∃ f₀, ρ.FSOut b.1 j b.2 f₀ ∧ ρ.AddE j (redEq ch Fs f₀))
    (by
      rintro j ⟨hj, x, a, f₀, h, he⟩
      obtain ⟨h1, h2, h3⟩ := h.idx
      rw [hFs j hj] at h1 h2
      refine ⟨(x, a), ?_, f₀, h, he⟩
      simp only [List.mem_flatMap, List.mem_map]
      exact ⟨x, h1, a, mem_pairIdx h2 h3, rfl⟩)
    (by
      rintro ⟨x, a⟩ j j' ⟨f₀, h, he⟩ ⟨f₀', h', he'⟩
      exact he.inj he' (redEq_equiv huni Fs (h.unique h')))
  obtain ⟨BC, hBC⟩ := count_bound (Fs.flatMap fun x => Fs.map fun g => (x, g)) RC
    (fun a j => ∃ e, ρ.UnOut j a e)
    (by
      rintro j ⟨hj, a, e, h⟩
      obtain ⟨h1, h2⟩ := h.idx
      rw [hFs j hj] at h1 h2
      refine ⟨a, ?_, e, h⟩
      obtain ⟨x, g⟩ := a
      simp only [List.mem_flatMap, List.mem_map]
      exact ⟨x, h1, g, h2, rfl⟩)
    (by
      rintro a j j' ⟨e, h⟩ ⟨e', h'⟩
      exact h.add.inj h'.add (h.unique h'))
  obtain ⟨B, hB⟩ := forest_bound ρ.itemE (fun j => N2 ≤ j ∧ ∃ e, ρ.AddE j e)
    (fun j => RA j ∨ RB j ∨ RC j) (ρ.s N2).eqs
    (fun y j => N2 ≤ j ∧ ∃ a e, ρ.ESOut y j a e) me hwe
    ⟨BA + BB + BC, by
      rintro j (h | h | h)
      · have := hBA j h; omega
      · have := hBB j h; omega
      · have := hBC j h; omega⟩
    (fun y => count_bound (pairIdx Fs y.side.length) _ (fun a j => ∃ e, ρ.ESOut y j a e)
      (by
        rintro j ⟨hj, a, e, h⟩
        obtain ⟨_, h2, h3⟩ := h.idx
        rw [hFs j hj] at h2
        exact ⟨a, mem_pairIdx h2 h3, e, h⟩)
      (by
        rintro a j j' ⟨e, h⟩ ⟨e', h'⟩
        exact h.add.inj h'.add (h.unique h')))
    (by
      rintro y j ⟨_, a, e, h⟩
      rw [h.add.item]
      obtain ⟨α, hα, hi⟩ := h.inst
      have := h3 _ _ _ ρ.init (ρ.reach j) _ _ hi
      rwa [hme y α hα] at this)
    (by
      rintro j ⟨hj, e, he⟩
      rcases ρ.step_src j with ⟨a, f₀, h⟩ | ⟨x, a, f₀, h⟩ | ⟨a, e', h⟩ | ⟨y, a, e', h⟩
      · have := upd_E h.upd he
        rw [hFs j hj] at this; subst this
        exact Or.inl (Or.inl ⟨hj, a, f₀, h, he⟩)
      · have := upd_E h.upd he
        rw [hFs j hj] at this; subst this
        exact Or.inl (Or.inr (Or.inl ⟨hj, x, a, f₀, h, he⟩))
      · exact Or.inl (Or.inr (Or.inr ⟨hj, a, e', h⟩))
      · obtain rfl := he.unique h.add
        rcases ρ.eqs_src hj h.idx.1 with hy | ⟨i, hi, hij, hi'⟩
        · exact Or.inr (Or.inl ⟨y, hy, hj, a, e, h⟩)
        · exact Or.inr (Or.inr ⟨i, hij, ⟨hi, y, hi'⟩, by rw [hi'.item]; exact ⟨hj, a, e, h⟩⟩))
  refine ⟨N2 + B, fun j e he => ?_⟩
  by_cases hj : N2 ≤ j
  · have := hB j ⟨hj, e, he⟩; omega
  · omega

end Run

/-- **Proposition 3** (generic termination).  The saturation terminates if `⊕` is uniform
and there are a function `Q` and measures `m_f`, `m_e` (invariant under renaming) with
well-founded orders `<_f`, `<_e` such that, for every `(F, E)` with `Init(ϕ) =⇒* (F, E)`:

1. the projections of the solved deduction facts of `F` are in the finite set `Q(ϕ)`;
2. `m_f(f₀) <_f m_f(f₁)` where `f₀, f₁` are as in rule F-Solving;
3. `m_e(f₀) <_e m_e(f₁)` where `f₀, f₁` are as in rule E-Solving. -/
theorem proposition3 (R : RewriteSystem F) (ch : RecipeChoice F) (sig : Signature F)
    (huni : Uniform ch)
    {α β : Type} (Q : Frame F → List (Proj F)) (mf : DFact F → α) (me : EFact F → β)
    (ltf : α → α → Prop) (lte : β → β → Prop) (hwf : WellFounded ltf) (hwe : WellFounded lte)
    (hmf : ∀ f π, Bijective π → mf (f.rename π) = mf f)
    (hme : ∀ e π, Bijective π → me (e.rename π) = me e)
    (h1 : ∀ ϕ kb₀ kb, Init ch sig ϕ kb₀ → SatStar R ch kb₀ kb →
      ∀ f ∈ kb.facts, f.Solved → ∃ q ∈ Q ϕ, Proj.Equiv q f.proj)
    (h2 : ∀ ϕ kb₀ kb, Init ch sig ϕ kb₀ → SatStar R ch kb₀ kb →
      ∀ f₁ f₀, FSolvingInstance kb f₁ f₀ → ltf (mf f₀) (mf f₁))
    (h3 : ∀ ϕ kb₀ kb, Init ch sig ϕ kb₀ → SatStar R ch kb₀ kb →
      ∀ e₁ e₀, ESolvingInstance kb e₁ e₀ → lte (me e₀) (me e₁)) :
    SatTerminates R ch sig := by
  rintro ϕ kb₀ hinit ⟨s, hs0, hs⟩
  let ρ : Run R ch sig := ⟨ϕ, s, hs0 ▸ hinit, fun i => (hs i).1, fun i => (hs i).2⟩
  obtain ⟨N, hN⟩ := ρ.solved_bound Q h1
  obtain ⟨N2, hN2⟩ := ρ.ded_bound mf hwf hmf h2 hN
  obtain ⟨N3, hN3⟩ := ρ.eq_bound huni me hwe hme h3 hN2
  rcases ρ.add (N2 + N3) with ⟨d, h⟩ | ⟨e, h⟩
  · have := hN2 _ _ h; omega
  · have := hN3 _ _ h; omega

end CK
