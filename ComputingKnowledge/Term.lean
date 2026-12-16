/-!
# Section 2.1 — Term algebras

Ciobâcă, Delaune, Kremer: *Computing knowledge in security protocols under
convergent equational theories* (J. Automated Reasoning, 2012).

Terms are built from a signature `F` over three kinds of atoms:
names `N`, variables `X` and parameters `P`.  All three are indexed by `Nat`,
which gives us infinitely many of each.

As in the paper, recipe variables (`X, Y, …`) and term variables (`x, y, …`)
live in the same set `X` of variables.
-/

namespace CK

/-- Atoms: names (`a, b, k, …`), variables (`x, y, X, Y, …`) and parameters (`w₁, w₂, …`). -/
inductive Atom where
  | name  : Nat → Atom
  | var   : Nat → Atom
  | param : Nat → Atom
  deriving DecidableEq, Repr

/-- `T(F, A)`: terms over the function symbols `F`. -/
inductive Term (F : Type) where
  | atom : Atom → Term F
  | app  : F → List (Term F) → Term F
  deriving Repr

variable {F : Type}

namespace Term

@[match_pattern] abbrev name (n : Nat) : Term F := atom (.name n)
@[match_pattern] abbrev var (x : Nat) : Term F := atom (.var x)
@[match_pattern] abbrev param (w : Nat) : Term F := atom (.param w)

/-- Structural induction on terms, with a membership hypothesis for the arguments. -/
theorem ind {P : Term F → Prop} (ha : ∀ a, P (atom a))
    (happ : ∀ f ts, (∀ t ∈ ts, P t) → P (app f ts)) : ∀ t, P t
  | atom a => ha a
  | app f ts => happ f ts fun t _ => ind ha happ t

/-- `Occ a t`: the atom `a` occurs in `t`. -/
inductive Occ (a : Atom) : Term F → Prop
  | here : Occ a (atom a)
  | arg {f ts t} : t ∈ ts → Occ a t → Occ a (app f ts)

@[simp] theorem occ_atom {a b : Atom} : Occ a (atom b : Term F) ↔ a = b := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .here

@[simp] theorem occ_app {a : Atom} {f : F} {ts} : Occ a (app f ts) ↔ ∃ t ∈ ts, Occ a t := by
  constructor
  · intro h; cases h with | arg h1 h2 => exact ⟨_, h1, h2⟩
  · rintro ⟨t, h1, h2⟩; exact .arg h1 h2

/-- `var(t)` -/
def vars (t : Term F) (x : Nat) : Prop := Occ (.var x) t
/-- `fn(t)` -/
def names (t : Term F) (n : Nat) : Prop := Occ (.name n) t
/-- parameters of `t` -/
def params (t : Term F) (w : Nat) : Prop := Occ (.param w) t

/-- `t ∈ T(F, N)`: no variables and no parameters. -/
def Ground (t : Term F) : Prop := ∀ a, Occ a t → ∃ n, a = .name n

/-- `t` only contains variables, i.e. `t ∈ T(F, X)`. -/
def OnlyVars (t : Term F) : Prop := ∀ a, Occ a t → ∃ x, a = .var x

/-- Simultaneous replacement of atoms by terms.  Substitutions, replacements of
parameters by the messages of a frame, renamings of names, … are all instances. -/
def bind (σ : Atom → Term F) : Term F → Term F
  | atom a => σ a
  | app f ts => app f (ts.map fun t => bind σ t)

@[simp] theorem bind_atom (σ : Atom → Term F) (a : Atom) : bind σ (atom a) = σ a := by
  simp [bind]
@[simp] theorem bind_app (σ : Atom → Term F) f ts :
    bind σ (app f ts) = app f (ts.map (bind σ)) := by
  simp [bind]

theorem bind_bind (σ τ : Atom → Term F) (t : Term F) :
    (t.bind σ).bind τ = t.bind (fun a => (σ a).bind τ) := by
  induction t using Term.ind with
  | ha a => simp
  | happ f ts ih =>
    simp only [bind_app, List.map_map, app.injEq, true_and]
    exact List.map_congr_left (fun t ht => by simpa using ih t ht)

theorem bind_congr {σ τ : Atom → Term F} {t : Term F} (h : ∀ a, Occ a t → σ a = τ a) :
    t.bind σ = t.bind τ := by
  induction t using Term.ind with
  | ha a => simpa using h a .here
  | happ f ts ih =>
    simp only [bind_app, app.injEq, true_and]
    exact List.map_congr_left fun t ht => ih t ht fun a ha => h a (.arg ht ha)

theorem bind_id (t : Term F) : t.bind atom = t := by
  induction t using Term.ind with
  | ha a => simp
  | happ f ts ih =>
    simp only [bind_app, app.injEq, true_and]
    conv => rhs; rw [← List.map_id ts]
    exact List.map_congr_left fun t ht => ih t ht

theorem occ_bind {σ : Atom → Term F} {a : Atom} {t : Term F} :
    Occ a (t.bind σ) ↔ ∃ b, Occ b t ∧ Occ a (σ b) := by
  induction t using Term.ind with
  | ha b => simp
  | happ f ts ih =>
    simp only [bind_app, occ_app, List.mem_map]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, h⟩
      obtain ⟨b, hb, h'⟩ := (ih u hu).1 h
      exact ⟨b, ⟨u, hu, hb⟩, h'⟩
    · rintro ⟨b, ⟨u, hu, hb⟩, h'⟩
      exact ⟨_, ⟨u, hu, rfl⟩, (ih u hu).2 ⟨b, hb, h'⟩⟩

/-- Substitution of terms for variables, `tσ`. -/
def substAtom (σ : Nat → Term F) : Atom → Term F
  | .var x => σ x
  | a => atom a

def subst (σ : Nat → Term F) (t : Term F) : Term F := t.bind (substAtom σ)

@[simp] theorem substAtom_var (σ : Nat → Term F) x : substAtom σ (.var x) = σ x := rfl
@[simp] theorem substAtom_name (σ : Nat → Term F) n : substAtom σ (.name n) = name n := rfl
@[simp] theorem substAtom_param (σ : Nat → Term F) w : substAtom σ (.param w) = param w := rfl

@[simp] theorem subst_var (σ : Nat → Term F) x : (var x).subst σ = σ x := by simp [subst]
@[simp] theorem subst_name (σ : Nat → Term F) n : (name n : Term F).subst σ = name n := by
  simp [subst]
@[simp] theorem subst_param (σ : Nat → Term F) w : (param w : Term F).subst σ = param w := by
  simp [subst]
@[simp] theorem subst_app (σ : Nat → Term F) f ts :
    (app f ts).subst σ = app f (ts.map (subst σ)) := by simp [subst]

/-- The identity substitution. -/
def idS : Nat → Term F := var

theorem subst_id (t : Term F) : t.subst idS = t := by
  unfold subst
  conv => rhs; rw [← bind_id t]
  apply bind_congr
  intro a _; cases a <;> rfl

/-- Composition `σ ; τ`: first `σ`, then `τ` (written `σ ∘ τ` or `στ` in the paper). -/
def comp (σ τ : Nat → Term F) : Nat → Term F := fun x => (σ x).subst τ

theorem subst_subst (σ τ : Nat → Term F) (t : Term F) :
    (t.subst σ).subst τ = t.subst (comp σ τ) := by
  unfold subst; rw [bind_bind]
  apply bind_congr; intro a _; cases a <;> simp [comp, subst]

theorem subst_congr {σ τ : Nat → Term F} {t : Term F} (h : ∀ x, t.vars x → σ x = τ x) :
    t.subst σ = t.subst τ := by
  unfold subst; apply bind_congr
  intro a ha; cases a with
  | var x => exact h x ha
  | _ => rfl

/-- Point update of a substitution, `σ[x ↦ u]`. -/
def upd (σ : Nat → Term F) (x : Nat) (u : Term F) : Nat → Term F :=
  fun y => if y = x then u else σ y

@[simp] theorem upd_same (σ : Nat → Term F) x u : upd σ x u x = u := by simp [upd]
theorem upd_other (σ : Nat → Term F) {x y} u (h : y ≠ x) : upd σ x u y = σ y := by
  simp [upd, h]

/-- Replacement of parameters: `paramAtom θ` maps `wᵢ` to `θ wᵢ` and leaves other atoms. -/
def paramAtom (θ : Nat → Term F) : Atom → Term F
  | .param w => θ w
  | a => atom a

@[simp] theorem paramAtom_var (θ : Nat → Term F) x : paramAtom θ (.var x) = var x := rfl
@[simp] theorem paramAtom_name (θ : Nat → Term F) n : paramAtom θ (.name n) = name n := rfl
@[simp] theorem paramAtom_param (θ : Nat → Term F) w : paramAtom θ (.param w) = θ w := rfl

/-- A substitution of variables by terms commutes with a replacement of parameters
whose images are variable-free. -/
theorem bind_subst_comm (σ : Nat → Term F) (θ : Nat → Term F)
    (hθ : ∀ w x, ¬ (θ w).vars x) (t : Term F) :
    (t.subst σ).bind (paramAtom θ) =
      (t.bind (paramAtom θ)).subst (fun x => (σ x).bind (paramAtom θ)) := by
  unfold subst
  rw [bind_bind, bind_bind]
  apply bind_congr
  intro a _
  cases a with
  | var x => simp
  | name n => simp
  | param w =>
    simp only [substAtom, bind_atom, paramAtom]
    conv => lhs; rw [← bind_id (θ w)]
    apply bind_congr
    intro b hb
    cases b with
    | var x => exact absurd hb (hθ w x)
    | _ => rfl

/-- Size `|t|`: number of symbols, variables do not count. -/
def size : Term F → Nat
  | var _ => 0
  | atom _ => 1
  | app _ ts => 1 + (ts.map size).sum

/-- An upper bound on the indices of the names occurring in a term. -/
def maxName : Term F → Nat
  | name n => n
  | atom _ => 0
  | app _ ts => (ts.map maxName).foldr max 0

theorem le_maxName {n : Nat} {t : Term F} (h : t.names n) : n ≤ t.maxName := by
  induction t using Term.ind with
  | ha a => simp [names] at h; subst h; simp [maxName]
  | happ f ts ih =>
    simp [names] at h
    obtain ⟨u, hu, hn⟩ := h
    have := ih u hu hn
    simp only [maxName]
    clear ih hn
    induction ts with
    | nil => simp at hu
    | cons v vs ihs =>
      simp only [List.map_cons, List.foldr_cons]
      rcases List.mem_cons.1 hu with rfl | hu
      · omega
      · have := ihs hu; omega

/-- An upper bound on the indices of the variables occurring in a term. -/
def maxVar : Term F → Nat
  | var x => x
  | atom _ => 0
  | app _ ts => (ts.map maxVar).foldr max 0

theorem le_maxVar {x : Nat} {t : Term F} (h : t.vars x) : x ≤ t.maxVar := by
  induction t using Term.ind with
  | ha a => simp [vars] at h; subst h; simp [maxVar]
  | happ f ts ih =>
    simp [vars] at h
    obtain ⟨u, hu, hn⟩ := h
    have := ih u hu hn
    simp only [maxVar]
    clear ih hn
    induction ts with
    | nil => simp at hu
    | cons v vs ihs =>
      simp only [List.map_cons, List.foldr_cons]
      rcases List.mem_cons.1 hu with rfl | hu
      · omega
      · have := ihs hu; omega

theorem subst_ground {t : Term F} (h : t.Ground) (σ : Nat → Term F) : t.subst σ = t := by
  conv => rhs; rw [← subst_id t]
  apply subst_congr
  intro x hx
  obtain ⟨n, hn⟩ := h _ hx
  cases hn

theorem ground_noVars {t : Term F} (h : t.Ground) (z : Nat) : ¬ t.vars z := fun hz => by
  obtain ⟨n, hn⟩ := h _ hz; cases hn

/-- The list of names occurring in a term (used to compute `fn(ϕ)`). -/
def nameList : Term F → List Nat
  | name n => [n]
  | atom _ => []
  | app _ ts => (ts.map nameList).flatten

/-- A renaming of variables by variables. -/
def ren (π : Nat → Nat) : Nat → Term F := fun x => var (π x)

end Term

/-! ### Contexts

A context is a term with one hole; `C[t]` is `C.fill t`.  Contexts with several
holes are only used in the paper for public contexts, which we do not need. -/

inductive Ctx (F : Type) where
  | hole : Ctx F
  | app  : F → List (Term F) → Ctx F → List (Term F) → Ctx F

namespace Ctx

def fill : Ctx F → Term F → Term F
  | hole, t => t
  | app f pre C post, t => .app f (pre ++ C.fill t :: post)

def bind (σ : Atom → Term F) : Ctx F → Ctx F
  | hole => hole
  | app f pre C post => app f (pre.map (Term.bind σ)) (C.bind σ) (post.map (Term.bind σ))

theorem bind_fill (σ : Atom → Term F) (C : Ctx F) (t : Term F) :
    (C.fill t).bind σ = (C.bind σ).fill (t.bind σ) := by
  induction C with
  | hole => rfl
  | app f pre C post ih => simp [fill, bind, ih]

def subst (σ : Nat → Term F) (C : Ctx F) : Ctx F := C.bind (Term.substAtom σ)

theorem subst_fill (σ : Nat → Term F) (C : Ctx F) (t : Term F) :
    (C.fill t).subst σ = (C.subst σ).fill (t.subst σ) := bind_fill _ _ _

/-- Composition of contexts: `(C.comp D).fill t = C.fill (D.fill t)`. -/
def comp : Ctx F → Ctx F → Ctx F
  | hole, D => D
  | app f pre C post, D => app f pre (C.comp D) post

theorem comp_fill (C D : Ctx F) (t : Term F) : (C.comp D).fill t = C.fill (D.fill t) := by
  induction C with
  | hole => rfl
  | app f pre C post ih => simp [comp, fill, ih]

theorem fill_occ {a : Atom} {C : Ctx F} {t : Term F} (h : Term.Occ a t) : Term.Occ a (C.fill t) := by
  induction C with
  | hole => exact h
  | app f pre C post ih => exact .arg (by simp) ih

end Ctx

end CK
