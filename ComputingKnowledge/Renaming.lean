import ComputingKnowledge.WellFormed

/-!
# Renamings and variants

Infrastructure for the termination proof (Proposition 3), where facts are identified up to
bijective renaming of variables:

* bijections of variables, their composition and inverses, and the extension of a finite
  injective map to a bijection;
* *variants*: two lists of terms that are instances of each other are equal up to a
  bijective renaming;
* uniqueness of most general unifiers up to renaming, in the form needed for the rules of
  Figure 1;
* encoding of facts as lists of terms, so that renaming a fact is substituting in the list.
-/

namespace CK

variable {F : Type}

open Classical

/-! ### Bijections -/

theorem Bijective.id : Bijective (fun x : Nat => x) := ⟨fun x => x, fun _ => rfl, fun _ => rfl⟩

theorem Bijective.comp {π ρ : Nat → Nat} (hπ : Bijective π) (hρ : Bijective ρ) :
    Bijective (fun x => π (ρ x)) := by
  obtain ⟨π', h1, h2⟩ := hπ
  obtain ⟨ρ', h3, h4⟩ := hρ
  exact ⟨fun x => ρ' (π' x), fun x => by simp [h1, h3], fun x => by simp [h2, h4]⟩

/-- The inverse of a bijection. -/
noncomputable def Bijective.inv {π : Nat → Nat} (h : Bijective π) : Nat → Nat := Classical.choose h

theorem Bijective.inv_left {π : Nat → Nat} (h : Bijective π) (x : Nat) : h.inv (π x) = x :=
  (Classical.choose_spec h).1 x

theorem Bijective.inv_right {π : Nat → Nat} (h : Bijective π) (x : Nat) : π (h.inv x) = x :=
  (Classical.choose_spec h).2 x

theorem Bijective.inv_bij {π : Nat → Nat} (h : Bijective π) : Bijective h.inv :=
  ⟨π, h.inv_right, h.inv_left⟩

/-- The transposition of `a` and `b`. -/
def swap (a b : Nat) (z : Nat) : Nat := if z = a then b else if z = b then a else z

theorem swap_bij (a b : Nat) : Bijective (swap a b) :=
  ⟨swap a b, fun z => by unfold swap; repeat (first | omega | split), fun z => by
    unfold swap; repeat (first | omega | split)⟩

/-- A map that is injective on a finite list of variables agrees on it with a bijection. -/
theorem extend_bij (φ : Nat → Nat) :
    ∀ (L : List Nat), (∀ x ∈ L, ∀ y ∈ L, φ x = φ y → x = y) →
      ∃ π, Bijective π ∧ ∀ x ∈ L, π x = φ x
  | [], _ => ⟨fun x => x, Bijective.id, by simp⟩
  | v :: L, hinj => by
    obtain ⟨π, hπ, hag⟩ := extend_bij φ L (fun x hx y hy => hinj x (by simp [hx]) y (by simp [hy]))
    refine ⟨fun z => swap (π v) (φ v) (π z), (swap_bij _ _).comp hπ, ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · simp [swap]
    · by_cases hxv : x = v
      · subst hxv; simp [swap]
      · have h1 : π x ≠ π v := fun h => hxv (hπ.injective h)
        have h2 : φ x ≠ φ v := fun h => hxv (hinj x (by simp [hx]) v (by simp) h)
        simp only [swap, hag x hx]
        rw [← hag x hx] at h2 ⊢
        simp [h1, h2]

/-! ### Renaming terms -/

theorem Term.ren_comp (π ρ : Nat → Nat) (t : Term F) :
    (t.subst (Term.ren π)).subst (Term.ren ρ) = t.subst (Term.ren fun x => ρ (π x)) := by
  rw [Term.subst_subst]; exact Term.subst_congr fun x _ => by simp [Term.comp, Term.ren]

theorem Term.ren_id (t : Term F) : t.subst (Term.ren fun x => x) = t := Term.subst_id t

theorem Term.ren_congr {π ρ : Nat → Nat} {t : Term F} (h : ∀ x, t.vars x → π x = ρ x) :
    t.subst (Term.ren π) = t.subst (Term.ren ρ) :=
  Term.subst_congr fun x hx => by simp [Term.ren, h x hx]

theorem Term.ren_inv {π : Nat → Nat} (hπ : Bijective π) (t : Term F) :
    (t.subst (Term.ren π)).subst (Term.ren hπ.inv) = t := by
  rw [Term.ren_comp]; conv => rhs; rw [← Term.ren_id t]
  exact Term.ren_congr fun x _ => hπ.inv_left x

/-- The list of variables of a term. -/
def Term.varList : Term F → List Nat
  | .atom (.var x) => [x]
  | .atom _ => []
  | .app _ ts => (ts.attach.map fun ⟨t, _⟩ => varList t).flatten

theorem Term.mem_varList {t : Term F} {x : Nat} : x ∈ t.varList ↔ t.vars x := by
  induction t using Term.ind with
  | ha a => cases a <;> simp [Term.varList, Term.vars]
  | happ f ts ih =>
    simp only [Term.varList, List.mem_flatten, List.mem_map, List.mem_attach, true_and,
      Subtype.exists, Term.vars, Term.occ_app]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, hx⟩; exact ⟨t, ht, (ih t ht).1 hx⟩
    · rintro ⟨t, ht, hx⟩; exact ⟨_, ⟨t, ht, rfl⟩, (ih t ht).2 hx⟩

/-- The variables of a list of terms. -/
def listVars (L : List (Term F)) (x : Nat) : Prop := ∃ t ∈ L, t.vars x

def listVarList (L : List (Term F)) : List Nat := (L.map Term.varList).flatten

theorem mem_listVarList {L : List (Term F)} {x : Nat} : x ∈ listVarList L ↔ listVars L x := by
  simp only [listVarList, listVars, List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, hx⟩; exact ⟨t, ht, Term.mem_varList.1 hx⟩
  · rintro ⟨t, ht, hx⟩; exact ⟨_, ⟨t, ht, rfl⟩, Term.mem_varList.2 hx⟩

theorem map_ren_congr {π ρ : Nat → Nat} {L : List (Term F)} (h : ∀ x, listVars L x → π x = ρ x) :
    L.map (Term.subst (Term.ren π)) = L.map (Term.subst (Term.ren ρ)) :=
  List.map_congr_left fun t ht => Term.ren_congr fun x hx => h x ⟨t, ht, hx⟩

/-- If `tτ = t` then `τ` is the identity on the variables of `t`. -/
theorem subst_eq_self {τ : Nat → Term F} {t : Term F} (h : t.subst τ = t) :
    ∀ x, t.vars x → τ x = .var x := by
  induction t using Term.ind with
  | ha a =>
    intro x hx
    simp only [Term.vars, Term.occ_atom] at hx; subst hx
    simpa using h
  | happ f ts ih =>
    intro x hx
    simp only [Term.vars, Term.occ_app] at hx
    obtain ⟨u, hu, hx⟩ := hx
    simp only [Term.subst_app, Term.app.injEq, true_and] at h
    have : u.subst τ = u :=
      List.map_inj_left.1 (h.trans (List.map_id ts).symm) u hu
    exact ih u hu this x hx

/-- **Variants.** Two lists of terms that are instances of each other are equal up to a
bijective renaming of variables. -/
theorem variant_of_mutual {L : List (Term F)} {θ θ' : Nat → Term F}
    (h : (L.map (Term.subst θ)).map (Term.subst θ') = L) :
    ∃ δ, Bijective δ ∧ L.map (Term.subst θ) = L.map (Term.subst (Term.ren δ)) := by
  have hx : ∀ x, listVars L x → (θ x).subst θ' = .var x := by
    rintro x ⟨t, ht, hx⟩
    have ht' : t.subst (Term.comp θ θ') = t := by
      rw [← Term.subst_subst]
      rw [List.map_map] at h
      exact List.map_inj_left.1 (h.trans (List.map_id L).symm) t ht
    exact subst_eq_self ht' x hx
  have hv : ∀ x, listVars L x → ∃ y, θ x = .var y := by
    intro x hxL
    have := hx x hxL
    cases hθ : θ x with
    | atom a => cases a with
      | var y => exact ⟨y, rfl⟩
      | name n => rw [hθ] at this; simp at this
      | param w => rw [hθ] at this; simp at this
    | app f ts => rw [hθ] at this; simp at this
  let φ : Nat → Nat := fun x => if h : listVars L x then Classical.choose (hv x h) else x
  have hφ : ∀ x, listVars L x → θ x = .var (φ x) := by
    intro x hxL; simp only [φ, hxL, dite_true]; exact Classical.choose_spec (hv x hxL)
  obtain ⟨δ, hδ, hag⟩ := extend_bij φ (listVarList L) (by
    intro x hxL y hyL hxy
    rw [mem_listVarList] at hxL hyL
    have h1 := hx x hxL
    have h2 := hx y hyL
    rw [hφ x hxL, hxy, ← hφ y hyL, h2] at h1
    simpa using h1.symm)
  refine ⟨δ, hδ, List.map_congr_left fun t ht => Term.subst_congr fun x hxt => ?_⟩
  have hxL : listVars L x := ⟨t, ht, hxt⟩
  rw [hφ x hxL, Term.ren, hag x (mem_listVarList.2 hxL)]

/-- **Uniqueness of most general unifiers up to renaming.** Let `σ` be an mgu of `a, b`
and `σ'` an mgu of a bijective renaming `aγ, bγ`.  Then for every list of terms `P`,
`Pγσ'` is a bijective renaming of `Pσ`. -/
theorem mgu_variant {σ σ' : Nat → Term F} {a b : Term F} {γ : Nat → Nat} (hγ : Bijective γ)
    (hσ : IsMGU σ a b) (hσ' : IsMGU σ' (a.subst (Term.ren γ)) (b.subst (Term.ren γ)))
    (P : List (Term F)) :
    ∃ δ, Bijective δ ∧ (P.map (Term.subst (Term.ren γ))).map (Term.subst σ') =
      (P.map (Term.subst σ)).map (Term.subst (Term.ren δ)) := by
  -- `γ;σ'` unifies `a, b`
  obtain ⟨θ, hθ⟩ := hσ.2.1 (Term.comp (Term.ren γ) σ') (by
    rw [← Term.subst_subst, ← Term.subst_subst]; exact hσ'.1)
  -- `γ⁻¹;σ` unifies `aγ, bγ`
  obtain ⟨θ', hθ'⟩ := hσ'.2.1 (Term.comp (Term.ren hγ.inv) σ) (by
    rw [← Term.subst_subst, ← Term.subst_subst, Term.ren_inv, Term.ren_inv]; exact hσ.1)
  have e1 : (P.map (Term.subst (Term.ren γ))).map (Term.subst σ') =
      (P.map (Term.subst σ)).map (Term.subst θ) := by
    simp only [List.map_map]
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp, Term.subst_subst]
    exact Term.subst_congr fun x _ => hθ x
  have e2 : P.map (Term.subst σ) = ((P.map (Term.subst (Term.ren γ))).map (Term.subst σ')).map
      (Term.subst θ') := by
    simp only [List.map_map]
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp, Term.subst_subst]
    refine Term.subst_congr fun x _ => ?_
    have := hθ' (γ x)
    simp only [Term.comp, Term.subst_var, Term.ren, hγ.inv_left] at this
    simp [Term.comp, Term.ren, this]
  rw [e1] at e2 ⊢
  exact variant_of_mutual e2.symm

theorem vars_ren_of' {π : Nat → Nat} {t : Term F} {x : Nat} (h : t.vars x) :
    (t.subst (Term.ren π)).vars (π x) :=
  Term.occ_bind.2 ⟨_, h, by simp [Term.ren, Term.vars]⟩

theorem listVars_ren {π : Nat → Nat} {L : List (Term F)} {z : Nat}
    (h : listVars (L.map (Term.subst (Term.ren π))) z) : ∃ y, listVars L y ∧ z = π y := by
  obtain ⟨t, ht, hz⟩ := h
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
  obtain ⟨y, hy, rfl⟩ := vars_ren hz
  exact ⟨y, ⟨u, hu, hy⟩, rfl⟩

theorem listVars_ren_of {π : Nat → Nat} {L : List (Term F)} {x : Nat} (h : listVars L x) :
    listVars (L.map (Term.subst (Term.ren π))) (π x) := by
  obtain ⟨t, ht, hx⟩ := h
  exact ⟨_, List.mem_map_of_mem ht, vars_ren_of' hx⟩

/-- Two renamings of two lists of terms with disjoint variables (whose results also have
disjoint variables) are restrictions of a single bijection. -/
theorem combine_ren {A B : List (Term F)} {α β : Nat → Nat} (hα : Bijective α) (hβ : Bijective β)
    (hAB : ∀ x, listVars A x → ¬ listVars B x)
    (hAB' : ∀ x, listVars (A.map (Term.subst (Term.ren α))) x →
      ¬ listVars (B.map (Term.subst (Term.ren β))) x) :
    ∃ γ, Bijective γ ∧ (∀ x, listVars A x → γ x = α x) ∧ (∀ x, listVars B x → γ x = β x) := by
  let φ : Nat → Nat := fun x => if listVars A x then α x else β x
  obtain ⟨γ, hγ, hag⟩ := extend_bij φ (listVarList A ++ listVarList B) (by
    intro x hx y hy hxy
    simp only [List.mem_append, mem_listVarList] at hx hy
    by_cases ha : listVars A x <;> by_cases hb : listVars A y <;> simp only [φ, ha, hb,
      if_true, if_false] at hxy
    · exact hα.injective hxy
    · exact absurd (listVars_ren_of (π := β) (hy.resolve_left hb))
        (hxy ▸ hAB' _ (listVars_ren_of ha))
    · exact absurd (listVars_ren_of (π := β) (hx.resolve_left ha))
        (hxy ▸ hAB' _ (listVars_ren_of hb))
    · exact hβ.injective hxy)
  refine ⟨γ, hγ, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hag x (List.mem_append.2 (Or.inl (mem_listVarList.2 hx)))]; simp [φ, hx]
  · rw [hag x (List.mem_append.2 (Or.inr (mem_listVarList.2 hx)))]
    have : ¬ listVars A x := fun h => hAB x h hx
    simp [φ, this]

/-! ### Encoding facts as lists of terms -/

/-- Side conditions `X₁ ▷ t₁, …` as the list of terms `X₁, t₁, …`. -/
def Side.enc (Δ : Side F) : List (Term F) := Δ.flatMap fun p => [.var p.1, p.2]

def DFact.enc (f : DFact F) : List (Term F) := f.R :: f.t :: f.side.enc
def EFact.enc (e : EFact F) : List (Term F) := e.U :: e.V :: e.side.enc

theorem Side.enc_rename (π : Nat → Nat) (Δ : Side F) :
    (Δ.rename π).enc = Δ.enc.map (Term.subst (Term.ren π)) := by
  induction Δ with
  | nil => rfl
  | cons p Δ ih =>
    simp only [Side.rename, Side.enc, List.map_cons, List.flatMap_cons, List.map_append] at ih ⊢
    rw [ih]; simp [Term.ren]

theorem Side.enc_inj : ∀ {Δ Δ' : Side F}, Δ.enc = Δ'.enc → Δ = Δ'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [Side.enc] at h
  | _ :: _, [], h => by simp [Side.enc] at h
  | p :: Δ, q :: Δ', h => by
    simp only [Side.enc, List.flatMap_cons, List.cons_append, List.nil_append,
      List.cons.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have : p = q := Prod.ext (by simpa using h1) h2
    rw [this, Side.enc_inj (Δ := Δ) (Δ' := Δ') h3]

theorem DFact.enc_rename (π : Nat → Nat) (f : DFact F) :
    (f.rename π).enc = f.enc.map (Term.subst (Term.ren π)) := by
  simp [DFact.enc, DFact.rename, Side.enc_rename]

theorem EFact.enc_rename (π : Nat → Nat) (e : EFact F) :
    (e.rename π).enc = e.enc.map (Term.subst (Term.ren π)) := by
  simp [EFact.enc, EFact.rename, Side.enc_rename]

theorem DFact.enc_inj {f g : DFact F} (h : f.enc = g.enc) : f = g := by
  cases f; cases g
  simp only [DFact.enc, List.cons.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [h1, h2, Side.enc_inj h3]

theorem EFact.enc_inj {e e' : EFact F} (h : e.enc = e'.enc) : e = e' := by
  cases e; cases e'
  simp only [EFact.enc, List.cons.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [h1, h2, Side.enc_inj h3]

theorem Side.listVars_enc {Δ : Side F} {x : Nat} :
    listVars Δ.enc x ↔ ∃ p ∈ Δ, p.1 = x ∨ p.2.vars x := by
  simp only [listVars, Side.enc, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨t, ⟨p, hp, rfl | rfl⟩, hx⟩
    · refine ⟨p, hp, Or.inl ?_⟩
      simp only [Term.vars, Term.occ_atom, Atom.var.injEq] at hx; exact hx.symm
    · exact ⟨p, hp, Or.inr hx⟩
  · rintro ⟨p, hp, rfl | hx⟩
    · exact ⟨_, ⟨p, hp, Or.inl rfl⟩, by simp [Term.vars]⟩
    · exact ⟨_, ⟨p, hp, Or.inr rfl⟩, hx⟩

theorem DFact.vars_enc {f : DFact F} {x : Nat} : f.Vars x ↔ listVars f.enc x := by
  simp only [DFact.Vars, DFact.enc, listVars, List.mem_cons]
  rw [← Side.listVars_enc]
  constructor
  · rintro (h | h | ⟨t, ht, h⟩)
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr (Or.inl rfl), h⟩
    · exact ⟨t, Or.inr (Or.inr ht), h⟩
  · rintro ⟨t, rfl | rfl | ht, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨t, ht, h⟩)

theorem EFact.vars_enc {e : EFact F} {x : Nat} : e.Vars x ↔ listVars e.enc x := by
  simp only [EFact.Vars, EFact.enc, listVars, List.mem_cons]
  rw [← Side.listVars_enc]
  constructor
  · rintro (h | h | ⟨t, ht, h⟩)
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr (Or.inl rfl), h⟩
    · exact ⟨t, Or.inr (Or.inr ht), h⟩
  · rintro ⟨t, rfl | rfl | ht, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨t, ht, h⟩)

theorem DFact.rename_of_enc {f g : DFact F} {π : Nat → Nat}
    (h : g.enc = f.enc.map (Term.subst (Term.ren π))) : g = f.rename π :=
  DFact.enc_inj (by rw [h, DFact.enc_rename])

theorem EFact.rename_of_enc {e e' : EFact F} {π : Nat → Nat}
    (h : e'.enc = e.enc.map (Term.subst (Term.ren π))) : e' = e.rename π :=
  EFact.enc_inj (by rw [h, EFact.enc_rename])

theorem DFact.rename_congr {f : DFact F} {π ρ : Nat → Nat} (h : ∀ x, f.Vars x → π x = ρ x) :
    f.rename π = f.rename ρ :=
  DFact.enc_inj (by rw [DFact.enc_rename, DFact.enc_rename]
                    exact map_ren_congr fun x hx => h x (DFact.vars_enc.2 hx))

theorem EFact.rename_congr {e : EFact F} {π ρ : Nat → Nat} (h : ∀ x, e.Vars x → π x = ρ x) :
    e.rename π = e.rename ρ :=
  EFact.enc_inj (by rw [EFact.enc_rename, EFact.enc_rename]
                    exact map_ren_congr fun x hx => h x (EFact.vars_enc.2 hx))

theorem map_ren_comp (π ρ : Nat → Nat) (L : List (Term F)) :
    (L.map (Term.subst (Term.ren π))).map (Term.subst (Term.ren ρ)) =
      L.map (Term.subst (Term.ren fun x => ρ (π x))) := by
  simp only [List.map_map]
  exact List.map_congr_left fun t _ => Term.ren_comp π ρ t

theorem DFact.rename_rename (π ρ : Nat → Nat) (f : DFact F) :
    (f.rename π).rename ρ = f.rename (fun x => ρ (π x)) :=
  DFact.enc_inj (by simp only [DFact.enc_rename, map_ren_comp])

theorem EFact.rename_rename (π ρ : Nat → Nat) (e : EFact F) :
    (e.rename π).rename ρ = e.rename (fun x => ρ (π x)) :=
  EFact.enc_inj (by simp only [EFact.enc_rename, map_ren_comp])

theorem map_ren_id (L : List (Term F)) : L.map (Term.subst (Term.ren fun x => x)) = L := by
  conv => rhs; rw [← List.map_id L]
  exact List.map_congr_left fun t _ => Term.ren_id t

theorem DFact.rename_id' (f : DFact F) : f.rename (fun x => x) = f :=
  DFact.enc_inj (by rw [DFact.enc_rename, map_ren_id])

theorem EFact.rename_id' (e : EFact F) : e.rename (fun x => x) = e :=
  EFact.enc_inj (by rw [EFact.enc_rename, map_ren_id])

theorem DFact.rename_inv {π : Nat → Nat} (hπ : Bijective π) (f : DFact F) :
    (f.rename π).rename hπ.inv = f := by
  rw [DFact.rename_rename]; conv => rhs; rw [← DFact.rename_id' f]
  exact DFact.rename_congr fun x _ => hπ.inv_left x

theorem EFact.rename_inv {π : Nat → Nat} (hπ : Bijective π) (e : EFact F) :
    (e.rename π).rename hπ.inv = e := by
  rw [EFact.rename_rename]; conv => rhs; rw [← EFact.rename_id' e]
  exact EFact.rename_congr fun x _ => hπ.inv_left x

theorem DFact.Equiv.refl (f : DFact F) : DFact.Equiv f f :=
  ⟨fun x => x, Bijective.id, (DFact.rename_id' f).symm⟩

theorem DFact.Equiv.symm {f g : DFact F} (h : DFact.Equiv f g) : DFact.Equiv g f := by
  obtain ⟨π, hπ, rfl⟩ := h
  exact ⟨hπ.inv, hπ.inv_bij, (DFact.rename_inv hπ f).symm⟩

theorem DFact.Equiv.trans {f g k : DFact F} (h1 : DFact.Equiv f g) (h2 : DFact.Equiv g k) :
    DFact.Equiv f k := by
  obtain ⟨π, hπ, rfl⟩ := h1
  obtain ⟨ρ, hρ, rfl⟩ := h2
  exact ⟨_, hρ.comp hπ, DFact.rename_rename π ρ f⟩

theorem EFact.Equiv.refl (e : EFact F) : EFact.Equiv e e :=
  ⟨fun x => x, Bijective.id, (EFact.rename_id' e).symm⟩

theorem EFact.Equiv.symm {e e' : EFact F} (h : EFact.Equiv e e') : EFact.Equiv e' e := by
  obtain ⟨π, hπ, rfl⟩ := h
  exact ⟨hπ.inv, hπ.inv_bij, (EFact.rename_inv hπ e).symm⟩

theorem EFact.Equiv.trans {e e' e'' : EFact F} (h1 : EFact.Equiv e e') (h2 : EFact.Equiv e' e'') :
    EFact.Equiv e e'' := by
  obtain ⟨π, hπ, rfl⟩ := h1
  obtain ⟨ρ, hρ, rfl⟩ := h2
  exact ⟨_, hρ.comp hπ, EFact.rename_rename π ρ e⟩

/-! ### Uniqueness of the results of the rules up to renaming -/

theorem subst_upd_ren {γ : Nat → Nat} (hγ : Bijective γ) (M N : Term F) (X : Nat) :
    (M.subst (Term.upd Term.idS X N)).subst (Term.ren γ) =
      (M.subst (Term.ren γ)).subst (Term.upd Term.idS (γ X) (N.subst (Term.ren γ))) := by
  rw [Term.subst_subst, Term.subst_subst]
  refine Term.subst_congr fun z _ => ?_
  by_cases hz : z = X
  · subst hz; simp [Term.comp, Term.ren]
  · have : γ z ≠ γ X := fun h => hz (hγ.injective h)
    simp [Term.comp, Term.ren, Term.upd, hz, this, Term.idS]

theorem Side.enc_subst {σ : Nat → Term F} {Δ : Side F} (h : ∀ p ∈ Δ, σ p.1 = .var p.1) :
    (Δ.subst σ).enc = Δ.enc.map (Term.subst σ) := by
  induction Δ with
  | nil => rfl
  | cons p Δ ih =>
    simp only [Side.subst, Side.enc, List.map_cons, List.flatMap_cons, List.map_append] at ih ⊢
    rw [ih fun q hq => h q (by simp [hq])]
    simp [h p (by simp)]

theorem Side.rename_append (π : Nat → Nat) (A B : Side F) :
    (A ++ B).rename π = A.rename π ++ B.rename π := by simp [Side.rename]

theorem Side.rename_subst_eq (π : Nat → Nat) (Δ : Side F) :
    Δ.rename π = Δ.map fun p => (π p.1, p.2.subst (Term.ren π)) := rfl

/-- Decomposing the side conditions of a renamed fact. -/
theorem side_rename_split {Δ pre' post' : Side F} {π : Nat → Nat} {X' : Nat} {u' : Term F}
    {pre post : Side F} {X : Nat} {u : Term F} (h : Δ = pre ++ (X, u) :: post)
    (h' : Δ.rename π = pre' ++ (X', u') :: post') (hlen : pre.length = pre'.length) :
    pre' = pre.rename π ∧ X' = π X ∧ u' = u.subst (Term.ren π) ∧ post' = post.rename π := by
  subst h
  rw [Side.rename_append] at h'
  obtain ⟨h1, h2⟩ := List.append_inj h' (by simp [Side.rename, hlen])
  simp only [Side.rename, List.map_cons, List.cons.injEq, Prod.mk.injEq] at h2
  exact ⟨h1.symm, h2.1.1.symm, h2.1.2.symm, h2.2.symm⟩

/-- The fact produced by F-Solving. -/
def fsOut (f₁ f₂ : DFact F) (pre post : Side F) (X : Nat) (σ : Nat → Term F) : DFact F :=
  ⟨f₁.R.subst (Term.upd Term.idS X f₂.R), f₁.t.subst σ,
    Side.subst σ (pre ++ post) ++ f₂.side.subst σ⟩

/-- The F-Solving result before applying the unifier. -/
def fsPat (f₁ f₂ : DFact F) (pre post : Side F) (X : Nat) : DFact F :=
  ⟨f₁.R.subst (Term.upd Term.idS X f₂.R), f₁.t, (pre ++ post) ++ f₂.side⟩

theorem fsOut_enc {f₁ f₂ : DFact F} {pre post : Side F} {X : Nat} {u : Term F}
    {σ : Nat → Term F} (hs₁ : f₁.Sep) (hs₂ : f₂.Sep) (hside : f₁.side = pre ++ (X, u) :: post)
    (hσ : IsMGU σ f₂.t u) (hdisj : ∀ x, f₁.Vars x → ¬ f₂.Vars x) :
    (fsOut f₁ f₂ pre post X σ).enc = (fsPat f₁ f₂ pre post X).enc.map (Term.subst σ) := by
  have hu : ∀ z, u.vars z → f₁.TV z := fun z hz => Or.inr ⟨(X, u), by rw [hside]; simp, hz⟩
  have fix : ∀ z, f₁.RV z ∨ f₂.RV z → σ z = .var z := by
    intro z hz
    apply hσ.2.2.1
    · intro h
      rcases hz with hz | hz
      · exact hdisj z (DFact.vars_iff.2 (Or.inl hz)) (DFact.vars_iff.2 (Or.inr (Or.inl h)))
      · exact hs₂ z hz (Or.inl h)
    · intro h
      rcases hz with hz | hz
      · exact hs₁ z hz (hu z h)
      · exact hdisj z (DFact.vars_iff.2 (Or.inr (hu z h))) (DFact.vars_iff.2 (Or.inl hz))
  simp only [fsOut, fsPat, DFact.enc, List.map_cons]
  refine congr (congrArg _ ?_) (congr (congrArg _ rfl) ?_)
  · symm; refine (Term.subst_congr (τ := Term.idS) fun z hz => fix z ?_).trans (Term.subst_id _)
    rcases vars_subst_upd_idS hz with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
  · rw [show Side.subst σ (pre ++ post) ++ f₂.side.subst σ = Side.subst σ ((pre ++ post) ++ f₂.side)
      by simp [Side.subst], Side.enc_subst]
    intro p hp
    apply fix
    rcases List.mem_append.1 hp with hp | hp
    · exact Or.inl (Or.inr ⟨p, by rw [hside]; exact mem_of_mem_remove hp, rfl⟩)
    · exact Or.inr (Or.inr ⟨p, hp, rfl⟩)

theorem fsPat_rename {γ : Nat → Nat} (hγ : Bijective γ) (f₁ f₂ : DFact F) (pre post : Side F)
    (X : Nat) : fsPat (f₁.rename γ) (f₂.rename γ) (pre.rename γ) (post.rename γ) (γ X) =
      (fsPat f₁ f₂ pre post X).rename γ := by
  simp only [fsPat, DFact.rename, subst_upd_ren hγ, Side.rename_append]

/-- Turning two renamings of the premises into a single one. -/
theorem combine_facts {x g : DFact F} {α α' β β' : Nat → Nat} (hα : Bijective α)
    (hα' : Bijective α') (hβ : Bijective β) (hβ' : Bijective β')
    (hdisj : ∀ z, (x.rename α).Vars z → ¬ (g.rename β).Vars z)
    (hdisj' : ∀ z, (x.rename α').Vars z → ¬ (g.rename β').Vars z) :
    ∃ γ, Bijective γ ∧ x.rename α' = (x.rename α).rename γ ∧
      g.rename β' = (g.rename β).rename γ := by
  have e1 : x.rename α' = (x.rename α).rename (fun z => α' (hα.inv z)) := by
    rw [DFact.rename_rename]; exact DFact.rename_congr fun z _ => by simp [hα.inv_left]
  have e2 : g.rename β' = (g.rename β).rename (fun z => β' (hβ.inv z)) := by
    rw [DFact.rename_rename]; exact DFact.rename_congr fun z _ => by simp [hβ.inv_left]
  obtain ⟨γ, hγ, h1, h2⟩ := combine_ren (A := (x.rename α).enc) (B := (g.rename β).enc)
    (hα'.comp hα.inv_bij) (hβ'.comp hβ.inv_bij)
    (fun z h1 h2 => hdisj z (DFact.vars_enc.2 h1) (DFact.vars_enc.2 h2))
    (fun z h1 h2 => by
      rw [← DFact.enc_rename, ← e1] at h1; rw [← DFact.enc_rename, ← e2] at h2
      exact hdisj' z (DFact.vars_enc.2 h1) (DFact.vars_enc.2 h2))
  refine ⟨γ, hγ, ?_, ?_⟩
  · rw [e1]; exact DFact.rename_congr fun z hz => (h1 z (DFact.vars_enc.1 hz)).symm
  · rw [e2]; exact DFact.rename_congr fun z hz => (h2 z (DFact.vars_enc.1 hz)).symm

/-- **F-Solving** produces, from renamings of the same two facts and the same side condition,
facts that are equal up to renaming. -/
theorem fSolving_unique {x g : DFact F} (hx : x.Sep) (hg : g.Sep)
    {α β : Nat → Nat} (hα : Bijective α) (hβ : Bijective β)
    {pre post : Side F} {X : Nat} {u : Term F} {σ : Nat → Term F}
    (hside : (x.rename α).side = pre ++ (X, u) :: post) (hσ : IsMGU σ (g.rename β).t u)
    (hdisj : ∀ z, (x.rename α).Vars z → ¬ (g.rename β).Vars z)
    {α' β' : Nat → Nat} (hα' : Bijective α') (hβ' : Bijective β')
    {pre' post' : Side F} {X' : Nat} {u' : Term F} {σ' : Nat → Term F}
    (hside' : (x.rename α').side = pre' ++ (X', u') :: post') (hσ' : IsMGU σ' (g.rename β').t u')
    (hdisj' : ∀ z, (x.rename α').Vars z → ¬ (g.rename β').Vars z)
    (hlen : pre.length = pre'.length) :
    DFact.Equiv (fsOut (x.rename α) (g.rename β) pre post X σ)
      (fsOut (x.rename α') (g.rename β') pre' post' X' σ') := by
  obtain ⟨γ, hγ, e1, e2⟩ := combine_facts hα hα' hβ hβ' hdisj hdisj'
  have hs₁ := DFact.sep_rename hx hα
  have hs₂ := DFact.sep_rename hg hβ
  rw [e1] at hside' hdisj' ⊢; rw [e2] at hσ' hdisj' ⊢
  generalize x.rename α = f₁ at *
  generalize g.rename β = f₂ at *
  obtain ⟨rfl, rfl, rfl, rfl⟩ := side_rename_split hside hside' hlen
  have o1 := fsOut_enc hs₁ hs₂ hside hσ hdisj
  have o2 := fsOut_enc (DFact.sep_rename hs₁ hγ) (DFact.sep_rename hs₂ hγ) hside' hσ' hdisj'
  rw [fsPat_rename hγ, DFact.enc_rename] at o2
  obtain ⟨δ, hδ, hv⟩ := mgu_variant hγ hσ hσ' (fsPat f₁ f₂ pre post X).enc
  rw [← o1, ← o2] at hv
  exact ⟨δ, hδ, DFact.rename_of_enc hv⟩

/-- Two renamings of two lists of terms that are applied apart are restrictions of a single
bijection. -/
theorem combine_lists {A B : List (Term F)} {α α' β β' : Nat → Nat} (hα : Bijective α)
    (hα' : Bijective α') (hβ : Bijective β) (hβ' : Bijective β')
    (hd : ∀ z, listVars (A.map (Term.subst (Term.ren α))) z →
      ¬ listVars (B.map (Term.subst (Term.ren β))) z)
    (hd' : ∀ z, listVars (A.map (Term.subst (Term.ren α'))) z →
      ¬ listVars (B.map (Term.subst (Term.ren β'))) z) :
    ∃ γ, Bijective γ ∧ (∀ y, listVars A y → γ (α y) = α' y) ∧
      (∀ y, listVars B y → γ (β y) = β' y) := by
  have e1 : (A.map (Term.subst (Term.ren α))).map (Term.subst (Term.ren fun z => α' (hα.inv z))) =
      A.map (Term.subst (Term.ren α')) := by
    rw [map_ren_comp]; exact map_ren_congr fun z _ => by simp [hα.inv_left]
  have e2 : (B.map (Term.subst (Term.ren β))).map (Term.subst (Term.ren fun z => β' (hβ.inv z))) =
      B.map (Term.subst (Term.ren β')) := by
    rw [map_ren_comp]; exact map_ren_congr fun z _ => by simp [hβ.inv_left]
  obtain ⟨γ, hγ, h1, h2⟩ := combine_ren (hα'.comp hα.inv_bij) (hβ'.comp hβ.inv_bij) hd
    (by rw [e1, e2]; exact hd')
  refine ⟨γ, hγ, fun y hy => ?_, fun y hy => ?_⟩
  · rw [h1 _ (listVars_ren_of hy)]; simp [hα.inv_left]
  · rw [h2 _ (listVars_ren_of hy)]; simp [hβ.inv_left]

theorem DFact.rename_of_agree {x : DFact F} {α α' γ : Nat → Nat}
    (h : ∀ y, listVars x.enc y → γ (α y) = α' y) : x.rename α' = (x.rename α).rename γ := by
  rw [DFact.rename_rename]; exact DFact.rename_congr fun z hz => (h z (DFact.vars_enc.1 hz)).symm

theorem EFact.rename_of_agree {x : EFact F} {α α' γ : Nat → Nat}
    (h : ∀ y, listVars x.enc y → γ (α y) = α' y) : x.rename α' = (x.rename α).rename γ := by
  rw [EFact.rename_rename]; exact EFact.rename_congr fun z hz => (h z (EFact.vars_enc.1 hz)).symm

/-! #### E-Solving -/

/-- The equational fact produced by E-Solving. -/
def esOut (e : EFact F) (f : DFact F) (pre post : Side F) (Y : Nat) (σ : Nat → Term F) :
    EFact F :=
  ⟨e.U.subst (Term.upd Term.idS Y f.R), e.V.subst (Term.upd Term.idS Y f.R),
    Side.subst σ (pre ++ post) ++ f.side.subst σ⟩

def esPat (e : EFact F) (f : DFact F) (pre post : Side F) (Y : Nat) : EFact F :=
  ⟨e.U.subst (Term.upd Term.idS Y f.R), e.V.subst (Term.upd Term.idS Y f.R),
    (pre ++ post) ++ f.side⟩

theorem esOut_enc {e : EFact F} {f : DFact F} {pre post : Side F} {Y : Nat} {s : Term F}
    {σ : Nat → Term F} (hse : e.Sep) (hsf : f.Sep) (hside : e.side = pre ++ (Y, s) :: post)
    (hσ : IsMGU σ s f.t) (hdisj : ∀ x, e.Vars x → ¬ f.Vars x) :
    (esOut e f pre post Y σ).enc = (esPat e f pre post Y).enc.map (Term.subst σ) := by
  have hs : ∀ z, s.vars z → e.TV z := fun z hz => ⟨(Y, s), by rw [hside]; simp, hz⟩
  have fix : ∀ z, e.RV z ∨ f.RV z → σ z = .var z := by
    intro z hz
    apply hσ.2.2.1
    · intro h
      rcases hz with hz | hz
      · exact hse z hz (hs z h)
      · exact hdisj z (EFact.vars_iff.2 (Or.inr (hs z h))) (DFact.vars_iff.2 (Or.inl hz))
    · intro h
      rcases hz with hz | hz
      · exact hdisj z (EFact.vars_iff.2 (Or.inl hz)) (DFact.vars_iff.2 (Or.inr (Or.inl h)))
      · exact hsf z hz (Or.inl h)
  have fixU : ∀ M : Term F, (∀ z, M.vars z → e.RV z) →
      M.subst (Term.upd Term.idS Y f.R) = (M.subst (Term.upd Term.idS Y f.R)).subst σ := by
    intro M hM
    symm; refine (Term.subst_congr (τ := Term.idS) fun z hz => fix z ?_).trans (Term.subst_id _)
    rcases vars_subst_upd_idS hz with h | h
    · exact Or.inl (hM z h)
    · exact Or.inr (Or.inl h)
  simp only [esOut, esPat, EFact.enc, List.map_cons]
  refine congr (congrArg _ (fixU _ fun z h => Or.inl h))
    (congr (congrArg _ (fixU _ fun z h => Or.inr (Or.inl h))) ?_)
  rw [show Side.subst σ (pre ++ post) ++ f.side.subst σ = Side.subst σ ((pre ++ post) ++ f.side)
    by simp [Side.subst], Side.enc_subst]
  intro p hp
  apply fix
  rcases List.mem_append.1 hp with hp | hp
  · exact Or.inl (Or.inr (Or.inr ⟨p, by rw [hside]; exact mem_of_mem_remove hp, rfl⟩))
  · exact Or.inr (Or.inr ⟨p, hp, rfl⟩)

theorem esPat_rename {γ : Nat → Nat} (hγ : Bijective γ) (e : EFact F) (f : DFact F)
    (pre post : Side F) (Y : Nat) :
    esPat (e.rename γ) (f.rename γ) (pre.rename γ) (post.rename γ) (γ Y) =
      (esPat e f pre post Y).rename γ := by
  simp only [esPat, EFact.rename, DFact.rename, subst_upd_ren hγ, Side.rename_append]

theorem eSolving_unique {x : EFact F} {g : DFact F} (hx : x.Sep) (hg : g.Sep)
    {α β : Nat → Nat} (hα : Bijective α) (hβ : Bijective β)
    {pre post : Side F} {Y : Nat} {s : Term F} {σ : Nat → Term F}
    (hside : (x.rename α).side = pre ++ (Y, s) :: post) (hσ : IsMGU σ s (g.rename β).t)
    (hdisj : ∀ z, (x.rename α).Vars z → ¬ (g.rename β).Vars z)
    {α' β' : Nat → Nat} (hα' : Bijective α') (hβ' : Bijective β')
    {pre' post' : Side F} {Y' : Nat} {s' : Term F} {σ' : Nat → Term F}
    (hside' : (x.rename α').side = pre' ++ (Y', s') :: post') (hσ' : IsMGU σ' s' (g.rename β').t)
    (hdisj' : ∀ z, (x.rename α').Vars z → ¬ (g.rename β').Vars z)
    (hlen : pre.length = pre'.length) :
    EFact.Equiv (esOut (x.rename α) (g.rename β) pre post Y σ)
      (esOut (x.rename α') (g.rename β') pre' post' Y' σ') := by
  obtain ⟨γ, hγ, h1, h2⟩ := combine_lists (A := x.enc) (B := g.enc) hα hα' hβ hβ'
    (fun z h1 h2 => by
      rw [← EFact.enc_rename] at h1; rw [← DFact.enc_rename] at h2
      exact hdisj z (EFact.vars_enc.2 h1) (DFact.vars_enc.2 h2))
    (fun z h1 h2 => by
      rw [← EFact.enc_rename] at h1; rw [← DFact.enc_rename] at h2
      exact hdisj' z (EFact.vars_enc.2 h1) (DFact.vars_enc.2 h2))
  have e1 := EFact.rename_of_agree h1
  have e2 := DFact.rename_of_agree h2
  have hs₁ := EFact.sep_rename hx hα
  have hs₂ := DFact.sep_rename hg hβ
  rw [e1] at hside' hdisj' ⊢; rw [e2] at hσ' hdisj' ⊢
  generalize x.rename α = f₁ at *
  generalize g.rename β = f₂ at *
  obtain ⟨rfl, rfl, rfl, rfl⟩ := side_rename_split hside hside' hlen
  have o1 := esOut_enc hs₁ hs₂ hside hσ hdisj
  have o2 := esOut_enc (EFact.sep_rename hs₁ hγ) (DFact.sep_rename hs₂ hγ) hside' hσ' hdisj'
  rw [esPat_rename hγ, EFact.enc_rename] at o2
  obtain ⟨δ, hδ, hv⟩ := mgu_variant hγ hσ hσ' (esPat f₁ f₂ pre post Y).enc
  rw [← o1, ← o2] at hv
  exact ⟨δ, hδ, EFact.rename_of_enc hv⟩

/-! #### Unifying -/

/-- The equational fact produced by Unifying. -/
def unOut (f₁ f₂ : DFact F) (σ : Nat → Term F) : EFact F :=
  ⟨f₁.R, f₂.R, f₁.side.subst σ ++ f₂.side.subst σ⟩

def unPat (f₁ f₂ : DFact F) : EFact F := ⟨f₁.R, f₂.R, f₁.side ++ f₂.side⟩

theorem unOut_enc {f₁ f₂ : DFact F} {σ : Nat → Term F} (hs₁ : f₁.Sep) (hs₂ : f₂.Sep)
    (hσ : IsMGU σ f₂.t f₁.t) (hdisj : ∀ x, f₁.Vars x → ¬ f₂.Vars x) :
    (unOut f₁ f₂ σ).enc = (unPat f₁ f₂).enc.map (Term.subst σ) := by
  have fix : ∀ z, f₁.RV z ∨ f₂.RV z → σ z = .var z := by
    intro z hz
    apply hσ.2.2.1
    · intro h
      rcases hz with hz | hz
      · exact hdisj z (DFact.vars_iff.2 (Or.inl hz)) (DFact.vars_iff.2 (Or.inr (Or.inl h)))
      · exact hs₂ z hz (Or.inl h)
    · intro h
      rcases hz with hz | hz
      · exact hs₁ z hz (Or.inl h)
      · exact hdisj z (DFact.vars_iff.2 (Or.inr (Or.inl h))) (DFact.vars_iff.2 (Or.inl hz))
  have fixR : ∀ M : Term F, (∀ z, M.vars z → f₁.RV z ∨ f₂.RV z) → M = M.subst σ := fun M hM =>
    ((Term.subst_congr (τ := Term.idS) fun z hz => fix z (hM z hz)).trans (Term.subst_id _)).symm
  simp only [unOut, unPat, EFact.enc, List.map_cons]
  refine congr (congrArg _ (fixR _ fun z h => Or.inl (Or.inl h)))
    (congr (congrArg _ (fixR _ fun z h => Or.inr (Or.inl h))) ?_)
  rw [show f₁.side.subst σ ++ f₂.side.subst σ = Side.subst σ (f₁.side ++ f₂.side)
    by simp [Side.subst], Side.enc_subst]
  intro p hp
  apply fix
  rcases List.mem_append.1 hp with hp | hp
  · exact Or.inl (Or.inr ⟨p, hp, rfl⟩)
  · exact Or.inr (Or.inr ⟨p, hp, rfl⟩)

theorem unifying_unique {x g : DFact F} (hx : x.Sep) (hg : g.Sep)
    {α β : Nat → Nat} (hα : Bijective α) (hβ : Bijective β) {σ : Nat → Term F}
    (hσ : IsMGU σ (g.rename β).t (x.rename α).t)
    (hdisj : ∀ z, (x.rename α).Vars z → ¬ (g.rename β).Vars z)
    {α' β' : Nat → Nat} (hα' : Bijective α') (hβ' : Bijective β') {σ' : Nat → Term F}
    (hσ' : IsMGU σ' (g.rename β').t (x.rename α').t)
    (hdisj' : ∀ z, (x.rename α').Vars z → ¬ (g.rename β').Vars z) :
    EFact.Equiv (unOut (x.rename α) (g.rename β) σ) (unOut (x.rename α') (g.rename β') σ') := by
  obtain ⟨γ, hγ, e1, e2⟩ := combine_facts hα hα' hβ hβ' hdisj hdisj'
  have hs₁ := DFact.sep_rename hx hα
  have hs₂ := DFact.sep_rename hg hβ
  rw [e1] at hσ' hdisj' ⊢; rw [e2] at hσ' hdisj' ⊢
  generalize x.rename α = f₁ at *
  generalize g.rename β = f₂ at *
  have o1 := unOut_enc hs₁ hs₂ hσ hdisj
  have o2 := unOut_enc (DFact.sep_rename hs₁ hγ) (DFact.sep_rename hs₂ hγ) hσ' hdisj'
  have hp : unPat (f₁.rename γ) (f₂.rename γ) = (unPat f₁ f₂).rename γ := by
    simp [unPat, DFact.rename, EFact.rename, Side.rename_append]
  rw [hp, EFact.enc_rename] at o2
  obtain ⟨δ, hδ, hv⟩ := mgu_variant hγ hσ hσ' (unPat f₁ f₂).enc
  rw [← o1, ← o2] at hv
  exact ⟨δ, hδ, EFact.rename_of_enc hv⟩

/-! #### Narrowing -/

theorem Ctx.subst_subst (σ τ : Nat → Term F) (C : Ctx F) :
    (C.subst σ).subst τ = C.subst (Term.comp σ τ) := by
  induction C with
  | hole => rfl
  | app f pre C post ih =>
    simp only [Ctx.subst, Ctx.bind] at ih ⊢
    rw [ih]
    simp only [List.map_map, Ctx.app.injEq, true_and]
    refine ⟨List.map_congr_left fun t _ => ?_, List.map_congr_left fun t _ => ?_⟩ <;>
      exact Term.subst_subst σ τ t

theorem Ctx.subst_congr {σ τ : Nat → Term F} {C : Ctx F} {u : Term F}
    (h : ∀ z, (C.fill u).vars z → σ z = τ z) : C.subst σ = C.subst τ := by
  induction C with
  | hole => rfl
  | app f pre C post ih =>
    simp only [Ctx.subst, Ctx.bind] at ih ⊢
    simp only [Ctx.fill, Term.vars, Term.occ_app, List.mem_append, List.mem_cons] at h
    rw [ih fun z hz => h z ⟨_, Or.inr (Or.inl rfl), hz⟩]
    simp only [Ctx.app.injEq, true_and]
    refine ⟨List.map_congr_left fun t ht => ?_, List.map_congr_left fun t ht => ?_⟩
    · exact Term.subst_congr fun z hz => h z ⟨t, Or.inl ht, hz⟩
    · exact Term.subst_congr fun z hz => h z ⟨t, Or.inr (Or.inr ht), hz⟩

/-- The deduction fact produced by Narrowing. -/
def nOut (f : DFact F) (C : Ctx F) (r : Term F) (σ : Nat → Term F) : DFact F :=
  ⟨f.R, (C.fill r).subst σ, f.side.subst σ⟩

def nPat (f : DFact F) (C : Ctx F) (r : Term F) : DFact F := ⟨f.R, C.fill r, f.side⟩

theorem nOut_enc {f : DFact F} {C : Ctx F} {t l r : Term F} {σ : Nat → Term F} (hs : f.Sep)
    (hft : f.t = C.fill t) (hσ : IsMGU σ l t) (hdisj : ∀ x, f.Vars x → ¬ l.vars x) :
    (nOut f C r σ).enc = (nPat f C r).enc.map (Term.subst σ) := by
  have fix : ∀ z, f.RV z → σ z = .var z := by
    intro z hz
    apply hσ.2.2.1
    · exact hdisj z (DFact.vars_iff.2 (Or.inl hz))
    · intro h; exact hs z hz (Or.inl (by rw [hft]; exact Ctx.fill_occ h))
  simp only [nOut, nPat, DFact.enc, List.map_cons]
  refine congr (congrArg _ ?_) (congr (congrArg _ rfl) ?_)
  · exact ((Term.subst_congr (τ := Term.idS) fun z hz => fix z (Or.inl hz)).trans
      (Term.subst_id _)).symm
  · rw [Side.enc_subst]; exact fun p hp => fix _ (Or.inr ⟨p, hp, rfl⟩)

/-- **Narrowing** a fact at the same position with the same rule produces, from renamings
of the same fact, facts that are equal up to renaming. -/
theorem narrowing_unique {x : DFact F} (hx : x.Sep) {C₀ : Ctx F} {t₀ : Term F}
    (hxt : x.t = C₀.fill t₀) {l r : Term F} (hr : ∀ z, r.vars z → l.vars z)
    {α : Nat → Nat} (hα : Bijective α) {σ : Nat → Term F}
    (hσ : IsMGU σ l (t₀.subst (Term.ren α))) (hdisj : ∀ z, (x.rename α).Vars z → ¬ l.vars z)
    {α' : Nat → Nat} (hα' : Bijective α') {σ' : Nat → Term F}
    (hσ' : IsMGU σ' l (t₀.subst (Term.ren α'))) (hdisj' : ∀ z, (x.rename α').Vars z → ¬ l.vars z) :
    DFact.Equiv (nOut (x.rename α) (C₀.subst (Term.ren α)) r σ)
      (nOut (x.rename α') (C₀.subst (Term.ren α')) r σ') := by
  have hl : ∀ {β}, (∀ z, (x.rename β).Vars z → ¬ l.vars z) → ∀ z,
      listVars (x.enc.map (Term.subst (Term.ren β))) z →
      ¬ listVars ([l].map (Term.subst (Term.ren fun x => x))) z := by
    intro β hd z h1 h2
    rw [← DFact.enc_rename] at h1; rw [map_ren_id] at h2
    exact hd z (DFact.vars_enc.2 h1) (by simpa [listVars] using h2)
  obtain ⟨γ, hγ, h1, h2⟩ := combine_lists (A := x.enc) (B := [l]) hα hα' Bijective.id
    Bijective.id (hl hdisj) (hl hdisj')
  have hfix : ∀ z, l.vars z → γ z = z := fun z hz => h2 z ⟨l, by simp, hz⟩
  have hxv : ∀ z, x.t.vars z → listVars x.enc z := fun z hz => ⟨x.t, by simp [DFact.enc], hz⟩
  have e1 := DFact.rename_of_agree h1
  have eC : C₀.subst (Term.ren α') = (C₀.subst (Term.ren α)).subst (Term.ren γ) := by
    rw [Ctx.subst_subst]
    exact Ctx.subst_congr (u := t₀) fun z hz => by
      rw [← hxt] at hz; simp [Term.comp, Term.ren, h1 z (hxv z hz)]
  have et : t₀.subst (Term.ren α') = (t₀.subst (Term.ren α)).subst (Term.ren γ) := by
    rw [Term.ren_comp]
    exact Term.ren_congr fun z hz => (h1 z (hxv z (by rw [hxt]; exact Ctx.fill_occ hz))).symm
  have el : l = l.subst (Term.ren γ) := by
    conv => lhs; rw [← Term.ren_id l]
    exact Term.ren_congr fun z hz => (hfix z hz).symm
  have er : r = r.subst (Term.ren γ) := by
    conv => lhs; rw [← Term.ren_id r]
    exact Term.ren_congr fun z hz => (hfix z (hr z hz)).symm
  have hs₁ := DFact.sep_rename hx hα
  have hft : (x.rename α).t = (C₀.subst (Term.ren α)).fill (t₀.subst (Term.ren α)) := by
    simp only [DFact.rename, hxt, Ctx.subst_fill]
  rw [e1] at hdisj'; rw [e1, eC]; rw [et] at hσ'
  generalize x.rename α = f at *
  generalize C₀.subst (Term.ren α) = C at *
  generalize t₀.subst (Term.ren α) = t at *
  have o1 := nOut_enc (r := r) hs₁ hft hσ hdisj
  have hft' : (f.rename γ).t = (C.subst (Term.ren γ)).fill (t.subst (Term.ren γ)) := by
    simp only [DFact.rename, hft, Ctx.subst_fill]
  have o2 := nOut_enc (r := r) (DFact.sep_rename hs₁ hγ) hft' hσ' hdisj'
  have hp : nPat (f.rename γ) (C.subst (Term.ren γ)) r = (nPat f C r).rename γ := by
    simp only [nPat, DFact.rename, Ctx.subst_fill, ← er]
  rw [hp, DFact.enc_rename] at o2
  rw [el] at hσ'
  obtain ⟨δ, hδ, hv⟩ := mgu_variant hγ hσ hσ' (nPat f C r).enc
  rw [← o1, ← o2] at hv
  exact ⟨δ, hδ, DFact.rename_of_enc hv⟩

end CK
