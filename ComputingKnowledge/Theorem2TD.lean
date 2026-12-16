import ComputingKnowledge.Theorem2Gen
import ComputingKnowledge.TDTermination

/-!
# Theorem 2 for `E_td`

The invariant of Lemma 12 (`TInv`) holds along the optimized saturation (F-Solving′ keeps it),
its solved facts have the shapes of `SShape` (`[f(t₁, t₂, t₃, x) | x]` has a single variable),
and, for a frame in normal form, Narrowing only applies at the root of symbol facts: neither
`td(t₁, t₂, t₃)` nor `f(t₁, t₂, t₃, x)` can be narrowed, since `f(t₁, t₂, t₃, t₄)` is a subterm of
the frame, hence in normal form.
-/

namespace CK.TDT

open CK

variable {sig : Signature TD} {ϕ : Frame TD}

/-- A generated ground term is built from generated terms of `G(ϕ)`, using also `f(A, B, C, ·)`
for `[f(A, B, C, x) | x]` in the facts. -/
theorem builtT_of_gen_ground {Fs : List (DFact TD)} (hinv : TInv sig ϕ Fs) {N u : Term TD}
    (h : Gen Fs N u) (S : List (Term TD)) :
    u.Ground → BuiltT sig (LeafT ϕ Fs S) (S4 ϕ Fs) u := by
  induction h with
  | var x =>
    intro hu; obtain ⟨n, hn⟩ := hu _ .here; cases hn
  | fact f hf hs σ ρ gu _ _ _ ih =>
    intro hu
    cases solved_shapeT hinv (memRen_self hf) hs with
    | ground _ hG hgen =>
      rw [Term.subst_ground hG.ground]; exact .base (Or.inr ⟨hG, hgen⟩)
    | sym g ys hg _ hl h3 h4 =>
      rw [h3, Term.subst_app] at hu ⊢
      refine .app g _ hg (by simp [hl]) fun t ht => ?_
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ht
      have hv' : v ∈ f.side.map Prod.snd := by rw [h4]; exact hv
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv'
      exact ih p hp fun a ha => hu a (Term.occ_app.2 ⟨_, ht, ha⟩)
    | t4 A B C x h3 h4 hw hs4 =>
      have e : f.t.subst σ = fT A B C (σ x) := by rw [h3, fT_subst_ground hw, Term.subst_var]
      rw [e] at hu ⊢
      have hv' : Term.var x ∈ f.side.map Prod.snd := by rw [h4]; simp
      obtain ⟨p, hp, hpx⟩ := List.mem_map.1 hv'
      have := ih p hp (by
        rw [hpx, Term.subst_var]; exact fun a ha => hu a (Term.occ_app.2 ⟨_, by simp, ha⟩))
      rw [hpx, Term.subst_var] at this
      exact .f4 hs4 this

/-- How a ground term `f(A, B, C, D)` is generated: from a fact `[f(A, B, C, x) | x]` or
`[f(A, B, C, D) | ∅]` (then `f(A, B, C, D')` is an extended subterm of the frame), or by
applying `f` to generated terms. -/
theorem gen_fT {Fs : List (DFact TD)} (hinv : TInv sig ϕ Fs) {N A B C D : Term TD}
    (h : Gen Fs N (fT A B C D)) :
    Wit ϕ A B C ∨ (TD.f ∈ sig.syms ∧ sig.ar TD.f = 4 ∧ Generated Fs A ∧ Generated Fs B ∧
      Generated Fs C) := by
  generalize he : fT A B C D = w at h
  cases h with
  | var x => cases he
  | fact f hf hs σ ρ gu _ hgen =>
    cases solved_shapeT hinv (memRen_self hf) hs with
    | ground _ hG _ =>
      rw [Term.subst_ground hG.ground] at he
      rcases hG with hx | ⟨A', B', C', ht, _⟩
      · exact Or.inl ⟨D, he ▸ hx⟩
      · rw [ht] at he; cases he
    | sym g ys hg _ hl h3 h4 =>
      right
      rw [h3, Term.subst_app] at he
      simp only [Term.app.injEq] at he
      obtain ⟨rfl, he⟩ := he
      have hlen : ys.length = 4 := by have := congrArg List.length he; simp at this; omega
      have hgenv : ∀ a ∈ [A, B, C, D], Generated Fs a := by
        intro a ha
        rw [he] at ha
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
        have : t ∈ f.side.map Prod.snd := h4 ▸ ht
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 this
        exact ⟨_, hgen p hp⟩
      exact ⟨hg, by omega, hgenv A (by simp), hgenv B (by simp), hgenv C (by simp)⟩
    | t4 A' B' C' x h3 _ hw _ =>
      left
      rw [h3, fT_subst_ground hw] at he
      simp only [Term.app.injEq, List.cons.injEq, true_and] at he
      obtain ⟨rfl, rfl, rfl, _⟩ := he
      exact hw

theorem not_var_ground' {x : Nat} : ¬ (Term.var x : Term TD).Ground := fun h => by
  obtain ⟨n, hn⟩ := h _ .here; cases hn

theorem iso_drop {f : DFact TD} {R' : Term TD} {pre post : Side TD} {X : Nat} {u : Term TD}
    {x : Nat} (hside : f.side = pre ++ (X, u) :: post) (hug : u.Ground) (h : Iso f x) :
    Iso ⟨R', f.t, pre ++ post⟩ x := by
  obtain ⟨h1, h2⟩ := h
  rw [hside] at h1 h2
  refine ⟨?_, fun s hs => h2 s ?_⟩
  · rcases mem_side_split h1 with e | h
    · exact absurd (e ▸ hug) not_var_ground'
    · exact h
  · simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hs ⊢
    rcases hs with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

theorem w_drop {f : DFact TD} {R' : Term TD} {pre post : Side TD} {X : Nat} {u : Term TD}
    {A B C : Term TD} (hside : f.side = pre ++ (X, u) :: post) (h : W ϕ f A B C) :
    W ϕ ⟨R', f.t, pre ++ post⟩ A B C ∨ ∃ D, u = fT A B C D := by
  rcases h with hw | ⟨D, hD⟩
  · exact Or.inl (Or.inl hw)
  · rw [hside] at hD
    rcases mem_side_split hD with e | h
    · exact Or.inr ⟨D, e.symm⟩
    · exact Or.inl (Or.inr ⟨D, h⟩)

/-- F-Solving′ keeps the invariant of Lemma 12. -/
theorem goodT_gSolving (hsig : TD.td ∈ sig.syms ∧ sig.ar TD.td = 3) {kb : KB TD}
    (hinv : TInv sig ϕ kb.facts)
    (hcov : ∀ f ∈ initFacts sig ϕ, Covered kb f) {f₁ : DFact TD} (h₁ : MemRen f₁ kb.facts)
    {pre post : Side TD} {X : Nat} {u N : Term TD} (hside : f₁.side = pre ++ (X, u) :: post)
    (hug : u.Ground) (hgen : Gen kb.facts N u) :
    GoodT sig ϕ kb.facts ⟨f₁.R.subst (Term.upd Term.idS X N), f₁.t, pre ++ post⟩ := by
  obtain ⟨x, hx, α, hα, rfl⟩ := h₁
  have hxs : ¬ x.Solved := fun h => by
    obtain ⟨y, hy⟩ := Side.solved_rename' h α (X, u) (by
      rw [show (x.rename α).side = x.side.rename α from rfl] at hside; rw [hside]; simp)
    have hy' : u = .var y := hy
    rw [hy'] at hug; exact not_var_ground' hug
  have gb : ∀ a, Generated kb.facts a → a.Ground →
      BuiltT sig (LeafT ϕ kb.facts ((pre ++ post).map Prod.snd)) (S4 ϕ kb.facts) a :=
    fun a ⟨N', h⟩ hg => builtT_of_gen_ground hinv h _ hg
  have gfT : ∀ A B C D, u = fT A B C D → A.Ground ∧ B.Ground ∧ C.Ground := by
    rintro A B C D rfl
    exact ⟨fun a ha => hug a (Term.occ_app.2 ⟨_, by simp, ha⟩),
      fun a ha => hug a (Term.occ_app.2 ⟨_, by simp, ha⟩),
      fun a ha => hug a (Term.occ_app.2 ⟨_, by simp, ha⟩)⟩
  rcases hinv.2 x hx hxs with ⟨w, hw, hsub⟩ | hG | ⟨A, B, C, ht, hW⟩ | ⟨A, B, C, y, ht, hW, hI⟩
  · apply goodT_of_pre hcov
    refine ⟨(w.subst (Term.ren α)).subst Term.idS, ?_, ?_⟩
    · refine BuiltT.subst (σ := Term.idS) ?_ (BuiltT.subst (σ := Term.ren α)
        (T' := LeafT ϕ kb.facts ((x.rename α).side.map Prod.snd)) ?_ hw)
      · intro τ hτ
        rw [Term.subst_id]
        rcases hτ with hτ | hτ
        · rw [hside] at hτ
          simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hτ
          rcases hτ with h | rfl | h
          · exact .base (Or.inl (by simp [h]))
          · exact builtT_of_gen_ground hinv hgen _ hug
          · exact .base (Or.inl (by simp [h]))
        · exact .base (Or.inr hτ)
      · intro τ hτ
        rcases hτ with hτ | ⟨hg, hgen'⟩
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hτ
          refine .base (Or.inl ?_)
          show _ ∈ (x.side.rename α).map Prod.snd
          simp only [Side.rename, List.map_map]
          exact List.mem_map_of_mem (f := Prod.snd ∘ fun p => (α p.1, p.2.subst (Term.ren α))) hp
        · rw [Term.subst_ground hg.ground]; exact .base (Or.inr ⟨hg, hgen'⟩)
    · rw [Term.subst_id]
      exact hsub.subst (Term.ren α)
  · apply goodT_of_G
    show G ϕ (x.t.subst (Term.ren α))
    rw [Term.subst_ground hG.ground]; exact hG
  · have ht' : (x.rename α).t = tdT (A.subst (Term.ren α)) (B.subst (Term.ren α))
        (C.subst (Term.ren α)) := by
      show x.t.subst (Term.ren α) = _; rw [ht]; simp
    rcases w_drop (R' := (x.R.subst (Term.ren α)).subst (Term.upd Term.idS X N)) hside
      (hW.rename α) with hW' | ⟨D, hD⟩
    · exact goodT_of_td ⟨_, _, _, ht', hW'⟩
    · obtain ⟨gA, gB, gC⟩ := gfT _ _ _ _ hD
      rw [hD] at hgen
      rcases gen_fT hinv hgen with hw | ⟨_, _, hA, hB, hC⟩
      · exact goodT_of_td ⟨_, _, _, ht', Or.inl hw⟩
      · apply goodT_of_pre hcov
        refine ⟨tdT _ _ _, .app TD.td _ hsig.1 (by simp [hsig.2]) ?_, by dsimp only; rw [ht']; exact Sub.refl _⟩
        intro t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl
        · exact gb _ hA gA
        · exact gb _ hB gB
        · exact gb _ hC gC
  · have ht' : (x.rename α).t = fT (A.subst (Term.ren α)) (B.subst (Term.ren α))
        (C.subst (Term.ren α)) (.var (α y)) := by
      show x.t.subst (Term.ren α) = _; rw [ht]; simp [Term.ren]
    have hI' := iso_drop (R' := (x.R.subst (Term.ren α)).subst (Term.upd Term.idS X N)) hside hug
      (hI.rename hα)
    rcases w_drop (R' := (x.R.subst (Term.ren α)).subst (Term.upd Term.idS X N)) hside
      (hW.rename α) with hW' | ⟨D, hD⟩
    · exact goodT_of_f ⟨_, _, _, _, ht', hW', hI'⟩
    · obtain ⟨gA, gB, gC⟩ := gfT _ _ _ _ hD
      rw [hD] at hgen
      rcases gen_fT hinv hgen with hw | ⟨hf, hf4, hA, hB, hC⟩
      · exact goodT_of_f ⟨_, _, _, _, ht', Or.inl hw, hI'⟩
      · apply goodT_of_pre hcov
        refine ⟨fT _ _ _ (.var (α y)), .app TD.f _ hf (by simp [hf4]) ?_,
          by dsimp only; rw [ht']; exact Sub.refl _⟩
        intro t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl
        · exact gb _ hA gA
        · exact gb _ hB gB
        · exact gb _ hC gC
        · exact .base (Or.inl hI'.1)

/-- The invariant of Lemma 12 holds along the optimized saturation. -/
theorem inv_reachT_opt (hsig : TD.td ∈ sig.syms ∧ sig.ar TD.td = 3)
    {ch : RecipeChoice TD} {gch : GroundChoice TD} {kb₀ kb : KB TD}
    (hinit : Init ch sig ϕ kb₀) (hsat : OptStar Rtd ch (some gch) kb₀ kb) :
    TInv sig ϕ kb.facts := by
  induction hsat with
  | refl => exact inv_initT hinit
  | tail a hs ih =>
    have hwf := oreachable_wf hinit (.tail a hs)
    have hvk := oreachable_varsOK hinit (.tail a hs)
    have hcov := oreachable_covered hinit a
    cases hs with
    | narrowing f hf hs C t hft htv l r hlr σ hσ hd hu =>
      exact inv_updateT ih hu hwf hvk (goodT_narrowing ih hcov hf hs hft htv hlr hσ hd)
    | fSolving f₁ f₂ h₁ h₂ hs₂ pre post X u hside _ huv _ σ hσ hd hu =>
      exact inv_updateT ih hu hwf hvk (goodT_fSolving hsig ih hcov h₁ h₂ hs₂ hside huv hσ hd)
    | unifying => exact ih
    | eSolving => exact ih
    | ground h =>
      cases h with
      | fSolving' f₁ h₁ pre post X u hside hX hug hgen π hπ hdisj hu =>
        exact inv_updateT ih hu hwf hvk
          (goodT_gSolving hsig ih hcov h₁ hside hug (hgen.ren_ground hug π))
      | eSolving' => exact ih

theorem shapeT {Fs : List (DFact TD)} (hinv : TInv sig ϕ Fs) {f : DFact TD}
    (hf : MemRen f Fs) (hs : f.Solved) : SShape sig f := by
  cases solved_shapeT hinv hf hs with
  | ground h1 hG _ => exact .ground h1 hG.ground
  | sym g ys hg hnd hl h3 h4 => exact .sym g ys hg hnd hl h3 h4
  | t4 A B C x h3 h4 hw _ =>
    obtain ⟨hA, hB, hC⟩ := hw.ground
    exact .one TD.f [A, B, C] [] x (by
      intro a ha
      simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact hA
      · exact hB
      · exact hC) h3 h4

/-- `f(A, f(b₀, b₁, C, A), C, D)` is reducible (fourth rule). -/
theorem not_nf_fT {A C D b0 b1 : Term TD} : ¬ NormalForm Rtd (fT A (fT b0 b1 C A) C D) := by
  intro hnf
  let θ : Nat → Term TD := fun z =>
    if z = 0 then b0 else if z = 1 then b1 else if z = 2 then C else if z = 3 then A else D
  have hlr : (fT (.var 3) (fT (.var 0) (.var 1) (.var 2) (.var 3)) (.var 2) (.var 4),
      fT (.var 0) (.var 1) (.var 2) (.var 4)) ∈ Rtd.rules := by simp [Rtd]
  have e : fT A (fT b0 b1 C A) C D = (Ctx.hole : Ctx TD).fill
      ((fT (.var 3) (fT (.var 0) (.var 1) (.var 2) (.var 3)) (.var 2) (.var 4)).subst θ) := by
    simp [θ, Ctx.fill]
  rw [e] at hnf
  exact hnf _ (Step.mk _ _ _ θ hlr)

theorem narrowT (hnf : FrameNF Rtd ϕ) {Fs : List (DFact TD)} (hinv : TInv sig ϕ Fs)
    {f : DFact TD} {C : Ctx TD} {t l r : Term TD} {σ : Nat → Term TD}
    (hf : MemRen f Fs) (hs : f.Solved) (hft : f.t = C.fill t) (htv : ∀ x, t ≠ .var x)
    (hlr : (l, r) ∈ Rtd.rules) (hσ : IsMGU σ l t) :
    ∃ g ∈ sig.syms, ∃ ys : List Nat, ys.Nodup ∧ ys.length = sig.ar g ∧
      f.t = .app g (ys.map Term.var) ∧ f.side.map Prod.snd = ys.map Term.var := by
  have nf : ∀ A B C D, Gx ϕ (fT A B C D) → ∀ b0 b1, B = fT b0 b1 C A → False := by
    intro A B C D hD b0 b1 hB
    subst hB
    exact not_nf_fT (ext_nf hnf hD)
  have hroot_td : ∀ A B C, Wit ϕ A B C → t = tdT A B C → False := by
    rintro A B C ⟨D, hD⟩ rfl
    have hg : (tdT A B C).Ground := G.ground (Or.inr ⟨A, B, C, rfl, D, hD⟩)
    have e := hσ.1
    rw [Term.subst_ground hg] at e
    simp only [Rtd, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlr
    rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [Term.subst_app, Term.subst_var, List.map_cons, List.map_nil, Term.app.injEq,
        reduceCtorEq, false_and, List.cons.injEq, true_and] at e
    obtain ⟨h3, hB, h2, -⟩ := e
    exact nf A B C D hD (σ 0) (σ 1) (by rw [← hB, h2, h3])
  have hroot_f : ∀ A B C x, Wit ϕ A B C → t = fT A B C (.var x) → False := by
    rintro A B C x hw rfl
    obtain ⟨D, hD⟩ := hw
    have e := hσ.1
    rw [fT_subst_ground ⟨D, hD⟩] at e
    simp only [Rtd, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlr
    rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [Term.subst_app, Term.subst_var, List.map_cons, List.map_nil, Term.app.injEq,
        reduceCtorEq, false_and, List.cons.injEq, true_and] at e
    obtain ⟨h3, hB, h2, -⟩ := e
    exact nf A B C D hD (σ 0) (σ 1) (by rw [← hB, h2, h3])
  cases solved_shapeT hinv hf hs with
  | ground _ hG _ =>
    exfalso
    rcases hG with hgx | ⟨A, B, C', ht, D, hD⟩
    · exact no_narrow_nf (ext_nf hnf hgx) hgx.ground hft hlr hσ
    · rw [ht] at hft
      have hC := args_narrow_hole (g := TD.td) (as := [A, B, C']) (by
        intro a ha
        have hga : Gx ϕ a := hD.arg (by simp at ha ⊢; rcases ha with rfl | rfl | rfl <;> simp)
        exact ⟨hga.ground, ext_nf hnf hga⟩) hft hlr hσ
      subst hC
      exact hroot_td A B C' ⟨D, hD⟩ hft.symm
  | sym g ys hg hnd hl h3 h4 => exact ⟨g, hg, ys, hnd, hl, h3, h4⟩
  | t4 A B C' x h3 _ hw _ =>
    exfalso
    rw [h3] at hft
    obtain ⟨D, hD⟩ := hw
    have hC := one_narrow_hole (g := TD.f) (A := [A, B, C']) (B := []) (x := x) (by
        intro a ha
        have hga : Gx ϕ a := hD.arg (by simp at ha ⊢; rcases ha with rfl | rfl | rfl <;> simp)
        exact ⟨hga.ground, ext_nf hnf hga⟩) hft htv hlr hσ
    subst hC
    exact hroot_f A B C' x ⟨D, hD⟩ hft.symm

/-- `td(t₁, t₂, t₃)` from `f(t₁, t₂, t₃, t₄)`. -/
def tdP : Term TD → Proj TD
  | .app .f [a, b, c, _] => ⟨tdT a b c, []⟩
  | t => ⟨t, []⟩

/-- `f(t₁, t₂, t₃, x)` from `f(t₁, t₂, t₃, t₄)`. -/
def f4P : Term TD → Proj TD
  | .app .f [a, b, c, _] => ⟨fT a b c (.var 0), [.var 0]⟩
  | t => ⟨t, []⟩

/-- The labels of the solved facts, from a list `L` containing the subterms of the frame. -/
def QTdL (sig : Signature TD) (L : List (Term TD)) : List (Proj TD) :=
  L.map (fun t => ⟨t, []⟩) ++ L.map tdP ++ sig.syms.map (fun g => symProj g (sig.ar g)) ++
    L.map f4P

theorem labelT (hnf : FrameNF Rtd ϕ) {L : List (Term TD)} (hL : Covers ϕ L)
    {Fs : List (DFact TD)} (hinv : TInv sig ϕ Fs) {f : DFact TD} (hf : f ∈ Fs)
    (hs : f.Solved) : ∃ q ∈ QTdL sig L, Proj.Equiv q f.proj := by
  have hmem : ∀ q, q ∈ QTdL sig L → ∃ q' ∈ QTdL sig L, Proj.Equiv q' q :=
    fun q hq => ⟨q, hq, Proj.Equiv.refl _⟩
  rcases hinv.1 f hf hs with ⟨h1, h2⟩ | ⟨g, hg, hq⟩ | ⟨A, B, C, x, ht, hside, D, hD⟩
  · have : f.proj = ⟨f.t, []⟩ := by simp [DFact.proj, h1]
    rw [this]
    rcases h2 with h2 | ⟨A, B, C, ht, D, hD⟩
    · exact hmem _ (by simp only [QTdL, List.mem_append]; exact Or.inl (Or.inl (Or.inl
        (List.mem_map_of_mem (ext_mem hnf hL h2)))))
    · rw [ht]
      exact hmem _ (by
        simp only [QTdL, List.mem_append]
        exact Or.inl (Or.inl (Or.inr (List.mem_map_of_mem (f := tdP) (ext_mem hnf hL hD)))))
  · exact ⟨_, by simp only [QTdL, List.mem_append]; exact Or.inl (Or.inr
      (List.mem_map_of_mem hg)), hq⟩
  · obtain ⟨hA, hB, hC⟩ := (show Wit ϕ A B C from ⟨D, hD⟩).ground
    refine ⟨⟨fT A B C (.var 0), [.var 0]⟩, by
      simp only [QTdL, List.mem_append]
      exact Or.inr (List.mem_map_of_mem (f := f4P) (ext_mem hnf hL hD)),
      swap 0 x, swap_bij 0 x, ?_⟩
    have : f.proj = ⟨fT A B C (.var x), [.var x]⟩ := by simp [DFact.proj, ht, hside]
    rw [this]
    simp [Term.subst_ground hA, Term.subst_ground hB, Term.subst_ground hC, Term.ren, swap]

/-- The specification of `E_td` for the generic Theorem 2. -/
def specTd (hsig : TD.td ∈ sig.syms ∧ sig.ar TD.td = 3) (hnf : FrameNF Rtd ϕ)
    {L : List (Term TD)} (hL : Covers ϕ L) : T2Spec Rtd sig ϕ where
  Inv := TInv sig ϕ
  reach := fun hinit hsat => inv_reachT_opt hsig hinit hsat
  shape := fun hinv hf hs => shapeT hinv hf hs
  narrow := fun hinv hf hs hft htv hlr hσ => narrowT hnf hinv hf hs hft htv hlr hσ
  Q := QTdL sig L
  label := fun hinv hf hs => labelT hnf hL hinv hf hs

theorem specTd_Q (hsig : TD.td ∈ sig.syms ∧ sig.ar TD.td = 3) (hnf : FrameNF Rtd ϕ)
    {L : List (Term TD)} (hL : Covers ϕ L) : (specTd hsig hnf hL).Q = QTdL sig L := rfl

end CK.TDT

namespace CK.Examples

open CK CK.TDT

/-- **Theorem 2** for `E_td` (assuming, as the paper does, that `td` is in the signature): the
number of steps of the optimized saturation (with a uniform `⊕` and a stable choice of recipes
for ground side conditions) from a frame in normal form is polynomial in the number of
subterms of the frame. -/
theorem theorem2_td (sig : Signature TD) (hsig : TD.td ∈ sig.syms ∧ sig.ar TD.td = 3) :
    ∃ c d : Nat, ∀ (ch : RecipeChoice TD) (gch : GroundChoice TD), Uniform ch →
      GChoiceStable gch → ∀ (ϕ : Frame TD) (L : List (Term TD)) (n : Nat),
        FrameNF Rtd ϕ → Covers ϕ L → ORun Rtd ch gch sig ϕ n →
          n ≤ c * (L.length + 1) ^ d :=
  theorem2G Rtd_terminating (sig.syms.length + 3) 1 fun _ L hnf hL =>
    ⟨specTd hsig hnf hL, by
      rw [specTd_Q]
      simp only [QTdL, List.length_append, List.length_map, Nat.pow_one]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have := Nat.zero_le (sig.syms.length * L.length)
      omega⟩

end CK.Examples
