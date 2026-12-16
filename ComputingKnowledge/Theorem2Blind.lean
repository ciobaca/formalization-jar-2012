import ComputingKnowledge.Theorem2Gen
import ComputingKnowledge.BlindTermination

/-!
# Theorem 2 for `E_blind`

The invariant of Lemma 13 (`BInv`) holds along the optimized saturation (F-Solving′ keeps it),
its solved facts have the shapes of `SShape` (`[sign(t, x) | x]` and `[sign(x, t) | x]` have a
single variable), and, for a frame in normal form, Narrowing only applies at the root of symbol
facts.
-/

namespace CK.BlindT

open CK

variable {sig : Signature Blind} {ϕ : Frame Blind}

/-- A generated ground term is built from generated ground terms whose strict subterms are
extended subterms of the frame, using also `sign(t, ·)` and `sign(·, t)` for the facts
`[sign(t, x) | x]` and `[sign(x, t) | x]`. -/
theorem builtB_of_gen_ground {Fs : List (DFact Blind)} (hinv : BInv sig ϕ Fs) {N u : Term Blind}
    (h : Gen Fs N u) (S : List (Term Blind)) :
    u.Ground → BuiltB sig (LeafB ϕ Fs S) (S1 ϕ Fs) (S2 ϕ Fs) u := by
  induction h with
  | var x =>
    intro hu; obtain ⟨n, hn⟩ := hu _ .here; cases hn
  | fact f hf hs σ ρ gu _ _ _ ih =>
    intro hu
    have hx : ∀ x, f.side.map Prod.snd = [.var x] → (σ x).Ground →
        BuiltB sig (LeafB ϕ Fs S) (S1 ϕ Fs) (S2 ϕ Fs) (σ x) := by
      intro x h4 hg
      have hv' : Term.var x ∈ f.side.map Prod.snd := by rw [h4]; simp
      obtain ⟨p, hp, hpx⟩ := List.mem_map.1 hv'
      have := ih p hp (by rw [hpx, Term.subst_var]; exact hg)
      rwa [hpx, Term.subst_var] at this
    cases solved_shapeB hinv (memRen_self hf) hs with
    | ground _ hg hgen _ _ hsub =>
      rw [Term.subst_ground hg]; exact .base (Or.inr ⟨hg, hgen, hsub⟩)
    | sym g ys hg _ hl h3 h4 =>
      rw [h3, Term.subst_app] at hu ⊢
      refine .app g _ hg (by simp [hl]) fun t ht => ?_
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ht
      have hv' : v ∈ f.side.map Prod.snd := by rw [h4]; exact hv
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv'
      exact ih p hp fun a ha => hu a (Term.occ_app.2 ⟨_, ht, ha⟩)
    | s1 t x h3 h4 hgx hs1 =>
      have e : f.t.subst σ = sgn t (σ x) := by rw [h3]; simp [Term.subst_ground hgx.ground]
      rw [e] at hu ⊢
      exact .s1 hs1 (hx x h4 fun a ha => hu a (Term.occ_app.2 ⟨_, by simp, ha⟩))
    | s2 t x h3 h4 hgx hs2 =>
      have e : f.t.subst σ = sgn (σ x) t := by rw [h3]; simp [Term.subst_ground hgx.ground]
      rw [e] at hu ⊢
      exact .s2 hs2 (hx x h4 fun a ha => hu a (Term.occ_app.2 ⟨_, by simp, ha⟩))

/-- Removing a ground side condition keeps the arguments of `sign` valid. -/
theorem varg_drop {f : DFact Blind} {R' : Term Blind} {pre post : Side Blind} {X : Nat}
    {u τ : Term Blind} (hside : f.side = pre ++ (X, u) :: post) (hug : u.Ground)
    (h : VArg ϕ f τ) : VArg ϕ ⟨R', f.t, pre ++ post⟩ τ := by
  rcases h with hτ | ⟨y, rfl, s, hs, hy⟩
  · exact Or.inl hτ
  · refine Or.inr ⟨y, rfl, s, ?_, hy⟩
    rw [hside] at hs
    simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hs ⊢
    rcases hs with h | rfl | h
    · exact Or.inl h
    · exact absurd hy (Term.ground_noVars hug y)
    · exact Or.inr h

/-- F-Solving′ keeps the invariant of Lemma 13. -/
theorem goodB_gSolving (hsig : Blind.sign ∈ sig.syms ∧ sig.ar Blind.sign = 2) {kb : KB Blind}
    (hinv : BInv sig ϕ kb.facts)
    (hcov : ∀ f ∈ initFacts sig ϕ, Covered kb f) {f₁ : DFact Blind} (h₁ : MemRen f₁ kb.facts)
    {pre post : Side Blind} {X : Nat} {u N : Term Blind} (hside : f₁.side = pre ++ (X, u) :: post)
    (hug : u.Ground) (hgen : Gen kb.facts N u) :
    GoodB sig ϕ kb.facts ⟨f₁.R.subst (Term.upd Term.idS X N), f₁.t, pre ++ post⟩ := by
  obtain ⟨x, hx, α, hα, rfl⟩ := h₁
  have hxs : ¬ x.Solved := fun h => by
    obtain ⟨y, hy⟩ := Side.solved_rename' h α (X, u) (by
      rw [show (x.rename α).side = x.side.rename α from rfl] at hside; rw [hside]; simp)
    have hy' : u = .var y := hy
    rw [hy'] at hug; obtain ⟨n, hn⟩ := hug _ .here; cases hn
  have hE1 : ∀ v, S1 ϕ kb.facts v → v.Ground := fun v h => h.gx.ground
  have hE2 : ∀ v, S2 ϕ kb.facts v → v.Ground := fun v h => h.gx.ground
  rcases hinv.2 x hx hxs with ⟨w, hw, hsub⟩ | he | hc
  · apply goodB_of_pre hcov
    refine ⟨(w.subst (Term.ren α)).subst Term.idS, ?_, ?_⟩
    · refine BuiltB.subst (σ := Term.idS) ?_ hE1 hE2 (BuiltB.subst (σ := Term.ren α)
        (T' := LeafB ϕ kb.facts ((x.rename α).side.map Prod.snd)) ?_ hE1 hE2 hw)
      · intro τ hτ
        rw [Term.subst_id]
        rcases hτ with hτ | hτ
        · rw [hside] at hτ
          simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hτ
          rcases hτ with h | rfl | h
          · exact .base (Or.inl (by simp [h]))
          · exact builtB_of_gen_ground hinv hgen _ hug
          · exact .base (Or.inl (by simp [h]))
        · exact .base (Or.inr hτ)
      · intro τ hτ
        rcases hτ with hτ | ⟨hg, hgen', hsubs⟩
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hτ
          refine .base (Or.inl ?_)
          show _ ∈ (x.side.rename α).map Prod.snd
          simp only [Side.rename, List.map_map]
          exact List.mem_map_of_mem (f := Prod.snd ∘ fun p => (α p.1, p.2.subst (Term.ren α))) hp
        · rw [Term.subst_ground hg]; exact .base (Or.inr ⟨hg, hgen', hsubs⟩)
    · rw [Term.subst_id]
      exact hsub.subst (Term.ren α)
  · apply goodB_of_ext
    show Gx ϕ (x.t.subst (Term.ren α))
    rw [Term.subst_ground he.ground]; exact he
  · obtain ⟨A, B, ht, hA, hB⟩ := uinv_c_rename (α := α) hc
    exact goodB_of_sign hsig hcov ⟨A, B, ht, varg_drop hside hug hA, varg_drop hside hug hB⟩

/-- The invariant of Lemma 13 holds along the optimized saturation. -/
theorem inv_reachB_opt (hsig : Blind.sign ∈ sig.syms ∧ sig.ar Blind.sign = 2)
    {ch : RecipeChoice Blind} {gch : GroundChoice Blind} {kb₀ kb : KB Blind}
    (hinit : Init ch sig ϕ kb₀) (hsat : OptStar Rblind ch (some gch) kb₀ kb) :
    BInv sig ϕ kb.facts := by
  induction hsat with
  | refl => exact inv_initB hinit
  | tail a hs ih =>
    have hwf := oreachable_wf hinit (.tail a hs)
    have hvk := oreachable_varsOK hinit (.tail a hs)
    have hcov := oreachable_covered hinit a
    cases hs with
    | narrowing f hf hs C t hft htv l r hlr σ hσ hd hu =>
      exact inv_updateB ih hu hwf hvk (goodB_narrowing hsig ih hcov hf hs hft htv hlr hσ hd)
    | fSolving f₁ f₂ h₁ h₂ hs₂ pre post X u hside _ huv _ σ hσ hd hu =>
      exact inv_updateB ih hu hwf hvk (goodB_fSolving hsig ih hcov h₁ h₂ hs₂ hside huv hσ hd)
    | unifying => exact ih
    | eSolving => exact ih
    | ground h =>
      cases h with
      | fSolving' f₁ h₁ pre post X u hside hX hug hgen π hπ hdisj hu =>
        exact inv_updateB ih hu hwf hvk
          (goodB_gSolving hsig ih hcov h₁ hside hug (hgen.ren_ground hug π))
      | eSolving' => exact ih

theorem shapeB {Fs : List (DFact Blind)} (hinv : BInv sig ϕ Fs) {f : DFact Blind}
    (hf : MemRen f Fs) (hs : f.Solved) : SShape sig f := by
  cases solved_shapeB hinv hf hs with
  | ground h1 hg _ _ _ _ => exact .ground h1 hg
  | sym g ys hg hnd hl h3 h4 => exact .sym g ys hg hnd hl h3 h4
  | s1 A x h3 h4 hgx _ =>
    exact .one Blind.sign [A] [] x (by intro a ha; simp at ha; subst ha; exact hgx.ground) h3 h4
  | s2 A x h3 h4 hgx _ =>
    exact .one Blind.sign [] [A] x (by intro a ha; simp at ha; subst ha; exact hgx.ground) h3 h4

theorem narrowB (hnf : FrameNF Rblind ϕ) {Fs : List (DFact Blind)} (hinv : BInv sig ϕ Fs)
    {f : DFact Blind} {C : Ctx Blind} {t l r : Term Blind} {σ : Nat → Term Blind}
    (hf : MemRen f Fs) (hs : f.Solved) (hft : f.t = C.fill t) (htv : ∀ x, t ≠ .var x)
    (hlr : (l, r) ∈ Rblind.rules) (hσ : IsMGU σ l t) :
    ∃ g ∈ sig.syms, ∃ ys : List Nat, ys.Nodup ∧ ys.length = sig.ar g ∧
      f.t = .app g (ys.map Term.var) ∧ f.side.map Prod.snd = ys.map Term.var := by
  have hroot : ∀ A B : Term Blind, t = sgn A B → False := by
    rintro A B rfl
    simp only [Rblind, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlr
    rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · have := hσ.1; simp at this
  cases solved_shapeB hinv hf hs with
  | ground _ _ _ hgx _ _ =>
    exfalso
    rcases hgx with hgx | ⟨A, B, he, hA, hB⟩
    · exact no_narrow_nf (ext_nf hnf hgx) hgx.ground hft hlr hσ
    · rw [he] at hft
      have hC := args_narrow_hole (g := Blind.sign) (as := [A, B]) (by
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact ⟨hA.ground, ext_nf hnf hA⟩
        · exact ⟨hB.ground, ext_nf hnf hB⟩) hft hlr hσ
      subst hC
      exact hroot A B hft.symm
  | sym g ys hg hnd hl h3 h4 => exact ⟨g, hg, ys, hnd, hl, h3, h4⟩
  | s1 A x h3 _ hgx _ =>
    exfalso
    rw [h3] at hft
    have hC := one_narrow_hole (g := Blind.sign) (A := [A]) (B := []) (x := x)
      (by intro a ha; simp at ha; subst ha; exact ⟨hgx.ground, ext_nf hnf hgx⟩) hft htv hlr hσ
    subst hC
    exact hroot A (.var x) hft.symm
  | s2 A x h3 _ hgx _ =>
    exfalso
    rw [h3] at hft
    have hC := one_narrow_hole (g := Blind.sign) (A := []) (B := [A]) (x := x)
      (by intro a ha; simp at ha; subst ha; exact ⟨hgx.ground, ext_nf hnf hgx⟩) hft htv hlr hσ
    subst hC
    exact hroot (.var x) A hft.symm

/-- The labels of the solved facts, from a list `L` containing the subterms of the frame. -/
def QBlindL (sig : Signature Blind) (L : List (Term Blind)) : List (Proj Blind) :=
  L.map (fun t => ⟨t, []⟩) ++ sig.syms.map (fun g => symProj g (sig.ar g)) ++
    L.map (fun t => ⟨sgn t (.var 0), [.var 0]⟩) ++ L.map (fun t => ⟨sgn (.var 0) t, [.var 0]⟩) ++
    (prodL L L).map (fun p => ⟨sgn p.1 p.2, []⟩)

theorem labelB (hnf : FrameNF Rblind ϕ) {L : List (Term Blind)} (hL : Covers ϕ L)
    {Fs : List (DFact Blind)} (hinv : BInv sig ϕ Fs) {f : DFact Blind} (hf : f ∈ Fs)
    (hs : f.Solved) : ∃ q ∈ QBlindL sig L, Proj.Equiv q f.proj := by
  have hmem : ∀ q, q ∈ QBlindL sig L → ∃ q' ∈ QBlindL sig L, Proj.Equiv q' q :=
    fun q hq => ⟨q, hq, Proj.Equiv.refl _⟩
  rcases hinv.1 f hf hs with ⟨h1, h2⟩ | ⟨g, hg, hq⟩ | ⟨t, h3⟩ | ⟨t, h3⟩ | ⟨h1, t, t', ht, hg1, hg2⟩
  · have : f.proj = ⟨f.t, []⟩ := by simp [DFact.proj, h1]
    rw [this]
    exact hmem _ (by simp only [QBlindL, List.mem_append]; exact Or.inl (Or.inl (Or.inl
      (Or.inl (List.mem_map_of_mem (ext_mem hnf hL h2))))))
  · exact ⟨_, by simp only [QBlindL, List.mem_append]; exact Or.inl (Or.inl (Or.inl
      (Or.inr (List.mem_map_of_mem hg)))), hq⟩
  · obtain ⟨x, ht, hside, hgx⟩ := h3
    refine ⟨⟨sgn t (.var 0), [.var 0]⟩, by
      simp only [QBlindL, List.mem_append]
      exact Or.inl (Or.inl (Or.inr (List.mem_map_of_mem
        (f := fun t => (⟨sgn t (.var 0), [.var 0]⟩ : Proj Blind)) (ext_mem hnf hL hgx)))),
      swap 0 x, swap_bij 0 x, ?_⟩
    have : f.proj = ⟨sgn t (.var x), [.var x]⟩ := by simp [DFact.proj, ht, hside]
    rw [this]
    simp [Term.subst_ground hgx.ground, Term.ren, swap]
  · obtain ⟨x, ht, hside, hgx⟩ := h3
    refine ⟨⟨sgn (.var 0) t, [.var 0]⟩, by
      simp only [QBlindL, List.mem_append]
      exact Or.inl (Or.inr (List.mem_map_of_mem
        (f := fun t => (⟨sgn (.var 0) t, [.var 0]⟩ : Proj Blind)) (ext_mem hnf hL hgx))),
      swap 0 x, swap_bij 0 x, ?_⟩
    have : f.proj = ⟨sgn (.var x) t, [.var x]⟩ := by simp [DFact.proj, ht, hside]
    rw [this]
    simp [Term.subst_ground hgx.ground, Term.ren, swap]
  · have : f.proj = ⟨sgn t t', []⟩ := by simp [DFact.proj, h1, ht]
    rw [this]
    exact hmem _ (by
      simp only [QBlindL, List.mem_append]
      exact Or.inr (List.mem_map_of_mem
        (f := fun p : Term Blind × Term Blind => (⟨sgn p.1 p.2, []⟩ : Proj Blind))
        (mem_prodL (ext_mem hnf hL hg1) (ext_mem hnf hL hg2))))

/-- The specification of `E_blind` for the generic Theorem 2. -/
def specBlind (hsig : Blind.sign ∈ sig.syms ∧ sig.ar Blind.sign = 2) (hnf : FrameNF Rblind ϕ)
    {L : List (Term Blind)} (hL : Covers ϕ L) : T2Spec Rblind sig ϕ where
  Inv := BInv sig ϕ
  reach := fun hinit hsat => inv_reachB_opt hsig hinit hsat
  shape := fun hinv hf hs => shapeB hinv hf hs
  narrow := fun hinv hf hs hft htv hlr hσ => narrowB hnf hinv hf hs hft htv hlr hσ
  Q := QBlindL sig L
  label := fun hinv hf hs => labelB hnf hL hinv hf hs

theorem specBlind_Q (hsig : Blind.sign ∈ sig.syms ∧ sig.ar Blind.sign = 2)
    (hnf : FrameNF Rblind ϕ) {L : List (Term Blind)} (hL : Covers ϕ L) :
    (specBlind hsig hnf hL).Q = QBlindL sig L := rfl

end CK.BlindT

namespace CK.Examples

open CK CK.BlindT

/-- **Theorem 2** for `E_blind` (assuming, as the paper does, that `sign` is in the signature):
the number of steps of the optimized saturation (with a uniform `⊕` and a stable choice of
recipes for ground side conditions) from a frame in normal form is polynomial in the number of
subterms of the frame. -/
theorem theorem2_blind (sig : Signature Blind)
    (hsig : Blind.sign ∈ sig.syms ∧ sig.ar Blind.sign = 2) :
    ∃ c d : Nat, ∀ (ch : RecipeChoice Blind) (gch : GroundChoice Blind), Uniform ch →
      GChoiceStable gch → ∀ (ϕ : Frame Blind) (L : List (Term Blind)) (n : Nat),
        FrameNF Rblind ϕ → Covers ϕ L → ORun Rblind ch gch sig ϕ n →
          n ≤ c * (L.length + 1) ^ d :=
  theorem2G Rblind_terminating (sig.syms.length + 4) 2 fun _ L hnf hL =>
    ⟨specBlind hsig hnf hL, by
      rw [specBlind_Q]
      simp only [QBlindL, List.length_append, List.length_map, length_prodL]
      have hP : (L.length + 1) ^ 2 = L.length * L.length + 2 * L.length + 1 := by
        rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      rw [hP, Nat.add_mul]
      have := Nat.le_mul_of_pos_right sig.syms.length
        (show 0 < L.length * L.length + 2 * L.length + 1 by omega)
      omega⟩

end CK.Examples
