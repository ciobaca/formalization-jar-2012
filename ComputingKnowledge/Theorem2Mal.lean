import ComputingKnowledge.Theorem2Gen
import ComputingKnowledge.MalTermination

/-!
# Theorem 2 for `E_mal`

The invariant of Lemma 11 (`MInv`) holds along the optimized saturation (F-Solving′ keeps it),
its solved facts have the shapes of `SShape` (`[enc(x, u) | x]` has a single variable), and,
for a frame in normal form, Narrowing only applies at the root of symbol facts.
-/

namespace CK.Examples

open CK

variable {sig : Signature Mal} {ϕ : Frame Mal}

/-- A generated ground term is built from generated extended subterms of the frame, using also
`enc(·, u)` for `[enc(x, u) | x]` in the facts. -/
theorem builtM_of_gen_ground {Fs : List (DFact Mal)} (hinv : MInv sig ϕ Fs) {N u : Term Mal}
    (h : Gen Fs N u) (S : List (Term Mal)) :
    u.Ground → BuiltM sig (Leaf Rmal ϕ Fs S) (E3 ϕ Fs) u := by
  induction h with
  | var x =>
    intro hu; obtain ⟨n, hn⟩ := hu _ .here; cases hn
  | fact f hf hs σ ρ gu _ _ _ ih =>
    intro hu
    rcases solved_shapeM hinv (memRen_self hf) hs with ⟨_, h2, h3⟩ |
      ⟨g, hg, ys, _, hl, h3, h4⟩ | ⟨x, u', h3, h4, hug, _, he3⟩
    · rw [Term.subst_ground h2.ground]; exact .base (Or.inr ⟨h2, h3⟩)
    · rw [h3, Term.subst_app] at hu ⊢
      refine .app g _ hg (by simp [hl]) fun t ht => ?_
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ht
      have hv' : v ∈ f.side.map Prod.snd := by rw [h4]; exact hv
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv'
      exact ih p hp fun a ha => hu a (Term.occ_app.2 ⟨_, ht, ha⟩)
    · have e : f.t.subst σ = enc (σ x) u' := by
        rw [h3]; simp [enc, Term.subst_ground hug]
      rw [e] at hu ⊢
      have hv' : Term.var x ∈ f.side.map Prod.snd := by rw [h4]; simp
      obtain ⟨p, hp, hpx⟩ := List.mem_map.1 hv'
      have := ih p hp (by
        rw [hpx, Term.subst_var]; exact fun a ha => hu a (Term.occ_app.2 ⟨_, by simp, ha⟩))
      rw [hpx, Term.subst_var] at this
      exact .enc3 he3 this

/-- F-Solving′ keeps the invariant of Lemma 11. -/
theorem goodM_gSolving {kb : KB Mal} (hinv : MInv sig ϕ kb.facts)
    (hcov : ∀ f ∈ initFacts sig ϕ, Covered kb f) {f₁ : DFact Mal} (h₁ : MemRen f₁ kb.facts)
    {pre post : Side Mal} {X : Nat} {u N : Term Mal} (hside : f₁.side = pre ++ (X, u) :: post)
    (hug : u.Ground) (hgen : Gen kb.facts N u) :
    GoodM sig ϕ kb.facts ⟨f₁.R.subst (Term.upd Term.idS X N), f₁.t, pre ++ post⟩ := by
  obtain ⟨x, hx, α, hα, rfl⟩ := h₁
  have hxs : ¬ x.Solved := fun h => by
    obtain ⟨y, hy⟩ := Side.solved_rename' h α (X, u) (by
      rw [show (x.rename α).side = x.side.rename α from rfl] at hside; rw [hside]; simp)
    have hy' : u = .var y := hy
    rw [hy'] at hug; obtain ⟨n, hn⟩ := hug _ .here; cases hn
  have hE3 : ∀ v, E3 ϕ kb.facts v → v.Ground := fun v ⟨_, _, h⟩ => h.ground
  rcases hinv.2 x hx hxs with ⟨w, hw, hsub⟩ | he | h5
  · apply goodM_of_pre hcov
    refine ⟨(w.subst (Term.ren α)).subst Term.idS, ?_, ?_⟩
    · refine BuiltM.subst (σ := Term.idS) ?_ hE3 (BuiltM.subst (σ := Term.ren α)
        (T' := Leaf Rmal ϕ kb.facts ((x.rename α).side.map Prod.snd)) ?_ hE3 hw)
      · intro τ hτ
        rw [Term.subst_id]
        rcases hτ with hτ | hτ
        · rw [hside] at hτ
          simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hτ
          rcases hτ with h | rfl | h
          · exact .base (Or.inl (by simp [h]))
          · exact builtM_of_gen_ground hinv hgen _ hug
          · exact .base (Or.inl (by simp [h]))
        · exact .base (Or.inr hτ)
      · intro τ hτ
        rcases hτ with hτ | ⟨he, hg⟩
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hτ
          refine .base (Or.inl ?_)
          show _ ∈ (x.side.rename α).map Prod.snd
          simp only [Side.rename, List.map_map]
          exact List.mem_map_of_mem (f := Prod.snd ∘ fun p => (α p.1, p.2.subst (Term.ren α))) hp
        · rw [Term.subst_ground he.ground]; exact .base (Or.inr ⟨he, hg⟩)
    · rw [Term.subst_id]
      exact hsub.subst (Term.ren α)
  · apply goodM_of_ext
    show ExtSubtermFrame Rmal ϕ (x.t.subst (Term.ren α))
    rw [Term.subst_ground he.ground]; exact he
  · exfalso
    obtain ⟨a, b, c, _, _, _, _, hs5⟩ := h5
    have hu : u ∈ (x.side.map Prod.snd).map (Term.subst (Term.ren α)) := by
      have : u ∈ (x.rename α).side.map Prod.snd := by rw [hside]; simp
      simpa [DFact.rename, Side.rename, List.map_map] using this
    rw [hs5] at hu
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · obtain ⟨n, hn⟩ := hug (.var (α a)) (by simp [enc, Term.ren, Term.occ_app]); cases hn
    · obtain ⟨n, hn⟩ := hug (.var (α c)) (by first | simp [Term.ren] | (simp [Term.ren]; exact .here)); cases hn

/-- The invariant of Lemma 11 holds along the optimized saturation. -/
theorem inv_reachM_opt {ch : RecipeChoice Mal} {gch : GroundChoice Mal} {kb₀ kb : KB Mal}
    (hinit : Init ch sig ϕ kb₀) (hsat : OptStar Rmal ch (some gch) kb₀ kb) :
    MInv sig ϕ kb.facts := by
  induction hsat with
  | refl => exact inv_initM hinit
  | tail a hs ih =>
    have hwf := oreachable_wf hinit (.tail a hs)
    have hvk := oreachable_varsOK hinit (.tail a hs)
    have hcov := oreachable_covered hinit a
    cases hs with
    | narrowing f hf hs C t hft htv l r hlr σ hσ hd hu =>
      exact inv_updateM ih hu hwf hvk (goodM_narrowing ih hcov hf hs hft htv hlr hσ hd)
    | fSolving f₁ f₂ h₁ h₂ hs₂ pre post X u hside _ huv _ σ hσ hd hu =>
      exact inv_updateM ih hu hwf hvk (goodM_fSolving ih hcov h₁ h₂ hs₂ hside huv hσ hd)
    | unifying => exact ih
    | eSolving => exact ih
    | ground h =>
      cases h with
      | fSolving' f₁ h₁ pre post X u hside hX hug hgen π hπ hdisj hu =>
        exact inv_updateM ih hu hwf hvk
          (goodM_gSolving ih hcov h₁ hside hug (hgen.ren_ground hug π))
      | eSolving' => exact ih

theorem shapeM {Fs : List (DFact Mal)} (hinv : MInv sig ϕ Fs) {f : DFact Mal}
    (hf : MemRen f Fs) (hs : f.Solved) : SShape sig f := by
  rcases solved_shapeM hinv hf hs with ⟨h1, h2, _⟩ | ⟨g, hg, ys, hnd, hl, h3, h4⟩ |
    ⟨x, u, h3, h4, hug, _, _⟩
  · exact .ground h1 h2.ground
  · exact .sym g ys hg hnd hl h3 h4
  · exact .one Mal.enc [] [u] x (by simpa using hug) h3 h4

theorem narrowM (hnf : FrameNF Rmal ϕ) {Fs : List (DFact Mal)} (hinv : MInv sig ϕ Fs)
    {f : DFact Mal} {C : Ctx Mal} {t l r : Term Mal} {σ : Nat → Term Mal} (hf : MemRen f Fs)
    (hs : f.Solved) (hft : f.t = C.fill t) (htv : ∀ x, t ≠ .var x) (hlr : (l, r) ∈ Rmal.rules)
    (hσ : IsMGU σ l t) : ∃ g ∈ sig.syms, ∃ ys : List Nat, ys.Nodup ∧ ys.length = sig.ar g ∧
      f.t = .app g (ys.map Term.var) ∧ f.side.map Prod.snd = ys.map Term.var := by
  rcases solved_shapeM hinv hf hs with ⟨_, h2, _⟩ | ⟨g, hg, ys, hnd, hl, h3, h4⟩ |
    ⟨x, u, h3, _, hug, hue, _⟩
  · exact (no_narrow_nf (ext_nf hnf h2) h2.ground hft hlr hσ).elim
  · exact ⟨g, hg, ys, hnd, hl, h3, h4⟩
  · exfalso
    rw [h3] at hft
    have hC := one_narrow_hole (g := Mal.enc) (A := []) (B := [u]) (x := x)
      (by simpa using ⟨hug, ext_nf hnf hue⟩) hft htv hlr hσ
    subst hC
    have ht : t = enc (.var x) u := hft.symm
    subst ht
    simp only [Rmal, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlr
    rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · have := hσ.1; simp [enc, dec, mal] at this

/-- The labels of the solved facts, from a list `L` containing the subterms of the frame. -/
def QMalL (sig : Signature Mal) (L : List (Term Mal)) : List (Proj Mal) :=
  L.map (fun t => ⟨t, []⟩) ++ sig.syms.map (fun g => symProj g (sig.ar g)) ++
    L.map (fun u => ⟨enc (.var 0) u, [.var 0]⟩)

theorem labelM (hnf : FrameNF Rmal ϕ) {L : List (Term Mal)} (hL : Covers ϕ L)
    {Fs : List (DFact Mal)} (hinv : MInv sig ϕ Fs) {f : DFact Mal} (hf : f ∈ Fs)
    (hs : f.Solved) : ∃ q ∈ QMalL sig L, Proj.Equiv q f.proj := by
  rcases hinv.1 f hf hs with ⟨h1, h2⟩ | ⟨g, hg, hq⟩ | ⟨u, h3⟩
  · refine ⟨⟨f.t, []⟩, List.mem_append_left _ (List.mem_append_left _
      (List.mem_map_of_mem (ext_mem hnf hL h2))), ?_⟩
    have : f.proj = ⟨f.t, []⟩ := by simp [DFact.proj, h1]
    rw [this]; exact Proj.Equiv.refl _
  · exact ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hg)), hq⟩
  · have hue := h3.ext
    have hug := h3.ground
    obtain ⟨x, ht, hside, _⟩ := h3
    refine ⟨⟨enc (.var 0) u, [.var 0]⟩, List.mem_append_right _
      (List.mem_map_of_mem (f := fun u => (⟨enc (.var 0) u, [.var 0]⟩ : Proj Mal))
        (ext_mem hnf hL hue)), swap 0 x, swap_bij 0 x, ?_⟩
    have : f.proj = ⟨enc (.var x) u, [.var x]⟩ := by simp [DFact.proj, ht, hside]
    rw [this]
    simp [enc, Term.subst_ground hug, Term.ren, swap]

/-- The specification of `E_mal` for the generic Theorem 2. -/
def specMal (hnf : FrameNF Rmal ϕ) {L : List (Term Mal)} (hL : Covers ϕ L) :
    T2Spec Rmal sig ϕ where
  Inv := MInv sig ϕ
  reach := inv_reachM_opt
  shape := fun hinv hf hs => shapeM hinv hf hs
  narrow := fun hinv hf hs hft htv hlr hσ => narrowM hnf hinv hf hs hft htv hlr hσ
  Q := QMalL sig L
  label := fun hinv hf hs => labelM hnf hL hinv hf hs

theorem specMal_Q (hnf : FrameNF Rmal ϕ) {L : List (Term Mal)} (hL : Covers ϕ L) :
    (specMal (sig := sig) hnf hL).Q = QMalL sig L := rfl

/-- **Theorem 2** for `E_mal`: the number of steps of the optimized saturation (with a uniform
`⊕` and a stable choice of recipes for ground side conditions) from a frame in normal form is
polynomial in the number of subterms of the frame. -/
theorem theorem2_mal (sig : Signature Mal) :
    ∃ c d : Nat, ∀ (ch : RecipeChoice Mal) (gch : GroundChoice Mal), Uniform ch →
      GChoiceStable gch → ∀ (ϕ : Frame Mal) (L : List (Term Mal)) (n : Nat), FrameNF Rmal ϕ →
        Covers ϕ L → ORun Rmal ch gch sig ϕ n → n ≤ c * (L.length + 1) ^ d :=
  theorem2G Rmal_terminating (sig.syms.length + 2) 1 fun _ L hnf hL => ⟨specMal (sig := sig) hnf hL, by
    rw [specMal_Q]
    simp only [QMalL, List.length_append, List.length_map, Nat.pow_one]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have := Nat.zero_le (sig.syms.length * L.length)
    omega⟩

end CK.Examples
