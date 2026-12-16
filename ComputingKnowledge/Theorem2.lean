import ComputingKnowledge.Theorem2Gen

/-!
# Theorem 2 (Section 6.2) for subterm convergent theories

For a subterm convergent theory, a frame in normal form, a uniform recipe choice and a
stable ground choice, a run of the optimized saturation in which every step adds a new fact
has at most `c · (|L| + 1)^d` steps, where `L` is any list containing the subterms of the
frame (e.g. the nodes of its DAG representation), and `c`, `d` only depend on `R` and on the
signature. This is an instance of the generic `theorem2_boundG`: the invariant of Lemma 10
(`SCInv`) holds along the optimized saturation, solved facts are ground or symbol facts, and
Narrowing does not apply to ground facts (the frame is in normal form).
-/

namespace CK

variable {F : Type}

section SC

variable {R : RewriteSystem F} {sig : Signature F} {ϕ : Frame F}

theorem shapeSC {Fs : List (DFact F)} (hinv : SCInv R sig ϕ Fs) {f : DFact F}
    (hf : MemRen f Fs) (hs : f.Solved) : SShape sig f := by
  rcases solved_shape hinv hf hs with ⟨h1, h2, _⟩ | ⟨g, hg, ys, hnd, hl, h3, h4⟩
  · exact .ground h1 h2.ground
  · exact .sym g ys hg hnd hl h3 h4

theorem narrowSC (hnf : FrameNF R ϕ) {Fs : List (DFact F)} (hinv : SCInv R sig ϕ Fs)
    {f : DFact F} {C : Ctx F} {t l r : Term F} {σ : Nat → Term F} (hf : MemRen f Fs)
    (hs : f.Solved) (hft : f.t = C.fill t) (hlr : (l, r) ∈ R.rules) (hσ : IsMGU σ l t) :
    ∃ g ∈ sig.syms, ∃ ys : List Nat, ys.Nodup ∧ ys.length = sig.ar g ∧
      f.t = .app g (ys.map Term.var) ∧ f.side.map Prod.snd = ys.map Term.var := by
  rcases solved_shape hinv hf hs with ⟨_, h2, _⟩ | h
  · exact (no_narrow_nf (ext_nf hnf h2) h2.ground hft hlr hσ).elim
  · exact h

/-- The labels of the solved facts: the subterms of the frame and the symbol facts. -/
def QSCL (sig : Signature F) (L : List (Term F)) : List (Proj F) :=
  L.map (fun t => ⟨t, []⟩) ++ sig.syms.map fun g => symProj g (sig.ar g)

theorem labelSC (hnf : FrameNF R ϕ) {L : List (Term F)} (hL : Covers ϕ L)
    {Fs : List (DFact F)} (hinv : SCInv R sig ϕ Fs) {f : DFact F} (hf : f ∈ Fs)
    (hs : f.Solved) : ∃ q ∈ QSCL sig L, Proj.Equiv q f.proj := by
  rcases hinv.1 f hf hs with ⟨h1, h2⟩ | ⟨g, hg, he⟩
  · refine ⟨⟨f.t, []⟩, List.mem_append_left _ (List.mem_map_of_mem (ext_mem hnf hL h2)), ?_⟩
    have : f.proj = ⟨f.t, []⟩ := by simp [DFact.proj, h1]
    rw [this]; exact Proj.Equiv.refl _
  · exact ⟨_, List.mem_append_right _ (List.mem_map_of_mem hg), he⟩

/-- The specification of a subterm convergent theory for the generic Theorem 2. -/
def specSC (hR : SubtermConvergent R) (hsig : ∀ lr ∈ R.rules, lr.2.Ground → sig.Over lr.2)
    (hnf : FrameNF R ϕ) {L : List (Term F)} (hL : Covers ϕ L) : T2Spec R sig ϕ where
  Inv := SCInv R sig ϕ
  reach := fun hinit hsat => inv_reach_opt hR hsig hinit hsat
  shape := fun hinv hf hs => shapeSC hinv hf hs
  narrow := fun hinv hf hs hft _ hlr hσ => narrowSC hnf hinv hf hs hft hlr hσ
  Q := QSCL sig L
  label := fun hinv hf hs => labelSC hnf hL hinv hf hs

end SC

/-- The degree of the polynomial bound. -/
def t2d (R : RewriteSystem F) (sig : Signature F) : Nat := t2dg R sig

/-- The coefficient of the polynomial bound. -/
def t2c (R : RewriteSystem F) (sig : Signature F) : Nat :=
  t2cg R sig * (sig.syms.length + 1) ^ t2dg R sig

/-- **Theorem 2** (polynomial bound on the number of steps). Let `R` be subterm convergent,
`ϕ` a frame in normal form and `L` a list containing the subterms of `ϕ`. With a uniform
recipe choice for `⊕` and a stable choice of recipes for ground side conditions, every run of
the optimized saturation from `Init(ϕ)` in which each step adds a new fact has at most
`t2c R sig · (|L| + 1) ^ t2d R sig` steps; `t2c` and `t2d` only depend on `R` and `sig`. -/
theorem theorem2_bound {R : RewriteSystem F} {ch : RecipeChoice F} {gch : GroundChoice F}
    {sig : Signature F} (hR : SubtermConvergent R)
    (hsig : ∀ lr ∈ R.rules, lr.2.Ground → sig.Over lr.2) (hgs : GChoiceStable gch)
    (hun : Uniform ch) {ϕ : Frame F} (hnf : FrameNF R ϕ) {L : List (Term F)} (hL : Covers ϕ L)
    {n : Nat} (ρ : ORun R ch gch sig ϕ n) :
    n ≤ t2c R sig * (L.length + 1) ^ t2d R sig := by
  have h := theorem2_boundG (specSC hR hsig hnf hL) hR.1.1 hgs hun ρ
  have hQ : (specSC hR hsig hnf hL).Q.length + 1 ≤ (sig.syms.length + 1) * (L.length + 1) := by
    show (QSCL sig L).length + 1 ≤ _
    simp only [QSCL, List.length_append, List.length_map]
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    have := Nat.zero_le (sig.syms.length * L.length)
    omega
  have h2 := Nat.pow_le_pow_left hQ (t2dg R sig)
  rw [Nat.mul_pow] at h2
  unfold t2c t2d
  rw [Nat.mul_assoc]
  exact Nat.le_trans h (Nat.mul_le_mul_left _ h2)

/-- **Theorem 2**: for a subterm convergent theory, the number of steps of the optimized
saturation (with a uniform `⊕` and a stable choice of recipes for ground side conditions)
from a frame in normal form is polynomial in the number of subterms of the frame. -/
theorem theorem2 {R : RewriteSystem F} {sig : Signature F} (hR : SubtermConvergent R)
    (hsig : ∀ lr ∈ R.rules, lr.2.Ground → sig.Over lr.2) :
    ∃ c d : Nat, ∀ (ch : RecipeChoice F) (gch : GroundChoice F), Uniform ch → GChoiceStable gch →
      ∀ (ϕ : Frame F) (L : List (Term F)) (n : Nat), FrameNF R ϕ → Covers ϕ L →
        ORun R ch gch sig ϕ n → n ≤ c * (L.length + 1) ^ d :=
  ⟨t2c R sig, t2d R sig, fun _ _ hun hgs _ _ _ hnf hL ρ =>
    theorem2_bound hR hsig hgs hun hnf hL ρ⟩

/-- **Theorem 2**, with the size of the frame: the number of steps is at most
`t2c R sig · (|ϕ| + 1) ^ t2d R sig`. -/
theorem theorem2_size {R : RewriteSystem F} {ch : RecipeChoice F} {gch : GroundChoice F}
    {sig : Signature F} (hR : SubtermConvergent R)
    (hsig : ∀ lr ∈ R.rules, lr.2.Ground → sig.Over lr.2) (hgs : GChoiceStable gch)
    (hun : Uniform ch) {ϕ : Frame F} (hnf : FrameNF R ϕ) {n : Nat} (ρ : ORun R ch gch sig ϕ n) :
    n ≤ t2c R sig * (frameSize ϕ + 1) ^ t2d R sig := by
  have := theorem2_bound hR hsig hgs hun hnf (covers_frameSubterms ϕ) ρ
  rwa [length_frameSubterms] at this

end CK
