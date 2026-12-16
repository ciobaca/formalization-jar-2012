import ComputingKnowledge.SubtermConvergent

/-!
# Sections 5.2.3–5.3 — The theories `E_td`, `E_blind`, `E_add` and `E_hom`

The rewrite systems are given here.  Termination of the saturation for `E_td`, `E_blind` and
`E_add` (Lemmas 12–14) is proved in `TDTermination.lean`, `BlindTermination.lean` and
`AddTermination.lean`.
-/

namespace CK

/-! ### The theories of Section 5.2 and 5.3 -/

section Theories

local macro "wf_rules" : tactic => `(tactic| (
  intro lr h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨fun q hq => by cases q <;> simp_all [Term.occ_app],
      fun q hq => by cases q <;> simp_all [Term.occ_app]⟩))

local macro "wf_vars" : tactic => `(tactic| (
  intro lr h x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp_all [Term.vars, Term.occ_app] <;> omega))

local notation "v" n => Term.var n

/-- Trapdoor commitment. -/
inductive TD where
  | «open» | td | f
  deriving DecidableEq

/-- **Section 5.2.3**: `E_td`. -/
def Rtd : RewriteSystem TD where
  rules := [
    (.app .open [.app .td [v 0, v 1, v 2], v 1], v 0),
    (.app .td [v 3, .app .f [v 0, v 1, v 2, v 3], v 2], .app .td [v 0, v 1, v 2]),
    (.app .open [.app .td [v 0, v 1, v 2], .app .f [v 0, v 1, v 2, v 3]], v 3),
    (.app .f [v 3, .app .f [v 0, v 1, v 2, v 3], v 2, v 4], .app .f [v 0, v 1, v 2, v 4])]
  onlyVars := by wf_rules
  varsRhs := by wf_vars

/-- Blind signatures. -/
inductive Blind where
  | unblind | blind | sign | checksign | pk
  deriving DecidableEq

/-- **Section 5.2.4**: `E_blind`. -/
def Rblind : RewriteSystem Blind where
  rules := [
    (.app .unblind [.app .blind [v 0, v 1], v 1], v 0),
    (.app .unblind [.app .sign [.app .blind [v 0, v 1], v 2], v 1], .app .sign [v 0, v 2]),
    (.app .checksign [.app .sign [v 0, v 1], .app .pk [v 1]], v 0)]
  onlyVars := by wf_rules
  varsRhs := by wf_vars

/-- Addition. -/
inductive Add where
  | plus | s | zero | pred
  deriving DecidableEq

/-- **Section 5.2.5**: `E_add`. -/
def Radd : RewriteSystem Add where
  rules := [
    (.app .plus [v 0, .app .s [v 1]], .app .plus [.app .s [v 0], v 1]),
    (.app .plus [v 0, .app .zero []], v 0),
    (.app .pred [.app .s [v 0]], v 0)]
  onlyVars := by wf_rules
  varsRhs := by wf_vars

/-- Homomorphic encryption. -/
inductive Hom where
  | fst | snd | pair | enc | dec
  deriving DecidableEq

/-- **Section 5.3**: `E_hom`. -/
def Rhom : RewriteSystem Hom where
  rules := [
    (.app .fst [.app .pair [v 0, v 1]], v 0),
    (.app .snd [.app .pair [v 0, v 1]], v 1),
    (.app .dec [.app .enc [v 0, v 1], v 1], v 0),
    (.app .enc [.app .pair [v 0, v 1], v 2], .app .pair [.app .enc [v 0, v 2], .app .enc [v 1, v 2]]),
    (.app .dec [.app .pair [v 0, v 1], v 2], .app .pair [.app .dec [v 0, v 2], .app .dec [v 1, v 2]])]
  onlyVars := by wf_rules
  varsRhs := by wf_vars

-- Section 5.2.3 (`E_td`) is proved in `TDTermination.lean` (`CK.Examples.td_terminates`).

-- Section 5.2.4 (`E_blind`) is proved in `BlindTermination.lean` (`CK.Examples.blind_terminates`).

-- Section 5.2.5 (`E_add`) is proved in `AddTermination.lean` (`CK.Examples.add_terminates`).

-- Section 5.3 (`E_hom`): `R_hom` terminates (`HomTheory.lean`), and the saturation does not
-- terminate without a fair strategy (`HomUnfair.lean`, `CK.HomT.hom_not_terminates`).

end Theories

end CK
