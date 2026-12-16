# Computing knowledge — Lean 4 formalization

Formalization of Ciobâcă, Delaune, Kremer, *Computing knowledge in security protocols
under convergent equational theories*, J. Automated Reasoning (2012).

Formalized using Opus 5.5 (medium).

https://link.springer.com/article/10.1007/s10817-010-9197-7


Core Lean 4 (v4.36.0), no Mathlib. Build with `lake build`.

| File | Paper | Status |
|---|---|---|
| `Term.lean` | §2.1 terms, substitutions, contexts | proved |
| `Rewriting.lean` | §2.2 rewriting, `=_E`, convergence | proved |
| `Frame.lean` | §2.3 frames, signatures, Def. 1 (deducibility), Def. 2 (static equivalence) | proved |
| `Procedure.lean` | §3 Defs. 3–5, generation, `E ⊨`, canonical form, `⊕`, `Init`, Fig. 1 rules, saturation; §6.1 Fig. 2 rules and the optimized saturation | definitions |
| `Soundness.lean` | §4.1, App. A.1: Def. 6, Lemma 7, Lemma 1, Lemma 2 | proved |
| `Validity.lean` | invariant: recipes contain no bound names | proved |
| `Invariants.lean` | Lemma 8 (general form), closure of `E ⊨` under substitution, canonical forms exist, distinct recipe variables | proved |
| `Unification.lean` | (auxiliary) existence of idempotent most general unifiers (Martelli–Montanari), renaming facts apart | proved |
| `WellFormed.lean` | invariants of reachable knowledge bases (Def. 3): recipe and term variables separated, canonical shape of solved facts, distinct recipe variables | proved |
| `Equation.lean` | App. A.2: size lemma, Lemma 3 (strengthened), Proposition 1 | proved |
| `Reduction.lean` | App. A.2: invariant `var(t) ⊆ var(t₁, …, tₙ)`, Lemma 9 (generalised), Lemma 4 (strengthened), Proposition 2 | proved |
| `Theorem1.lean` | App. A.3 (auxiliary): recipes over the signature, `Init(ϕ)` stays generated, generating `Mϕ`, hiding names outside `ϕ` | proved |
| `OptInvariants.lean` | §6.1: Lemma 5 (F-Solving′ and E-Solving′ are sound), invariants of the optimized saturation | proved |
| `Completeness.lean` | §4.2, App. A.2–A.3: Lemmas 3, 4, 8, 9, Props. 1, 2, Theorem 1, for both the saturation of Fig. 1 and the optimized saturation of §6.1 | proved |
| `Decision.lean` | §3.3 procedures for deduction and static equivalence | proved |
| `Model.lean` | (auxiliary) models of `E`, used to prove disequalities | proved |
| `Renaming.lean` | (auxiliary) bijective renamings; most general unifiers and the results of saturation rules are unique up to renaming | proved |
| `Termination.lean` | §5: Defs. 7, 8, Proposition 3 | proved |
| `SubtermConvergent.lean` | §5.2.1, App. B.1: finiteness of `st_{R_E}(ϕ)`, the measure, Lemma 10, termination for subterm convergent theories | proved |
| `Theories.lean` | §5.2.3–5.3: `E_td`, `E_blind`, `E_add`, `E_hom` | rewrite systems |
| `Examples.lean` | Examples 1–4, 8 (malleable encryption), incl. `ϕ₁ ≉ ϕ₂` | proved |
| `ExamplesSaturation.lean` | Examples 5–7, 9, 10: an update, `Init(ϕ₂)`, a saturation run producing `f₆`–`f₁₁`, the static equivalence check failing, `f₉` holds in `ϕ₂` | proved |
| `MalConfluence.lean` | (auxiliary) `R_{E_mal}` is confluent, hence convergent (`Rmal_convergent`), via a normal-form function; Example 9 for any saturated knowledge bases | proved |
| `MalTermination.lean` | §5.2.2, App. B.2: `R_mal` terminates, Lemma 11, termination for `E_mal` | proved |
| `TDTermination.lean` | §5.2.3, App. B.3: `R_td` terminates, Lemma 12, termination for `E_td` | proved |
| `BlindTermination.lean` | §5.2.4, App. B.4: `R_blind` terminates, Lemma 13, termination for `E_blind` | proved |
| `AddTermination.lean` | §5.2.5, App. B.5: `R_add` terminates, Lemma 14, termination for `E_add` | proved |
| `Counting.lean` | (auxiliary) counting steps of finite runs, quantitative forests | proved |
| `Complexity.lean` | §6.2: invariant of Lemma 10 along the optimized saturation, stable ground choice, uniqueness of F-Solving′/E-Solving′ results, finite runs, the polynomial measure | proved |
| `Theorem2Runs.lean` | §6.2: what each step of a run adds, theory-independent counting, the final arithmetic, the size of a frame | proved |
| `Theorem2Gen.lean` | §6.2: Theorem 2 for any theory with a `T2Spec` (shapes of solved facts, Narrowing at the root of symbol facts, polynomially many labels) | proved |
| `Theorem2.lean` | §6.2: Theorem 2 for subterm convergent theories (instance of `Theorem2Gen`) | proved |
| `Theorem2Mal.lean` | §6.2: Theorem 2 for `E_mal` | proved |
| `Theorem2Blind.lean` | §6.2: Theorem 2 for `E_blind` | proved |
| `Theorem2TD.lean` | §6.2: Theorem 2 for `E_td` | proved |
| `Fairness.lean` | §5.3: fair runs, `FairTerminates`, Proposition 3 for fair strategies | proved |
| `FairCompleteness.lean` | §5.3, App. B.6: Lemma 4 and Proposition 2 for fair runs (generation), normal forms are eventually generated | proved |
| `HomTheory.lean` | §5.3, App. B.6: `R_hom` terminates | proved |
| `HomUnfair.lean` | §5.3: an infinite (unfair) run for `E_hom`, so the saturation does not terminate without fairness | proved |
| `HomInvariant.lean` | Lemma 15: the shapes of the deduction facts for `E_hom` (the paper's types 1–14) are preserved by saturation | proved |
| `HomMeasures.lean` | Lemma 15: the measures `m_f`, `m_e` for `E_hom` (hypotheses 2 and 3 of `proposition3_fair`); fair termination reduced to Lemma 16 | proved |
| `HomLemma16.lean` | Lemma 16 for `E_hom` (frames in normal form): every fair run adds finitely many solved facts (`lemma16`), hence every fair run is finite (`hom_fair_terminates`) | proved |

## Deviations from the paper

* **Def. 6 (holds)** is generalised: substitutions need not be grounding and recipes may
  contain variables. Facts that hold in this sense hold in the paper's sense.
* **Def. 4 (generation)**: recipe and term variables share one namespace, so leftover recipe
  variables of a fact (Example 4) may be instantiated by any generated recipe. The set of
  generated terms is unchanged.
* **`⊕` and saturation**: the recipe `R₀` of the redundant case is given by an
  implementation-supplied choice function; rules use bijective renamings and idempotent mgus
  with variables from the unified terms. Otherwise no finite knowledge base could be saturated.
* The conditions of Def. 3 used by the rules (distinct side variables, disjoint variables) are
  premises of the rules; all Def. 3 conditions (distinct recipe variables, separated recipe and
  term variables, `var(t) ⊆ var(t₁, …, tₙ)`, canonical shape of solved facts) are also proved
  as invariants of reachable knowledge bases (`WellFormed.lean`, `Reduction.lean`).
* **Signature and arities**: terms are untyped, so a recipe could use a symbol outside the
  signature or the wrong number of arguments; `Init(ϕ)` cannot generate such recipes.
  Definitions 1 and 2 and Theorem 1 therefore range over recipes that are terms over the
  signature (`Signature.Over`), as in the paper's `T(F, N ∪ dom(ϕ))`.
* **Theorem 1 (⇒)**: the paper extends `(F, E)` with `[n ▷ n]` for the names of `M` and
  argues that the extension is still saturated. Here the names of `M` that do not occur in
  `ϕ` are instead replaced by fresh variables, Propositions 1 and 2 are proved for
  non-ground terms, and the names are substituted back at the end. Only the saturated
  `(F, E)` itself is used. Proposition 2 assumes `R` terminating, which rules out variable
  left-hand sides.
* **Proposition 3**: as stated in the paper it relies on two implicit assumptions, made
  explicit here. (1) The choice of `R₀` in `⊕` is *uniform up to renaming* (`Uniform`):
  renamed facts get renamed recipes, so that re-deriving a fact up to renaming adds nothing
  new. (2) The measures `m_f`, `m_e` are invariant under bijective renaming (true of the
  measure of §5.2). Facts and equations are identified up to bijective renaming.
* **Subterm convergent theories**: ground right-hand sides of rules must be terms over the
  signature (`hsig`), as in the paper where `F` is the signature. The paper's type 3 facts
  are captured by a simpler invariant: the term of an unsolved fact is a subterm of a public
  context whose holes are side terms or generated extended subterms of `ϕ`.
* **Malleable encryption (Lemma 11)**: the paper's types 4–7 of unsolved facts are covered
  by the same kind of invariant as for subterm convergent theories, with public contexts that
  may also use `enc(·, t)` once `[enc(x, t) | x]` is in the knowledge base, plus the exact
  shape `[enc(z, y) | enc(x, y), z]` of type 5.
* **Trapdoor commitment (Lemma 12)**: `td_terminates` assumes that `td` (arity 3) is in the
  signature. The paper's types 1 and 2 are merged: `G(ϕ)` is `st_{R_E}(ϕ)` together with every
  `td(t₁, r, tp)` such that `f(t₁, r, tp, t₂) ∈ st_{R_E}(ϕ)`, and this set is closed under
  subterms and rewriting. The paper's types 5–19 of unsolved facts are covered by four cases:
  * a public context that may also use `f(t₁, r, tp, ·)`;
  * a term in `G(ϕ)`;
  * `td(A, B, C)`;
  * `f(A, B, C, x)`, where `x` is a side term and occurs in no other side term.

  In the last two cases, for some `D`, either `f(A, B, C, D) ∈ st_{R_E}(ϕ)` or `f(A, B, C, D)`
  is a side term.
* **Blind signatures (Lemma 13)**: `blind_terminates` assumes that `sign` (arity 2) is in the
  signature, as in the paper where `F` contains all symbols. Solved facts are of the paper's
  types 1–4, plus `[sign(x, t) | x]`, which the invariant allows but which never needs a
  separate argument. The paper's types 5–17 of unsolved facts are covered by three cases:
  * a public context that may also use `sign(t, ·)` and `sign(·, t)`;
  * an extended subterm of `ϕ`;
  * `sign(A, B)`, where `A` and `B` are extended subterms of `ϕ` or variables of side terms.
* **Addition (Lemma 14)**: `add_terminates` assumes that `s` (arity 1) and `plus` (arity 2)
  are in the signature. `R_add` does not decrease size, so its termination uses a weight that
  counts the second argument of `plus` twice. The paper's types 4–6 of unsolved facts are
  covered by three cases:
  * a public context that may also use `plus(sⁿ(·), t)`;
  * an extended subterm of `ϕ`;
  * `plus(sⁿ(x), B)`, where `x` is a side term occurring in no other side term, and either
    `sⁿ(B)` is an extended subterm of `ϕ`, or `n = 1` and `s(B)` is a side term.

  The paper's measure argument relies on the side terms of deduction and equational facts
  being ground or of the form `sᵏ(x)`. The proof states this as an invariant over both kinds
  of facts and proves it for every saturation rule, Unifying and E-Solving included.
* **Optimized saturation (§6.1)**: in F-Solving′ and E-Solving′ the recipe `N` is renamed
  apart from the fact it is plugged into, as the other rules do with their premises. Its choice
  is given by an implementation-supplied function (`GroundChoice`). Theorem 1 is proved for
  both saturations (`SatKBo` with `opt = none` or `some gch`).
* **Theorem 2 (§6.2)** is stated as a bound on the number of steps, not as a running time:
  there is no cost model, and the DAG representation of terms and recipes is not formalized.
  * It is proved for subterm convergent theories (`theorem2`) and for `E_mal`, `E_blind` and
    `E_td` (`theorem2_mal`, `theorem2_blind`, `theorem2_td`; the last two assume, as the
    paper does, that `sign` resp. `td` is in the signature). All four are instances of a
    generic version (`theorem2_boundG`, `theorem2G`), whose hypothesis `T2Spec` is proved for
    each theory:
    the invariant of Lemma 11/13/12 holds along the optimized saturation; the solved facts are
    ground, symbol facts, or `[g(a₁, …, x, …, aₖ) | x]` with ground `aᵢ` (`[enc(x, u) | x]`,
    `[sign(t, x) | x]`, `[sign(x, t) | x]`, `[f(t₁, t₂, t₃, x) | x]`); Narrowing only applies
    at the root of symbol facts; and the solved facts are labelled by polynomially many
    projections (quadratically many for `E_blind`, because of `[sign(t, t′) | ∅]`).
    Instead of the paper's set `Q(ϕ)` of unsolved facts, the proof bounds them with the
    forest argument below.
  * Its hypotheses are: the frame is in normal form, `⊕` is uniform (as for Proposition 3),
    and the choice of recipes for ground side conditions is *stable* (`GChoiceStable`): once a
    ground term is generated, its recipe does not change when facts are added. Without
    stability F-Solving′ could keep producing new recipes for the same side condition.
    `stableGch` is such a choice.
  * Every step must add a new fact (up to renaming), as in Proposition 3.
  * The bound is `t2c R sig · (|L| + 1) ^ t2d R sig`, where `L` is any list containing the
    subterms of the frame. With `L` the nodes of the DAG of `ϕ` this is the paper's size;
    `theorem2_size` instantiates `L` with the nodes of the term trees.
  * The proof counts the facts: solved facts by their projections, unsolved facts as a forest
    whose roots come from Narrowing (only at the root of symbol facts, since `ϕ` is in normal
    form), equational facts as a forest whose children come from E-Solving′ (E-Solving never
    applies).
* **Fair strategies (§5.3)**: fairness is a property of the infinite runs `Run` (every step
  adds something new). An enabled instance of Narrowing or F-Solving counts as *taken* once
  its conclusion is present in a later knowledge base: up to renaming if unsolved, and with
  its term generated if solved (adding it would then only add a redundant equation). An
  instance of Unifying or E-Solving is taken once its conclusion is present up to renaming.
  This is weaker than "the instance is applied", so `FairTerminates` (no infinite fair run)
  is the stronger termination statement.
  * `proposition3_fair` is Proposition 3 with item 1 replaced by "every fair run adds finitely
    many solved deduction facts"; items 2 and 3 are unchanged.
  * For `E_hom`, `hom_not_terminates` proves the claim of §5.3 that the saturation does not
    terminate in general: from `ν a, b. {w ↦ pair(a, b)}`, `homRun` adds the solved facts
    `[… ▷ pair(encⁿ(a, z̄), encⁿ(b, z̄)) | …]` for every `n`, whatever the choice of recipes
    for `⊕`. `homRun_unfair` shows that this run is not fair: Narrowing of the fact of `fst`
    with R1 is enabled from the start and never taken.
  * Lemmas 15 and 16: for a uniform `⊕`, every fair run for `E_hom` from a frame in normal
    form is finite (`hom_fair_terminates`).
    * Done: the "Proposition 2 because of fairness" used in Lemma 16, for generation
      (`fair_lemma4`, `fair_prop2`): a fact present at step `i` whose side conditions are
      generated has its term generated at some later step, and a reducible generated term
      has a generated reduct at some later step. `fair_nf`: a generated term eventually has
      a generated normal form.
    * Done: the shape invariant of the deduction facts (the paper's types 1–14),
      `inv_reachH`. Every fact of a reachable knowledge base is
      * a *context fact* `[C | Δ]`: `C` is ground terms nested under `enc(·, k)`,
        `dec(·, k)` and `pair(·, ·)` with every key `k` a variable or a ground term, and every
        side term of `Δ` is a variable or a ground term (types 1, 7, 13, 14);
      * a symbol fact (types 2–6);
      * `[x | pair(x, y)]` or `[y | pair(x, y)]` (types 8, 9), `[x | enc(x, y), y]` (type 10),
        or `[pair(g(x, z), g(y, z)) | pair(x, y), z]` for `g ∈ {enc, dec}` (types 11, 12).

      Deviation: the paper's type 7 has variable keys only, but Narrowing with R3 at
      `dec(enc(t, x), k)` with `k` ground makes a key ground, so keys may be ground here. The
      key step (`key_mgu`) is that a most general unifier of a rule with a context term maps
      its variables to variables or ground terms; the paper states this only for E-Solving.
    * Done: the measures (`HomMeasures.lean`), so that `hom_fair_terminates_of` reduces
      termination of every fair run to hypothesis 1 of `proposition3_fair` (Lemma 16):
      * `m_f(f) = (#{side terms neither variables nor ground}, Σ tsz(side terms))`
        decreases along F-Solving (`measure_fH`): solving a fact of type 8–12 leaves only
        variables and ground terms, and solving a ground side term `u` of a context fact
        replaces it by strict subterms of `u`;
      * `m_e(e) = (#var(side terms), Σ tsz(side terms))` decreases along E-Solving
        (`measure_eH`), from the invariant `inv_reachE`: every side term of an equational
        fact is a variable or a context term (the paper's last paragraph of Lemma 15). Its key
        step (`ctxt_unif`, `key_mgu2`) is that a most general unifier of two context terms maps
        every variable to a variable or a ground term, which the paper states without proof.
        Then the new side terms only use images of the variables of the solved side term:
        the number of variables does not grow, and decreases unless every variable is mapped to
        a variable, in which case the sizes decrease.

      Deviation: the paper gives no explicit `m_f`, `m_e` for `E_hom`; it argues that once no
      solved fact is added, "the cardinality of the side condition decreases".
    * Done: Lemma 16 (`HomLemma16.lean`), for a frame in normal form. Every context fact
      `[C | Δ]` of the run has a *decomposition* `CB`: `C` is built from *leaves* by
      `pair(·, ·)`, and by `enc(·, k)`, `dec(·, k)` with `k` a variable or a ground decomposed
      term. The leaves are ground subterms in normal form of the initial facts (a finite set,
      the paper's `st⁺(ϕ)`), and they are eventually generated once the side terms of `Δ` are
      (`jinv`). This is preserved because the leaves are never rewritten (they are in normal
      form): Narrowing acts on the nodes of the decomposition (`CB.narrow`), and the new
      leaves are arguments of old ones, which fairness generates from `fst`, `snd` or
      `dec` applied to the old leaf (`eg_pair`, `eg_enc`, from `fair_prop2`). After the step
      at which all the generated candidate leaves are generated, the term of every solved
      context fact is generated, so no further solved fact is useful (`lemma16`).

      Deviations: the frame is assumed in normal form (as in the paper's Theorem 2), so
      that `hom_fair_terminates` is stated per run, under this assumption, rather than as
      `FairTerminates`. Without it, Narrowing inside a leaf rewrites the leaf at one
      position, and the paper's appeal to Proposition 2 for the reduct only gives *some*
      generated reduct, not that one. The leaves are tracked by a decomposition rather than
      by the paper's `st⁺` closure, whose finiteness the paper does not argue.

* **Examples 5–7, 9, 10** (`ExamplesSaturation.lean`):
  * Example 5: the added equational fact is `[R₀ ∼ w₂]`, with `R₀` given by the recipe choice
    (`enc(w₁, b)` when the choice picks the recipe of Example 3).
  * Example 7: only the chain leading to `f₉` and `f₁₁` is formalized, for any recipe choice.
    Symbol facts are renamed apart from the rules by an explicit bijection. The paper's other
    Unifying steps and its remark about the fixed point are not formalized.
  * Example 9: the check fails for every knowledge base reached by continuing the run of
    Example 7 (`example9`). For arbitrary saturated knowledge bases, the answer follows from
    the correctness of the procedure and the convergence of `R_{E_mal}` (`example9_sat`).

## Status

Soundness, completeness (Theorem 1) and the correctness of both decision procedures are
fully proved, using only Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`).

Proposition 3 and termination for subterm convergent theories and for `E_mal`, `E_td`,
`E_blind` and `E_add` (Lemmas 10–14) are proved, with the same axioms.

The optimized saturation of §6.1 is sound (Lemma 5) and complete (Theorem 1). Theorem 2 is
proved for subterm convergent theories (`theorem2`, `theorem2_bound`, `theorem2_size`) and for
`E_mal`, `E_blind` and `E_td` (`theorem2_mal`, `theorem2_blind`, `theorem2_td`), with the same
axioms.

For §5.3, fair runs and Proposition 3 for fair strategies (`proposition3_fair`) are
formalized, and the saturation is proved not to terminate for `E_hom` without fairness
(`hom_not_terminates`, by an unfair infinite run). For Lemmas 15 and 16 (termination of
fair runs for `E_hom`), Lemma 4 and Proposition 2 are proved for fair runs, and so is the
shape invariant of the facts (`inv_reachH`), the measures `m_f`, `m_e` and Lemma 16: every
fair run from a frame in normal form is finite (`hom_fair_terminates`). No `sorry` remains.
