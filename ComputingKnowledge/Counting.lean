import ComputingKnowledge.Term

/-!
# Counting steps of finite runs

Quantitative counterparts of the finiteness arguments of `Termination.lean`, used for the
polynomial bound of Theorem 2: `cnt n P` is the number of `j < n` with `P j`.
-/

namespace CK

open Classical

/-- The number of `j < n` such that `P j`. -/
noncomputable def cnt (n : Nat) (P : Nat → Prop) : Nat :=
  ((List.range n).filter fun j => decide (P j)).length

theorem cnt_zero (P : Nat → Prop) : cnt 0 P = 0 := rfl

theorem cnt_succ (n : Nat) (P : Nat → Prop) :
    cnt (n + 1) P = cnt n P + if P n then 1 else 0 := by
  unfold cnt
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : P n <;> simp [h]

@[simp] theorem cnt_false (n : Nat) : cnt n (fun _ => False) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cnt_succ]; simp [ih]

theorem cnt_le (n : Nat) (P : Nat → Prop) : cnt n P ≤ n := by
  induction n with
  | zero => simp [cnt_zero]
  | succ n ih => rw [cnt_succ]; split <;> omega

theorem cnt_mono {n : Nat} {P Q : Nat → Prop} (h : ∀ j < n, P j → Q j) : cnt n P ≤ cnt n Q := by
  induction n with
  | zero => simp [cnt_zero]
  | succ n ih =>
    rw [cnt_succ, cnt_succ]
    have := ih fun j hj => h j (by omega)
    by_cases hp : P n
    · have := h n (by omega) hp; simp [hp, this]; omega
    · simp only [hp, ite_false]; split <;> omega

theorem cnt_or_le {n : Nat} {P P₁ P₂ : Nat → Prop} (h : ∀ j < n, P j → P₁ j ∨ P₂ j) :
    cnt n P ≤ cnt n P₁ + cnt n P₂ := by
  induction n with
  | zero => simp [cnt_zero]
  | succ n ih =>
    rw [cnt_succ, cnt_succ, cnt_succ]
    have := ih fun j hj => h j (by omega)
    by_cases hp : P n
    · rcases h n (by omega) hp with h1 | h1
      · simp only [hp, h1, ite_true]; split <;> omega
      · simp only [hp, h1, ite_true]; split <;> omega
    · simp only [hp, ite_false]; split <;> split <;> omega

theorem cnt_le_one {n : Nat} {P : Nat → Prop} (h : ∀ i j, P i → P j → i = j) : cnt n P ≤ 1 := by
  induction n with
  | zero => simp [cnt_zero]
  | succ n ih =>
    rw [cnt_succ]
    by_cases hp : P n
    · simp only [hp, ite_true]
      have : cnt n P = 0 := by
        have hz : ∀ j < n, P j → False := fun j hj hpj => by have := h j n hpj hp; omega
        have := cnt_mono (n := n) (Q := fun _ => False) hz
        have h0 := cnt_false n
        omega
      omega
    · simp only [hp, ite_false]; omega

/-- If every counted step is labelled by an element of `L`, each label being used at most
once, then at most `L.length` steps are counted. -/
theorem cnt_le_label {ι : Type} (L : List ι) :
    ∀ (n : Nat) (P : Nat → Prop) (Q : ι → Nat → Prop), (∀ j < n, P j → ∃ a ∈ L, Q a j) →
      (∀ a j j', Q a j → Q a j' → j = j') → cnt n P ≤ L.length := by
  induction L with
  | nil =>
    intro n P Q hP _
    have := cnt_mono (n := n) (Q := fun _ => False) fun j hj hpj => by
      obtain ⟨a, ha, _⟩ := hP j hj hpj; simp at ha
    have h0 := cnt_false n
    simp; omega
  | cons a L ih =>
    intro n P Q hP hu
    have h1 := ih n (fun j => P j ∧ ¬ Q a j) Q (fun j hj ⟨hpj, hq⟩ => by
      obtain ⟨b, hb, hqb⟩ := hP j hj hpj
      rcases List.mem_cons.1 hb with rfl | hb
      · exact absurd hqb hq
      · exact ⟨b, hb, hqb⟩) hu
    have h2 := cnt_or_le (n := n) (P := P) (P₁ := fun j => P j ∧ ¬ Q a j) (P₂ := Q a)
      fun j _ hpj => by by_cases hq : Q a j; exact Or.inr hq; exact Or.inl ⟨hpj, hq⟩
    have h3 : cnt n (Q a) ≤ 1 := cnt_le_one fun i j hi hj => hu a i j hi hj
    simp only [List.length_cons]; omega

/-- Children of the elements of a set of parents. -/
theorem cnt_children {n : Nat} {S : Nat → Prop} {C : Nat → Nat → Prop} {b : Nat}
    (hb : ∀ i, S i → cnt n (C i) ≤ b) :
    ∀ N, cnt n (fun j => ∃ i < N, S i ∧ C i j) ≤ cnt N S * b := by
  intro N
  induction N with
  | zero =>
    have := cnt_mono (n := n) (P := fun j => ∃ i < 0, S i ∧ C i j) (Q := fun _ => False)
      fun j _ ⟨i, hi, _⟩ => by omega
    have h0 := cnt_false n
    rw [cnt_zero]; omega
  | succ N ih =>
    have h := cnt_or_le (n := n) (P := fun j => ∃ i < N + 1, S i ∧ C i j)
      (P₁ := fun j => ∃ i < N, S i ∧ C i j) (P₂ := fun j => S N ∧ C N j) fun j _ ⟨i, hi, hs, hc⟩ => by
        by_cases hiN : i = N
        · subst hiN; exact Or.inr ⟨hs, hc⟩
        · exact Or.inl ⟨i, by omega, hs, hc⟩
    rw [cnt_succ]
    by_cases hS : S N
    · have := hb N hS
      have h2 := cnt_mono (n := n) (P := fun j => S N ∧ C N j) (Q := C N) fun j _ h => h.2
      simp only [hS, ite_true, Nat.add_mul, Nat.one_mul]; omega
    · have h2 := cnt_mono (n := n) (P := fun j => S N ∧ C N j) (Q := fun _ => False)
        fun j _ h => hS h.1
      have h0 := cnt_false n
      simp only [hS, ite_false, Nat.add_zero]; omega

/-- **Forests** (quantitative): the steps `j < n` with `Present j` are roots (at most `Br` of
them) or children of an earlier present step; each step has at most `b` children, and a
measure bounded by `M` decreases from parents to children. -/
theorem forest_cnt {n : Nat} (Present Root : Nat → Prop) (Child : Nat → Nat → Prop)
    (m : Nat → Nat) {Br b M : Nat} (hroot : cnt n (fun j => Present j ∧ Root j) ≤ Br)
    (hb : ∀ i, cnt n (Child i) ≤ b) (hd : ∀ i j, Present i → Child i j → m j < m i)
    (hM : ∀ j < n, Present j → m j ≤ M)
    (hsrc : ∀ j < n, Present j → Root j ∨ ∃ i < j, Present i ∧ Child i j) :
    cnt n Present ≤ Br * (M + 1) * (b + 1) ^ (M + 1) := by
  -- `H k` counts the present steps with measure at least `k`
  let H : Nat → Nat := fun k => cnt n fun j => Present j ∧ k ≤ m j
  have hstep : ∀ k, H k ≤ Br + (b + 1) * H (k + 1) := by
    intro k
    have h1 := cnt_or_le (n := n) (P := fun j => Present j ∧ k ≤ m j)
      (P₁ := fun j => Present j ∧ Root j)
      (P₂ := fun j => (Present j ∧ k + 1 ≤ m j) ∨ ∃ i < n, (Present i ∧ k + 1 ≤ m i) ∧ Child i j)
      fun j hj ⟨hp, hk⟩ => by
        rcases hsrc j hj hp with hr | ⟨i, hij, hpi, hc⟩
        · exact Or.inl ⟨hp, hr⟩
        · refine Or.inr ?_
          by_cases hk' : k + 1 ≤ m j
          · exact Or.inl ⟨hp, hk'⟩
          · have := hd i j hpi hc
            exact Or.inr ⟨i, by omega, ⟨hpi, by omega⟩, hc⟩
    have h2 := cnt_or_le (n := n)
      (P := fun j => (Present j ∧ k + 1 ≤ m j) ∨ ∃ i < n, (Present i ∧ k + 1 ≤ m i) ∧ Child i j)
      (P₁ := fun j => Present j ∧ k + 1 ≤ m j)
      (P₂ := fun j => ∃ i < n, (Present i ∧ k + 1 ≤ m i) ∧ Child i j) fun j _ h => h
    have h3 := cnt_children (n := n) (S := fun i => Present i ∧ k + 1 ≤ m i) (C := Child) (b := b)
      (fun i _ => hb i) n
    show cnt n _ ≤ Br + (b + 1) * cnt n _
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  have htop : H (M + 1) = 0 := by
    have := cnt_mono (n := n) (P := fun j => Present j ∧ M + 1 ≤ m j) (Q := fun _ => False)
      fun j hj ⟨hp, hk⟩ => by have := hM j hj hp; omega
    have h0 := cnt_false n
    show cnt n _ = 0; omega
  have key : ∀ t, t ≤ M + 1 → H (M + 1 - t) ≤ Br * t * (b + 1) ^ t := by
    intro t
    induction t with
    | zero => intro _; simp [htop]
    | succ t ih =>
      intro ht
      have h := hstep (M + 1 - (t + 1))
      have e : M + 1 - (t + 1) + 1 = M + 1 - t := by omega
      rw [e] at h
      have ih' := ih (by omega)
      have hp : 0 < (b + 1) ^ (t + 1) := Nat.pow_pos (Nat.succ_pos b)
      calc H (M + 1 - (t + 1)) ≤ Br + (b + 1) * (Br * t * (b + 1) ^ t) :=
            Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_left _ ih') _)
        _ = Br + Br * t * (b + 1) ^ (t + 1) := by
            rw [Nat.pow_succ, Nat.mul_comm (b + 1), Nat.mul_assoc]
        _ ≤ Br * (b + 1) ^ (t + 1) + Br * t * (b + 1) ^ (t + 1) :=
            Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hp) _
        _ = Br * (t + 1) * (b + 1) ^ (t + 1) := by
            rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_comm]
  have h0 := key (M + 1) (Nat.le_refl _)
  rw [Nat.sub_self] at h0
  have hP : cnt n Present ≤ H 0 := cnt_mono fun j _ hp => ⟨hp, Nat.zero_le _⟩
  exact Nat.le_trans hP h0

/-- In a forest, the measure is bounded by its bound on the roots. -/
theorem forest_m_le {n : Nat} (Present Root : Nat → Prop) (Child : Nat → Nat → Prop)
    (m : Nat → Nat) {M : Nat} (hrm : ∀ j < n, Present j → Root j → m j ≤ M)
    (hd : ∀ i j, i < n → j < n → Present i → Child i j → m j < m i)
    (hsrc : ∀ j < n, Present j → Root j ∨ ∃ i < j, Present i ∧ Child i j) :
    ∀ j < n, Present j → m j ≤ M := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro hj hp
    rcases hsrc j hj hp with hr | ⟨i, hij, hpi, hc⟩
    · exact hrm j hj hp hr
    · have := hd i j (by omega) hj hpi hc; have := ih i hij (by omega) hpi; omega

/-- **Forests** (quantitative), with the measure bounded on the roots only. -/
theorem forest_cnt' {n : Nat} (Present Root : Nat → Prop) (Child : Nat → Nat → Prop)
    (m : Nat → Nat) {Br b M : Nat} (hroot : cnt n (fun j => Present j ∧ Root j) ≤ Br)
    (hrm : ∀ j < n, Present j → Root j → m j ≤ M)
    (hb : ∀ i < n, Present i → m i ≤ M → cnt n (Child i) ≤ b)
    (hd : ∀ i j, i < n → j < n → Present i → Child i j → m j < m i)
    (hsrc : ∀ j < n, Present j → Root j ∨ ∃ i < j, Present i ∧ Child i j) :
    cnt n Present ≤ Br * (M + 1) * (b + 1) ^ (M + 1) := by
  have hM := forest_m_le Present Root Child m hrm hd hsrc
  let Child' : Nat → Nat → Prop := fun i j => i < n ∧ j < n ∧ Present i ∧ Child i j
  refine forest_cnt Present Root Child' m hroot (fun i => ?_)
    (fun i j hpi hc => hd i j hc.1 hc.2.1 hpi hc.2.2.2) hM (fun j hj hp => ?_)
  · by_cases h : i < n ∧ Present i
    · exact Nat.le_trans (cnt_mono fun j _ hc => hc.2.2.2) (hb i h.1 h.2 (hM i h.1 h.2))
    · have := cnt_mono (n := n) (P := Child' i) (Q := fun _ => False)
        fun j _ hc => h ⟨hc.1, hc.2.2.1⟩
      rw [cnt_false] at this; omega
  · rcases hsrc j hj hp with hr | ⟨i, hij, hpi, hc⟩
    · exact Or.inl hr
    · exact Or.inr ⟨i, hij, hpi, by omega, hj, hpi, hc⟩

theorem cnt_true (n : Nat) : cnt n (fun _ => True) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cnt_succ]; simp [ih]

/-- Pairs of elements of two lists. -/
def prodL {α β : Type} (A : List α) (B : List β) : List (α × β) :=
  A.flatMap fun a => B.map fun b => (a, b)

theorem length_prodL {α β : Type} (A : List α) (B : List β) :
    (prodL A B).length = A.length * B.length := by
  induction A with
  | nil => simp [prodL]
  | cons a A ih =>
    simp only [prodL, List.flatMap_cons, List.length_append, List.length_map] at ih ⊢
    rw [ih, List.length_cons, Nat.succ_mul]; omega

theorem mem_prodL {α β : Type} {A : List α} {B : List β} {a : α} {b : β} (ha : a ∈ A)
    (hb : b ∈ B) : (a, b) ∈ prodL A B := by
  simp only [prodL, List.mem_flatMap, List.mem_map]; exact ⟨a, ha, b, hb, rfl⟩

end CK
