import InfoTheory.PaperProofs.MismatchMultiletterLMSupport.Drift
import InfoTheory.Bridge.RateDistortion
import InfoTheory.Known.Entropy

/-! Codes with a mismatched maximum-metric decoder, the mismatch capacity, and the
LM rate with its multi-letter version. Information is measured in nats. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.MismatchMultiletterLM

section LM

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Mutual information in nats. -/
noncomputable def miNats (Q : ProbDist (A × B)) : ℝ := Real.log 2 * mutualInfo Q

/-- The constraints of the LM rate: the input law `P`, the output law of `P × V`, and an
expected score at least the true one. -/
structure LMFeasible (V : DMC A B) (σ : A → B → ℝ) (P : ProbDist A)
    (Q : ProbDist (A × B)) : Prop where
  fst : Q.fst = P
  snd : Q.snd = (V.joint P).snd
  score : ∑ ab, (V.joint P).pmf ab * σ ab.1 ab.2 ≤ ∑ ab, Q.pmf ab * σ ab.1 ab.2

/-- `I_LM(P; V, σ)`: the least mutual information (nats) over the feasible laws. -/
noncomputable def lmRate (V : DMC A B) (σ : A → B → ℝ) (P : ProbDist A) : ℝ :=
  sInf (miNats '' {Q | LMFeasible V σ P Q})

/-- The LM rate optimized over the input law. -/
noncomputable def lmCapacity (V : DMC A B) (σ : A → B → ℝ) : ℝ :=
  sSup (Set.range (lmRate V σ))

theorem miNats_nonneg (Q : ProbDist (A × B)) : 0 ≤ miNats Q :=
  mul_nonneg (Real.log_nonneg one_le_two) (Bridge.mutualInfo_nonneg Q)

theorem joint_fst (V : DMC A B) (P : ProbDist A) : (V.joint P).fst = P := by
  cases P with
  | mk p h₀ h₁ =>
    simp only [ProbDist.fst, DMC.joint, ← Finset.mul_sum, V.sum_one, mul_one]

theorem joint_feasible (V : DMC A B) (σ : A → B → ℝ) (P : ProbDist A) :
    LMFeasible V σ P (V.joint P) := ⟨joint_fst V P, rfl, le_rfl⟩

theorem lmRate_le (V : DMC A B) (σ : A → B → ℝ) (P : ProbDist A) {Q : ProbDist (A × B)}
    (hQ : LMFeasible V σ P Q) : lmRate V σ P ≤ miNats Q :=
  csInf_le ⟨0, by rintro _ ⟨Q, _, rfl⟩; exact miNats_nonneg Q⟩ ⟨Q, hQ, rfl⟩

theorem le_lmRate (V : DMC A B) (σ : A → B → ℝ) (P : ProbDist A) {v : ℝ}
    (h : ∀ Q, LMFeasible V σ P Q → v ≤ miNats Q) : v ≤ lmRate V σ P :=
  le_csInf ⟨_, V.joint P, joint_feasible V σ P, rfl⟩ (by rintro _ ⟨Q, hQ, rfl⟩; exact h Q hQ)

theorem lmRate_nonneg (V : DMC A B) (σ : A → B → ℝ) (P : ProbDist A) : 0 ≤ lmRate V σ P :=
  le_lmRate V σ P fun Q _ => miNats_nonneg Q

theorem lmRate_le_log_card [Nonempty A] (V : DMC A B) (σ : A → B → ℝ) (P : ProbDist A) :
    lmRate V σ P ≤ Real.log (Fintype.card A) := by
  refine (lmRate_le V σ P (joint_feasible V σ P)).trans ?_
  have h := (Known.mutualInfo_le_entropy_fst (V.joint P)).trans
    (Bridge.shannonEntropy_le_log2_card (V.joint P).fst)
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  calc miNats (V.joint P) ≤ Real.log 2 * log2 (Fintype.card A) :=
        mul_le_mul_of_nonneg_left h h2.le
    _ = _ := by unfold log2; field_simp

theorem lmRate_bddAbove [Nonempty A] (V : DMC A B) (σ : A → B → ℝ) :
    BddAbove (Set.range (lmRate V σ)) :=
  ⟨_, by rintro _ ⟨P, rfl⟩; exact lmRate_le_log_card V σ P⟩

theorem lmRate_le_lmCapacity [Nonempty A] (V : DMC A B) (σ : A → B → ℝ) (P : ProbDist A) :
    lmRate V σ P ≤ lmCapacity V σ := le_csSup (lmRate_bddAbove V σ) ⟨P, rfl⟩

theorem lmCapacity_nonneg [Nonempty A] (V : DMC A B) (σ : A → B → ℝ) : 0 ≤ lmCapacity V σ :=
  (lmRate_nonneg V σ ProbDist.uniform).trans (lmRate_le_lmCapacity V σ _)

theorem lmCapacity_le_log_card [Nonempty A] (V : DMC A B) (σ : A → B → ℝ) :
    lmCapacity V σ ≤ Real.log (Fintype.card A) :=
  csSup_le ⟨_, ProbDist.uniform, rfl⟩ (by rintro _ ⟨P, rfl⟩; exact lmRate_le_log_card V σ P)

end LM

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The log-metric. -/
noncomputable def logMetric (q : X → Y → ℝ) (x : X) (y : Y) : ℝ := Real.log (q x y)

/-- The product metric on words of length `n`. -/
def wordMetric {n : ℕ} (q : X → Y → ℝ) (x : Fin n → X) (y : Fin n → Y) : ℝ :=
  ∏ i, q (x i) (y i)

/-- The `k`-letter LM rate of `(W, q)`, per channel use: the LM rate of the product channel
`W^k` with the product metric, optimized over input laws on `X^k` and divided by `k`. -/
noncomputable def kLetterLM (W : DMC X Y) (q : X → Y → ℝ) (k : ℕ) : ℝ :=
  lmCapacity (W.power k) (fun x y => Real.log (wordMetric q x y)) / k

/-- Message `m` is not decoded at output `y`: another message has at least its metric.
Ties are errors. -/
def DecodingError {n M : ℕ} (q : X → Y → ℝ) (c : Fin M → Fin n → X) (m : Fin M)
    (y : Fin n → Y) : Prop :=
  ∃ j, j ≠ m ∧ wordMetric q (c m) y ≤ wordMetric q (c j) y

open Classical in
/-- The error probability of message `m` over `W^n`, for a decoder that fails exactly on `E m`. -/
noncomputable def failureProb {n M : ℕ} (W : DMC X Y) (c : Fin M → Fin n → X)
    (E : Fin M → (Fin n → Y) → Prop) (m : Fin M) : ℝ :=
  ∑ y, if E m y then (W.power n).trans (c m) y else 0

/-- The average error probability over equiprobable messages. -/
noncomputable def averageFailure {n M : ℕ} (W : DMC X Y) (c : Fin M → Fin n → X)
    (E : Fin M → (Fin n → Y) → Prop) : ℝ :=
  (∑ m, failureProb W c E m) / M

/-- The average error probability of the maximum-metric decoder. -/
noncomputable def averageError {n M : ℕ} (W : DMC X Y) (q : X → Y → ℝ)
    (c : Fin M → Fin n → X) : ℝ := averageFailure W c (DecodingError q c)

/-- `R` (nats per use) is achievable with the maximum-metric decoder for `q`. -/
def Achievable (W : DMC X Y) (q : X → Y → ℝ) (R : ℝ) : Prop :=
  ∀ γ > 0, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∃ (M : ℕ) (c : Fin M → Fin n → X),
    0 < M ∧ R - γ ≤ Real.log M / n ∧ averageError W q c ≤ ε

/-- The mismatch capacity `C_q(W)` in nats per channel use. -/
noncomputable def mismatchCapacity (W : DMC X Y) (q : X → Y → ℝ) : ℝ :=
  sSup {R | Achievable W q R}

theorem log_wordMetric {n : ℕ} {q : X → Y → ℝ} (hq : ∀ x y, 0 < q x y)
    (x : Fin n → X) (y : Fin n → Y) :
    Real.log (wordMetric q x y) = wordScore (logMetric q) x y :=
  Real.log_prod fun i _ => (hq (x i) (y i)).ne'

theorem wordMetric_pos {n : ℕ} {q : X → Y → ℝ} (hq : ∀ x y, 0 < q x y)
    (x : Fin n → X) (y : Fin n → Y) : 0 < wordMetric q x y :=
  Finset.prod_pos fun i _ => hq (x i) (y i)

theorem wordMetric_le_iff {n : ℕ} {q : X → Y → ℝ} (hq : ∀ x y, 0 < q x y)
    (x z : Fin n → X) (y : Fin n → Y) :
    wordMetric q x y ≤ wordMetric q z y ↔ 0 ≤ wordAdvantage (logMetric q) x z y := by
  rw [← Real.log_le_log_iff (wordMetric_pos hq x y) (wordMetric_pos hq z y),
    log_wordMetric hq, log_wordMetric hq, wordAdvantage, sub_nonneg]

theorem failureProb_nonneg {n M : ℕ} (W : DMC X Y) (c : Fin M → Fin n → X)
    (E : Fin M → (Fin n → Y) → Prop) (m : Fin M) : 0 ≤ failureProb W c E m := by
  classical
  exact Finset.sum_nonneg fun y _ => by
    split_ifs
    exacts [(W.power n).nonneg _ _, le_rfl]

theorem failureProb_mono {n M : ℕ} (W : DMC X Y) (c : Fin M → Fin n → X)
    {E F : Fin M → (Fin n → Y) → Prop} (h : ∀ m y, E m y → F m y) (m : Fin M) :
    failureProb W c E m ≤ failureProb W c F m := by
  classical
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hE : E m y
  · rw [if_pos hE, if_pos (h m y hE)]
  · rw [if_neg hE]
    split_ifs
    exacts [(W.power n).nonneg _ _, le_rfl]

theorem averageFailure_mono {n M : ℕ} (W : DMC X Y) (c : Fin M → Fin n → X)
    {E F : Fin M → (Fin n → Y) → Prop} (h : ∀ m y, E m y → F m y) :
    averageFailure W c E ≤ averageFailure W c F :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ => failureProb_mono W c h m)
    (Nat.cast_nonneg M)

theorem averageFailure_nonneg {n M : ℕ} (W : DMC X Y) (c : Fin M → Fin n → X)
    (E : Fin M → (Fin n → Y) → Prop) : 0 ≤ averageFailure W c E :=
  div_nonneg (Finset.sum_nonneg fun m _ => failureProb_nonneg W c E m) (Nat.cast_nonneg M)

theorem averageFailure_le_of_forall {n M : ℕ} (hM : 0 < M) (W : DMC X Y)
    (c : Fin M → Fin n → X) (E : Fin M → (Fin n → Y) → Prop) {ε : ℝ}
    (h : ∀ m, failureProb W c E m ≤ ε) : averageFailure W c E ≤ ε := by
  unfold averageFailure
  rw [div_le_iff₀ (Nat.cast_pos.mpr hM)]
  calc _ ≤ ∑ _m : Fin M, ε := Finset.sum_le_sum fun m _ => h m
    _ = ε * M := by simp [mul_comm]

theorem kLetterLM_nonneg [Nonempty X] (W : DMC X Y) (q : X → Y → ℝ) (k : ℕ) :
    0 ≤ kLetterLM W q k := div_nonneg (lmCapacity_nonneg _ _) (Nat.cast_nonneg k)

theorem kLetterLM_le_log_card [Nonempty X] (W : DMC X Y) (q : X → Y → ℝ) (k : ℕ) :
    kLetterLM W q k ≤ Real.log (Fintype.card X) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa [kLetterLM] using Real.log_natCast_nonneg (Fintype.card X)
  · unfold kLetterLM
    rw [div_le_iff₀ (Nat.cast_pos.mpr hk)]
    refine (lmCapacity_le_log_card _ _).trans (le_of_eq ?_)
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, mul_comm]

theorem kLetterLM_bddAbove [Nonempty X] (W : DMC X Y) (q : X → Y → ℝ) :
    BddAbove {r | ∃ k ≥ 1, r = kLetterLM W q k} :=
  ⟨_, by rintro _ ⟨k, _, rfl⟩; exact kLetterLM_le_log_card W q k⟩

/-- `sup_{k ≥ 1}` of the `k`-letter LM rates. -/
noncomputable def multiLetterLM (W : DMC X Y) (q : X → Y → ℝ) : ℝ :=
  sSup {r | ∃ k ≥ 1, r = kLetterLM W q k}

theorem kLetterLM_le_multiLetterLM [Nonempty X] (W : DMC X Y) (q : X → Y → ℝ) {k : ℕ}
    (hk : 1 ≤ k) : kLetterLM W q k ≤ multiLetterLM W q :=
  le_csSup (kLetterLM_bddAbove W q) ⟨k, hk, rfl⟩

end InfoTheory.PaperProofs.MismatchMultiletterLM
