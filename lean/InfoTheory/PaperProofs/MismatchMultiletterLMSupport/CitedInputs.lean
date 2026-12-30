import InfoTheory.PaperProofs.MismatchMultiletterLMSupport.Capacity

/-! Published coding theorems that the paper uses and does not reprove. Each is a named
proposition about every finite channel and positive metric. No theorem here is an axiom. -/

namespace InfoTheory.PaperProofs.MismatchMultiletterLM

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- `R` (nats per use) is achievable by decoders from the class `F`. A decoder is described by
its failure event: `E m y` says that message `m` is not output at `y`. -/
def AchievableBy (W : DMC X Y)
    (F : ∀ {n M : ℕ}, (Fin M → Fin n → X) → (Fin M → (Fin n → Y) → Prop) → Prop) (R : ℝ) : Prop :=
  ∀ γ > 0, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∃ (M : ℕ) (c : Fin M → Fin n → X)
    (E : Fin M → (Fin n → Y) → Prop), F c E ∧
      0 < M ∧ R - γ ≤ Real.log M / n ∧ averageFailure W c E ≤ ε

/-- The threshold decoder outputs `m` when `m` alone has metric at least `T`. -/
def ThresholdFailure {n M : ℕ} (q : X → Y → ℝ) (T : ℝ) (c : Fin M → Fin n → X) (m : Fin M)
    (y : Fin n → Y) : Prop :=
  ¬ (T ≤ wordMetric q (c m) y ∧ ∀ j, j ≠ m → wordMetric q (c j) y < T)

/-- The threshold capacity: the threshold may depend on the code. -/
noncomputable def thresholdCapacity (W : DMC X Y) (q : X → Y → ℝ) : ℝ :=
  sSup {R | AchievableBy W (fun c E => ∃ T, E = ThresholdFailure q T c) R}

/-- The decoder with margin `d` outputs `m` when its log-metric per symbol exceeds that of
every other message by at least `d`. -/
def MarginFailure {n M : ℕ} (q : X → Y → ℝ) (d : ℝ) (c : Fin M → Fin n → X) (m : Fin M)
    (y : Fin n → Y) : Prop :=
  ¬ ∀ j, j ≠ m → Real.log (wordMetric q (c j) y) / n + d ≤ Real.log (wordMetric q (c m) y) / n

/-- The mismatch capacity with margin `d`. -/
noncomputable def marginCapacity (W : DMC X Y) (q : X → Y → ℝ) (d : ℝ) : ℝ :=
  sSup {R | AchievableBy W (fun c E => E = MarginFailure q d c) R}

/-- The mismatch capacity with a constant margin: the supremum over `d > 0`. -/
noncomputable def constantMarginCapacity (W : DMC X Y) (q : X → Y → ℝ) : ℝ :=
  sSup {C | ∃ d > 0, C = marginCapacity W q d}

/-- Csiszár and Narayan, "Channel capacity for a given decoding metric", IEEE Trans. Inf. Theory
41(1), 1995 (published version): Proposition 1 applied to the product channel, as in (17) and
the remark after Problem 5. Below the `k`-letter LM rate there are codes whose maximal error
probability decays exponentially. -/
def CsiszarNarayanAchievability.{u, v} : Prop :=
  ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] [Nonempty X] (W : DMC X Y)
    (q : X → Y → ℝ), (∀ x y, 0 < q x y) → ∀ k ≥ 1, ∀ R < kLetterLM W q k,
    ∃ κ > 0, ∃ N : ℕ, ∀ n ≥ N, ∃ (M : ℕ) (c : Fin M → Fin n → X), 0 < M ∧
      R ≤ Real.log M / n ∧
        ∀ m, failureProb W c (DecodingError q c) m ≤ Real.exp (-(κ * n))

/-- Csiszár and Narayan (1995), Section V, the lines before Problem 7: the product-space LM
rates are lower bounds on the threshold capacity. -/
def CsiszarNarayanThreshold.{u, v} : Prop :=
  ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] [Nonempty X] (W : DMC X Y)
    (q : X → Y → ℝ), (∀ x y, 0 < q x y) → ∀ k ≥ 1, kLetterLM W q k ≤ thresholdCapacity W q

/-- Somekh-Baruch, "Converse theorems for the DMC with mismatched decoding", IEEE Trans. Inf.
Theory 64(9), 2018 (read as arXiv:1805.10695v1): Theorem 1. The constant-margin capacity is the
limit superior of the multi-letter LM rates. -/
def SomekhBaruchConstantMargin.{u, v} : Prop :=
  ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] [Nonempty X] (W : DMC X Y)
    (q : X → Y → ℝ), (∀ x y, 0 < q x y) →
    constantMarginCapacity W q = Filter.limsup (kLetterLM W q) Filter.atTop

end InfoTheory.PaperProofs.MismatchMultiletterLM
