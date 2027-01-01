import Mathlib
import InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport.Defs
import InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport.Analytics
import InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport.Duality

/-!
# Anytime Capacity of `BSC(q)` With Feedback: Operational & Channel Definitions

This module defines:
1. The causal feedback and no-feedback streaming/anytime coding model over `BSC(q)`
   (Section II-A, Definition 1, equations (1)–(3) of `main.tex`), including both the
   per-bit i.i.d. uniform criterion and the stronger deterministic individual-sequence
   simultaneous-prefix criterion.
2. All channel constants, Gallager exponents, weighted-cut contraction factors `A`, `B`, `E`,
   root `λ₂(θ)`, focusing curve `C_focus`/`E_focus`, fixed-length feedback reliability `E_f`,
   BZH bound `E_BZH`/`R_BZH`, streaming floor `E_≤3`, and stack lower bound `R_WC`
   (Section II-B, equations (4)–(12), (17), (22)).
-/

namespace InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport

open Real
open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport

/-! ### 1. Arrival Schedule and Anytime Coding Model -/

/-- Arrival time `s_i = ⌈i / R⌉` of the `i`-th source bit (1-indexed, `i ≥ 1`). -/
noncomputable def arrivalTime (R : ℝ) (i : ℕ) : ℕ :=
  Nat.ceil ((i : ℝ) / R)

/-- Number of source bits `k_t = ⌊R * t⌋` available at channel use `t`. -/
noncomputable def bitsAvailable (R : ℝ) (t : ℕ) : ℕ :=
  Nat.floor (R * (t : ℝ))

/-- Per-use arrival increment `b_t = k_t - k_{t-1}` for `t ≥ 1`. -/
noncomputable def bitIncrement (R : ℝ) (t : ℕ) : ℕ :=
  bitsAvailable R t - bitsAvailable R (t - 1)

lemma bitsAvailable_zero (R : ℝ) : bitsAvailable R 0 = 0 := by
  simp [bitsAvailable]

lemma bitsAvailable_mono {R : ℝ} (hR : 0 ≤ R) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    bitsAvailable R t₁ ≤ bitsAvailable R t₂ := by
  unfold bitsAvailable
  exact Nat.floor_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hR)

lemma arrivalTime_le_iff {R : ℝ} (hR : 0 < R) {i t : ℕ} :
    arrivalTime R i ≤ t ↔ i ≤ bitsAvailable R t := by
  unfold arrivalTime bitsAvailable
  rw [Nat.ceil_le, Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ R * (t : ℝ))]
  rw [div_le_iff₀ hR, mul_comm]

lemma bitIncrement_le_one {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (t : ℕ) :
    bitIncrement R t ≤ 1 := by
  unfold bitIncrement bitsAvailable
  cases t with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel]
    have h1 : R * ((n + 1 : ℕ) : ℝ) < (Nat.floor (R * (n : ℝ)) : ℝ) + 2 := by
      have hlt : R * (n : ℝ) < (Nat.floor (R * (n : ℝ)) : ℝ) + 1 := Nat.lt_floor_add_one _
      push_cast
      linarith
    have h2 : Nat.floor (R * ((n + 1 : ℕ) : ℝ)) < Nat.floor (R * (n : ℝ)) + 2 := by
      rw [Nat.floor_lt (by positivity)]
      exact_mod_cast h1
    omega

/-- A deterministic causal feedback anytime code of rate `R > 0`.
At channel use `j + 1` (0-indexed `j : ℕ`), `k_{j+1}` source bits are available and `j`
past channel outputs `y_prev : Fin j → Bool` have been observed.
At time `t : ℕ`, `dec t y` outputs estimates for all `k_t` available bits. -/
structure AnytimeFeedbackCode (R : ℝ) where
  enc : (j : ℕ) → (Fin (bitsAvailable R (j + 1)) → Bool) → (Fin j → Bool) → Bool
  dec : (t : ℕ) → (Fin t → Bool) → (Fin (bitsAvailable R t) → Bool)

/-- A causal anytime code has no feedback if its encoder ignores past channel outputs. -/
def AnytimeFeedbackCode.IsNoFeedback {R : ℝ} (code : AnytimeFeedbackCode R) : Prop :=
  ∀ (j : ℕ) (b : Fin (bitsAvailable R (j + 1)) → Bool) (y₁ y₂ : Fin j → Bool),
    code.enc j b y₁ = code.enc j b y₂

/-- Prefix restriction of an infinite binary source stream `b : ℕ → Bool` to `Fin m`. -/
def streamPrefix (b : ℕ → Bool) (m : ℕ) : Fin m → Bool :=
  fun i => b i.1

/-- Restriction of a finite source prefix `b : Fin m₂ → Bool` to `Fin m₁` when `m₁ ≤ m₂`. -/
def finPrefix {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (b : Fin m₂ → Bool) : Fin m₁ → Bool :=
  fun i => b ⟨i.1, lt_of_lt_of_le i.2 h⟩

/-- Exact `BSC(q)` channel transition probability `P(y^t | b)` for a fixed source prefix
`b : Fin (k_t) → Bool` over `t` channel uses. -/
noncomputable def anytimeBscProbPrefix {R : ℝ} (hR : 0 ≤ R) (q : ℝ)
    (code : AnytimeFeedbackCode R) (t : ℕ) (b : Fin (bitsAvailable R t) → Bool)
    (y : Fin t → Bool) : ℝ :=
  ∏ j : Fin t,
    let b_j : Fin (bitsAvailable R (j.1 + 1)) → Bool :=
      finPrefix (bitsAvailable_mono hR j.2) b
    if y j = code.enc j.1 b_j (prefixOf y j) then (1 - q) else q

/-- Exact `BSC(q)` channel transition probability `P(y^t | b)` for an infinite source
stream `b : ℕ → Bool` over `t` channel uses. -/
noncomputable def anytimeBscProb {R : ℝ} (q : ℝ) (code : AnytimeFeedbackCode R)
    (b : ℕ → Bool) (t : ℕ) (y : Fin t → Bool) : ℝ :=
  ∏ j : Fin t,
    if y j = code.enc j.1 (streamPrefix b (bitsAvailable R (j.1 + 1))) (prefixOf y j)
    then (1 - q) else q

lemma anytimeBscProbPrefix_streamPrefix {R : ℝ} (hR : 0 ≤ R) (q : ℝ)
    (code : AnytimeFeedbackCode R) (b : ℕ → Bool) (t : ℕ) (y : Fin t → Bool) :
    anytimeBscProbPrefix hR q code t (streamPrefix b (bitsAvailable R t)) y =
      anytimeBscProb q code b t y := by
  unfold anytimeBscProbPrefix anytimeBscProb
  refine Finset.prod_congr rfl fun j _ => ?_
  have hpref : finPrefix (bitsAvailable_mono hR j.2) (streamPrefix b (bitsAvailable R t)) =
      streamPrefix b (bitsAvailable R (j.1 + 1)) := by
    ext k; rfl
  rw [hpref]

lemma anytimeBscProb_nonneg {R : ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (code : AnytimeFeedbackCode R) (b : ℕ → Bool) (t : ℕ) (y : Fin t → Bool) :
    0 ≤ anytimeBscProb q code b t y := by
  unfold anytimeBscProb
  refine Finset.prod_nonneg fun j _ => ?_
  split_ifs <;> linarith

lemma anytimeBscProb_snoc {R : ℝ} (q : ℝ) (code : AnytimeFeedbackCode R)
    (b : ℕ → Bool) (t : ℕ) (y₀ : Fin t → Bool) (bit : Bool) :
    anytimeBscProb q code b (t + 1) (Fin.snoc y₀ bit) =
      anytimeBscProb q code b t y₀ *
        (if bit = code.enc t (streamPrefix b (bitsAvailable R (t + 1))) y₀
         then (1 - q) else q) := by
  unfold anytimeBscProb
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fin.snoc_castSucc, prefixOf_snoc_castSucc]
    rfl
  · rw [Fin.snoc_last, prefixOf_snoc_last]
    rfl

lemma sum_anytimeBscProb_eq_one {R : ℝ} (q : ℝ) (code : AnytimeFeedbackCode R)
    (b : ℕ → Bool) (t : ℕ) :
    ∑ y : Fin t → Bool, anytimeBscProb q code b t y = 1 := by
  induction t with
  | zero => simp [anytimeBscProb]
  | succ n ih =>
    rw [sum_fin_succ_bool]
    have hstep : ∀ y₀ : Fin n → Bool,
        anytimeBscProb q code b (n + 1) (Fin.snoc y₀ false) +
          anytimeBscProb q code b (n + 1) (Fin.snoc y₀ true) =
        anytimeBscProb q code b n y₀ := by
      intro y₀
      rw [anytimeBscProb_snoc, anytimeBscProb_snoc]
      cases code.enc n (streamPrefix b (bitsAvailable R (n + 1))) y₀ <;> simp <;> ring
    simp_rw [hstep]
    exact ih

/-- Individual-sequence simultaneous-prefix error probability
`Pr[∃ j ≤ i : B̂_j(t) ≠ b_j]` (1-indexed `i ≥ 1`, `t ≥ s_i`). -/
noncomputable def indivPrefixErrorProb {R : ℝ} (q : ℝ) (code : AnytimeFeedbackCode R)
    (b : ℕ → Bool) (i t : ℕ) : ℝ :=
  ∑ y : Fin t → Bool,
    if (∃ j : Fin (bitsAvailable R t), j.1 < i ∧ code.dec t y j ≠ b j.1)
    then anytimeBscProb q code b t y else 0

/-- Per-bit error probability `Pr[B̂_i(t) ≠ B_i]` under i.i.d. `Bernoulli(1/2)` source bits
for 1-indexed bit `i ≥ 1` at time `t ≥ s_i`. -/
noncomputable def perBitErrorProb {R : ℝ} (hR : 0 ≤ R) (q : ℝ) (code : AnytimeFeedbackCode R)
    (i t : ℕ) : ℝ :=
  (1 / (2 : ℝ) ^ (bitsAvailable R t)) *
    ∑ b : Fin (bitsAvailable R t) → Bool,
      ∑ y : Fin t → Bool,
        if (∃ h : i - 1 < bitsAvailable R t, code.dec t y ⟨i - 1, h⟩ ≠ b ⟨i - 1, h⟩)
        then anytimeBscProbPrefix hR q code t b y else 0

/-- Individual-sequence simultaneous-prefix achievability (equation (3) of `main.tex`). -/
def IsAnytimeAchievableIndivPrefix (q R α : ℝ) : Prop :=
  0 < R ∧ 0 < α ∧
    ∃ (code : AnytimeFeedbackCode R) (K : ℝ), 0 ≤ K ∧
      ∀ (b : ℕ → Bool) (i t : ℕ), 1 ≤ i → arrivalTime R i ≤ t →
        indivPrefixErrorProb q code b i t ≤ K * (2 : ℝ) ^ (-α * ((t - arrivalTime R i : ℕ) : ℝ))

/-- Standard per-bit anytime achievability with feedback (Definition 1, eq. (2)). -/
def IsAnytimeAchievable (q R α : ℝ) : Prop :=
  ∃ hR : 0 < R, 0 < α ∧
    ∃ (code : AnytimeFeedbackCode R) (K : ℝ), 0 ≤ K ∧
      ∀ (i t : ℕ), 1 ≤ i → arrivalTime R i ≤ t →
        perBitErrorProb hR.le q code i t ≤ K * (2 : ℝ) ^ (-α * ((t - arrivalTime R i : ℕ) : ℝ))

/-- Standard per-bit anytime achievability without feedback. -/
def IsAnytimeAchievableNoFeedback (q R α : ℝ) : Prop :=
  ∃ hR : 0 < R, 0 < α ∧
    ∃ (code : AnytimeFeedbackCode R) (K : ℝ), code.IsNoFeedback ∧ 0 ≤ K ∧
      ∀ (i t : ℕ), 1 ≤ i → arrivalTime R i ≤ t →
        perBitErrorProb hR.le q code i t ≤ K * (2 : ℝ) ^ (-α * ((t - arrivalTime R i : ℕ) : ℝ))

/-- Anytime capacity `C_any(α)` with noiseless feedback (Definition 1). -/
noncomputable def anytimeCapacity (q α : ℝ) : ℝ :=
  sSup { R : ℝ | IsAnytimeAchievable q R α }

/-- Anytime reliability function `α*(R)` with noiseless feedback (Definition 1). -/
noncomputable def anytimeReliability (q R : ℝ) : ℝ :=
  sSup { α : ℝ | 0 < α ∧ R < anytimeCapacity q α }

/-- No-feedback anytime capacity `C_any^nf(α)`. -/
noncomputable def anytimeCapacityNF (q α : ℝ) : ℝ :=
  sSup { R : ℝ | IsAnytimeAchievableNoFeedback q R α }

/-- No-feedback anytime reliability function `α_nf*(R)`. -/
noncomputable def anytimeReliabilityNF (q R : ℝ) : ℝ :=
  sSup { α : ℝ | 0 < α ∧ R < anytimeCapacityNF q α }

/-- Individual-sequence simultaneous-prefix achievability implies per-bit i.i.d. achievability. -/
theorem isAnytimeAchievable_of_indivPrefix {q R α : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (h : IsAnytimeAchievableIndivPrefix q R α) :
    IsAnytimeAchievable q R α := by
  rcases h with ⟨hR, hα, code, K, hK, hbound⟩
  refine ⟨hR, hα, code, K, hK, fun i t hi ht => ?_⟩
  unfold perBitErrorProb
  have hle_b : ∀ b : Fin (bitsAvailable R t) → Bool,
      (∑ y : Fin t → Bool,
        if (∃ h : i - 1 < bitsAvailable R t, code.dec t y ⟨i - 1, h⟩ ≠ b ⟨i - 1, h⟩)
        then anytimeBscProbPrefix hR.le q code t b y else 0) ≤
      K * (2 : ℝ) ^ (-α * ((t - arrivalTime R i : ℕ) : ℝ)) := by
    intro b
    let b_ext : ℕ → Bool := fun n => if h : n < bitsAvailable R t then b ⟨n, h⟩ else false
    have hpref : streamPrefix b_ext (bitsAvailable R t) = b := by
      ext k; simp [streamPrefix, b_ext, k.2]
    calc ∑ y : Fin t → Bool,
          (if (∃ h : i - 1 < bitsAvailable R t, code.dec t y ⟨i - 1, h⟩ ≠ b ⟨i - 1, h⟩)
           then anytimeBscProbPrefix hR.le q code t b y else 0)
        ≤ indivPrefixErrorProb q code b_ext i t := by
          unfold indivPrefixErrorProb
          refine Finset.sum_le_sum fun y _ => ?_
          rw [← hpref, anytimeBscProbPrefix_streamPrefix]
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; apply h2
            rcases h1 with ⟨hlt, hne⟩
            refine ⟨⟨i - 1, hlt⟩, Nat.sub_lt (by omega) (by omega), ?_⟩
            simpa [streamPrefix, b_ext, hlt] using hne
          · exact anytimeBscProb_nonneg hq0 hq1 code b_ext t y
          · exact le_rfl
      _ ≤ K * (2 : ℝ) ^ (-α * ((t - arrivalTime R i : ℕ) : ℝ)) := hbound b_ext i t hi ht
  calc (1 / (2 : ℝ) ^ bitsAvailable R t) *
        ∑ b : Fin (bitsAvailable R t) → Bool,
          ∑ y : Fin t → Bool,
            (if (∃ h : i - 1 < bitsAvailable R t, code.dec t y ⟨i - 1, h⟩ ≠ b ⟨i - 1, h⟩)
             then anytimeBscProbPrefix hR.le q code t b y else 0)
      ≤ (1 / (2 : ℝ) ^ bitsAvailable R t) *
        ∑ _b : Fin (bitsAvailable R t) → Bool,
          (K * (2 : ℝ) ^ (-α * ((t - arrivalTime R i : ℕ) : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum fun b _ => hle_b b
    _ = K * (2 : ℝ) ^ (-α * ((t - arrivalTime R i : ℕ) : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ bitsAvailable R t := by positivity
        field_simp [h2pos.ne']

/-! ### 2. Channel Constants, Gallager Exponents, and Weighted-Cut Functions -/

/-- Natural log-likelihood ratio `L = ln((1 - q) / q)`. -/
noncomputable def L_bsc (q : ℝ) : ℝ := Real.log ((1 - q) / q)

/-- Base-2 log-likelihood ratio `ℓ = log₂((1 - q) / q) = L / ln 2`. -/
noncomputable def ell_bsc (q : ℝ) : ℝ := log2 ((1 - q) / q)

/-- Capacity `C = 1 - h(q)` of `BSC(q)`. -/
noncomputable def C_bsc (q : ℝ) : ℝ := bscCapacity q

/-- Burnashev divergence `C₁ = (p - q) ℓ = D(Ber(p) ‖ Ber(q))`. -/
noncomputable def C1_bsc (q : ℝ) : ℝ := (1 - 2 * q) * ell_bsc q

/-- Channel dispersion `V = p q ℓ² ln 2 = p q L² / ln 2`. -/
noncomputable def V_bsc (q : ℝ) : ℝ := (1 - q) * q * (L_bsc q) ^ 2 / Real.log 2

/-- Bhattacharyya exponent `D = -log₂(2 √(pq))`. -/
noncomputable def D_bsc (q : ℝ) : ℝ := -log2 (2 * Real.sqrt ((1 - q) * q))

/-- Three-message zero-rate exponent `F₃(q) = -log₂(p^(2/3) q^(1/3) + p^(1/3) q^(2/3))`. -/
noncomputable def F3_bsc (q : ℝ) : ℝ := zeroRateExp q

/-- Gallager's `E₀(ρ) = ρ - (1 + ρ) log₂(p^(1/(1+ρ)) + q^(1/(1+ρ)))`. -/
noncomputable def E0_bsc (q ρ : ℝ) : ℝ :=
  ρ - (1 + ρ) * log2 ((1 - q) ^ (1 / (1 + ρ)) + q ^ (1 / (1 + ρ)))

/-- Tilted crossover `δ_ρ = q^(1/(1+ρ)) / (p^(1/(1+ρ)) + q^(1/(1+ρ)))`. -/
noncomputable def deltaRho (q ρ : ℝ) : ℝ :=
  q ^ (1 / (1 + ρ)) / ((1 - q) ^ (1 / (1 + ρ)) + q ^ (1 / (1 + ρ)))

/-- Derivative `E₀'(ρ) = 1 - h(δ_ρ)`. -/
noncomputable def E0_deriv (q ρ : ℝ) : ℝ :=
  1 - BscFeedbackExactReliabilitySupport.binEntropy (deltaRho q ρ)

/-- Sphere-packing exponent `E_sp(q, R) = sup_{ρ ≥ 0} [E₀(ρ) - ρ R]`. -/
noncomputable def E_sp (q R : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ ρ : ℝ, 0 ≤ ρ ∧ v = E0_bsc q ρ - ρ * R }

/-- Random-coding exponent `E_r(q, R) = sup_{ρ ∈ [0, 1]} [E₀(ρ) - ρ R]`. -/
noncomputable def E_r (q R : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ v = E0_bsc q ρ - ρ * R }

/-- Critical rate `R_crit(q) = E₀'(1)`. -/
noncomputable def R_crit (q : ℝ) : ℝ := E0_deriv q 1

/-- Streaming sphere-packing threshold `R₃(q) = E₀'(3)`. -/
noncomputable def R_3 (q : ℝ) : ℝ := E0_deriv q 3

/-- Inverse `ρ₀(θ)` of `E₀` (unique solution to `E₀(ρ₀(θ)) = θ` for `θ ∈ (0, D)`). -/
noncomputable def rho0_bsc (q θ : ℝ) : ℝ :=
  sSup { ρ : ℝ | 0 ≤ ρ ∧ E0_bsc q ρ ≤ θ }

/-- Uncertainty-focusing capacity `C_focus(θ) = θ / ρ₀(θ)`. -/
noncomputable def C_focus (q θ : ℝ) : ℝ := θ / rho0_bsc q θ

/-- Uncertainty-focusing exponent `E_focus(q, R) = inf_{0 ≤ R' < R} (R / (R - R')) E_sp(q, R')`. -/
noncomputable def E_focus (q R : ℝ) : ℝ :=
  sInf { v : ℝ | ∃ R' : ℝ, 0 ≤ R' ∧ R' < R ∧ v = (R / (R - R')) * E_sp q R' }

/-- Weighted-cut isolated factor `A(s) = p^(1-s) q^s + q^(1-s) p^s`. -/
noncomputable def A_cut (q s : ℝ) : ℝ :=
  (1 - q) ^ (1 - s) * q ^ s + q ^ (1 - s) * (1 - q) ^ s

/-- Weighted-cut balanced factor `B(ρ, s) = (p^(1-s) + q^(1-s)) ((p^(s/ρ) + q^(s/ρ)) / 2)^ρ`. -/
noncomputable def B_cut (q ρ s : ℝ) : ℝ :=
  ((1 - q) ^ (1 - s) + q ^ (1 - s)) *
    (((1 - q) ^ (s / ρ) + q ^ (s / ρ)) / 2) ^ ρ

/-- Weighted-cut contraction exponent `E(ρ, s) = -log₂(max(A(s), B(ρ, s)))`. -/
noncomputable def E_cut (q ρ s : ℝ) : ℝ :=
  -log2 (max (A_cut q s) (B_cut q ρ s))

/-- Unique root `λ₂(θ) ∈ (0, 1/2)` solving `A(λ₂(θ)) = 2^(-θ)` for `θ ∈ (0, D)`. -/
noncomputable def lambda2_bsc (q θ : ℝ) : ℝ :=
  sSup { lam : ℝ | 0 ≤ lam ∧ lam ≤ 1 / 2 ∧ (2 : ℝ) ^ (-θ) ≤ A_cut q lam }

/-- Gallager-tilt crossing `ρ_x(q) = inf {ρ > 0 : A(ρ/(1+ρ)) > B(ρ, ρ/(1+ρ))}`. -/
noncomputable def rho_x_bsc (q : ℝ) : ℝ :=
  sInf { ρ : ℝ | 0 < ρ ∧ B_cut q ρ (ρ / (1 + ρ)) < A_cut q (ρ / (1 + ρ)) }

/-- Fixed-length feedback error probability `P_f(n, M)` for `M` equiprobable messages. -/
noncomputable def P_f (q : ℝ) (n M : ℕ) : ℝ := minAvgErrorProb q n M

/-- Fixed-blocklength feedback reliability function `E_f(q, R)` (eq. (11) of `main.tex`). -/
noncomputable def E_f_bsc (q R : ℝ) : ℝ :=
  if R = 0 then F3_bsc q
  else Filter.limsup (fun n : ℕ => -log2 (P_f q n (msgCount n R)) / (n : ℝ)) Filter.atTop

/-- Tangent exponent `ρ*(q)` solving `E₀(ρ*(q)) = F₃(q)`. -/
noncomputable def rhoStar_bsc (q : ℝ) : ℝ := rho0_bsc q (F3_bsc q)

/-- Converse corner `R₀(q) = F₃(q) / ρ*(q)`. -/
noncomputable def R_0_bsc (q : ℝ) : ℝ := F3_bsc q / rhoStar_bsc q

/-- Tangent rate `R_tan(q) = E₀'(ρ*(q))`. -/
noncomputable def R_tan_bsc (q : ℝ) : ℝ := E0_deriv q (rhoStar_bsc q)

/-- BZH straight-line upper bound `E_BZH(q, R)` (eq. (12) of `main.tex`). -/
noncomputable def E_BZH_bsc (q R : ℝ) : ℝ := tangentBound q R

/-- Inverse `R_BZH(θ)` of `E_BZH(q, ·)` at exponent `θ ∈ (0, F₃(q))`. -/
noncomputable def R_BZH_bsc (q θ : ℝ) : ℝ :=
  sSup { R : ℝ | 0 ≤ R ∧ R < C_bsc q ∧ θ ≤ E_BZH_bsc q R }

/-- Streaming sphere-packing floor `E_≤3(q, R) = sup_{0 < ρ ≤ 3} [E₀(ρ) - ρ R]`. -/
noncomputable def E_le3_bsc (q R : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 3 ∧ v = E0_bsc q ρ - ρ * R }

/-- Stack-protocol unified anytime capacity lower bound `R_WC(θ)` (eq. (22) of `main.tex`). -/
noncomputable def R_WC_bsc (q θ : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ ρ s : ℝ, 0 < ρ ∧ 0 < s ∧ s ≤ min ρ 1 ∧ θ < E_cut q ρ s ∧
    v = (1 - 2 * lambda2_bsc q θ) * θ /
      (ρ * (1 - lambda2_bsc q θ + (lambda2_bsc q θ) ^ 2 / s) - (lambda2_bsc q θ) ^ 2) }

end InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport
