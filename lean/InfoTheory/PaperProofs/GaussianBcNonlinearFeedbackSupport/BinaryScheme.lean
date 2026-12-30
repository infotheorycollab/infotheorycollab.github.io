import InfoTheory.Problems.GaussianBcFeedbackSumCapacity
import InfoTheory.Known.Certificates.GaussianBcFeedbackSumCapacity
import InfoTheory.PaperProofs.GaussianBcNonlinearFeedbackSupport.LogCoshBound

/-!
# Binary Feedback Schemes and Corollary 1 (Moment Bound)

Defines an `n`-letter binary feedback scheme `BinaryFeedbackScheme n` driven by
`(u₁, u₂) ∈ Bool × Bool` (interpreted as `{±1}²` via `bsign`), its causal channel outputs,
conditional energy `condEnergy`, mismatched-decoding GMI `mismatchedRate`, and proves
**Corollary 1** (`mismatchedRate_ge_momentBound`):

If `E[F_k(Y_k^n)^6] < ∞`, then `μ_k ≥ B_k`, where
`B_k = s_k E[U_k F_k] - (s_k^2 / 2) E[F_k^2] + (s_k^4 / 12) E[F_k^4] - (s_k^6 / 45) E[F_k^6]`.
-/

open MeasureTheory
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.GaussianBcNonlinearFeedbackSupport

open InfoTheory InfoTheory.Problems.GaussianBcFeedbackSumCapacity
open InfoTheory.Known.Certificates.GaussianBcFeedbackSumCapacity

/-- Sign map `Bool → {±1} ⊆ ℝ`: `true ↦ 1`, `false ↦ -1`. -/
def bsign (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma bsign_true : bsign true = 1 := rfl
@[simp] lemma bsign_false : bsign false = -1 := rfl

lemma bsign_not (b : Bool) : bsign (!b) = -bsign b := by cases b <;> norm_num [bsign]
lemma bsign_sq (b : Bool) : bsign b ^ 2 = 1 := by cases b <;> norm_num [bsign]
lemma abs_bsign (b : Bool) : |bsign b| = 1 := by cases b <;> norm_num [bsign]

/-- An `n`-letter binary feedback scheme driven by `(u₁, u₂) ∈ Bool × Bool` (representing `{±1}²`).
    Works directly on the unit-noise rescaled channel `Y_{k,i} = h_k X_i + Z_{k,i}`
    with independent `Z_{k,i} ~ N(0, 1)`. -/
structure BinaryFeedbackScheme (n : ℕ) where
  enc : Fin n → Bool → Bool → BcBlock n → ℝ
  causal : ∀ (i : Fin n) (u₁ u₂ : Bool) (y y' : BcBlock n),
    (∀ t : Fin n, t < i → y.1 t = y'.1 t ∧ y.2 t = y'.2 t) → enc i u₁ u₂ y = enc i u₁ u₂ y'
  measurable_enc : ∀ i u₁ u₂, Measurable (enc i u₁ u₂)

namespace BinaryFeedbackScheme

variable {n : ℕ} (S : BinaryFeedbackScheme n) (h₁ h₂ : ℝ)

/-- One pass of the channel equations `y_{k,i} = h_k X_i + z_{k,i}`. -/
def step (u₁ u₂ : Bool) (z y : BcBlock n) : BcBlock n :=
  (fun i => h₁ * S.enc i u₁ u₂ y + z.1 i, fun i => h₂ * S.enc i u₁ u₂ y + z.2 i)

/-- Received blocks for binary inputs `(u₁, u₂)` and noise `z`. -/
def output (u₁ u₂ : Bool) (z : BcBlock n) : BcBlock n :=
  (S.step h₁ h₂ u₁ u₂ z)^[n] z

/-- Transmitted block along the realized outputs. -/
def input (u₁ u₂ : Bool) (z : BcBlock n) : Fin n → ℝ :=
  fun i => S.enc i u₁ u₂ (S.output h₁ h₂ u₁ u₂ z)

theorem iterate_stable (u₁ u₂ : Bool) (z : BcBlock n) (k : ℕ) :
    ∀ t : Fin n, t.val < k →
      ((S.step h₁ h₂ u₁ u₂ z)^[k + 1] z).1 t = ((S.step h₁ h₂ u₁ u₂ z)^[k] z).1 t ∧
      ((S.step h₁ h₂ u₁ u₂ z)^[k + 1] z).2 t = ((S.step h₁ h₂ u₁ u₂ z)^[k] z).2 t := by
  induction k with
  | zero => intro t ht; exact absurd ht (Nat.not_lt_zero _)
  | succ k ih =>
    intro t ht
    have henc : S.enc t u₁ u₂ ((S.step h₁ h₂ u₁ u₂ z)^[k + 1] z) =
        S.enc t u₁ u₂ ((S.step h₁ h₂ u₁ u₂ z)^[k] z) :=
      S.causal t u₁ u₂ _ _ (fun s hs =>
        ih s (lt_of_lt_of_le (Fin.lt_def.mp hs) (Nat.lt_succ_iff.mp ht)))
    rw [Function.iterate_succ_apply' _ (k + 1), step]
    dsimp only
    rw [henc, Function.iterate_succ_apply' _ k]
    exact ⟨rfl, rfl⟩

/-- The received block `output` solves the causal channel equations. -/
theorem output_fixed (u₁ u₂ : Bool) (z : BcBlock n) :
    S.step h₁ h₂ u₁ u₂ z (S.output h₁ h₂ u₁ u₂ z) = S.output h₁ h₂ u₁ u₂ z := by
  have hs := S.iterate_stable h₁ h₂ u₁ u₂ z n
  unfold output
  rw [← Function.iterate_succ_apply' (S.step h₁ h₂ u₁ u₂ z) n]
  exact Prod.ext (funext fun t => (hs t t.2).1) (funext fun t => (hs t t.2).2)

/-- Uniqueness of the causal solution. -/
theorem eq_output_of_fixed (u₁ u₂ : Bool) (z y : BcBlock n)
    (hy : S.step h₁ h₂ u₁ u₂ z y = y) : y = S.output h₁ h₂ u₁ u₂ z := by
  have key : ∀ k : ℕ, ∀ t : Fin n, t.val < k →
      ((S.step h₁ h₂ u₁ u₂ z)^[k] z).1 t = y.1 t ∧
      ((S.step h₁ h₂ u₁ u₂ z)^[k] z).2 t = y.2 t := by
    intro k
    induction k with
    | zero => intro t ht; exact absurd ht (Nat.not_lt_zero _)
    | succ k ih =>
      intro t ht
      have henc : S.enc t u₁ u₂ ((S.step h₁ h₂ u₁ u₂ z)^[k] z) = S.enc t u₁ u₂ y :=
        S.causal t u₁ u₂ _ _ (fun s hs =>
          ih s (lt_of_lt_of_le (Fin.lt_def.mp hs) (Nat.lt_succ_iff.mp ht)))
      rw [Function.iterate_succ_apply']
      simp only [step, henc]
      constructor
      · conv_rhs => rw [← hy]
        rfl
      · conv_rhs => rw [← hy]
        rfl
  unfold output
  exact (Prod.ext (funext fun t => (key n t t.2).1) (funext fun t => (key n t t.2).2)).symm

/-- Measurability of `output`. -/
theorem measurable_output (u₁ u₂ : Bool) : Measurable (S.output h₁ h₂ u₁ u₂) := by
  have hstep : ∀ g : BcBlock n → BcBlock n, Measurable g →
      Measurable (fun w => S.step h₁ h₂ u₁ u₂ w (g w)) := by
    intro g hg
    refine Measurable.prodMk ?_ ?_
    · exact measurable_pi_iff.mpr fun i =>
        ((S.measurable_enc i u₁ u₂).comp hg).const_mul h₁ |>.add
          ((measurable_pi_apply i).comp measurable_fst)
    · exact measurable_pi_iff.mpr fun i =>
        ((S.measurable_enc i u₁ u₂).comp hg).const_mul h₂ |>.add
          ((measurable_pi_apply i).comp measurable_snd)
  have hk : ∀ k : ℕ, Measurable (fun w => (S.step h₁ h₂ u₁ u₂ w)^[k] w) := by
    intro k
    induction k with
    | zero => exact measurable_id
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      exact hstep _ ih
  exact hk n

/-- Conditional block energy `e(u₁, u₂) = E[∑_i X_i² | U = (u₁, u₂)]` in `ℝ≥0∞`. -/
noncomputable def condEnergy (u₁ u₂ : Bool) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (∑ i : Fin n, (S.input h₁ h₂ u₁ u₂ z i) ^ 2) ∂(BcFeedbackCode.noise n)

/-- Joint expectation over uniform `(U₁, U₂) ∈ Bool × Bool` and independent noise `noise n`. -/
noncomputable def expect {n : ℕ} (f : Bool → Bool → BcBlock n → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ u₁ : Bool, ∑ u₂ : Bool, ∫ z, f u₁ u₂ z ∂(BcFeedbackCode.noise n)

/-- Receiver 1's mismatched-decoding rate `μ₁ = E[U₁ T₁] - E[ln cosh T₁]` (in nats). -/
noncomputable def mu1 (F₁ : (Fin n → ℝ) → ℝ) (s₁ : ℝ) : ℝ :=
  expect (fun u₁ u₂ z =>
    bsign u₁ * (s₁ * F₁ (S.output h₁ h₂ u₁ u₂ z).1) -
      Real.log (Real.cosh (s₁ * F₁ (S.output h₁ h₂ u₁ u₂ z).1)))

/-- Receiver 2's mismatched-decoding rate `μ₂ = E[U₂ T₂] - E[ln cosh T₂]` (in nats). -/
noncomputable def mu2 (F₂ : (Fin n → ℝ) → ℝ) (s₂ : ℝ) : ℝ :=
  expect (fun u₁ u₂ z =>
    bsign u₂ * (s₂ * F₂ (S.output h₁ h₂ u₁ u₂ z).2) -
      Real.log (Real.cosh (s₂ * F₂ (S.output h₁ h₂ u₁ u₂ z).2)))

/-- Receiver 1's polynomial moment bound `B₁` (eq. (7)). -/
noncomputable def momentBound1 (F₁ : (Fin n → ℝ) → ℝ) (s₁ : ℝ) : ℝ :=
  s₁ * expect (fun u₁ u₂ z => bsign u₁ * F₁ (S.output h₁ h₂ u₁ u₂ z).1) -
    (s₁ ^ 2 / 2) * expect (fun u₁ u₂ z => F₁ (S.output h₁ h₂ u₁ u₂ z).1 ^ 2) +
    (s₁ ^ 4 / 12) * expect (fun u₁ u₂ z => F₁ (S.output h₁ h₂ u₁ u₂ z).1 ^ 4) -
    (s₁ ^ 6 / 45) * expect (fun u₁ u₂ z => F₁ (S.output h₁ h₂ u₁ u₂ z).1 ^ 6)

/-- Receiver 2's polynomial moment bound `B₂` (eq. (7)). -/
noncomputable def momentBound2 (F₂ : (Fin n → ℝ) → ℝ) (s₂ : ℝ) : ℝ :=
  s₂ * expect (fun u₁ u₂ z => bsign u₂ * F₂ (S.output h₁ h₂ u₁ u₂ z).2) -
    (s₂ ^ 2 / 2) * expect (fun u₁ u₂ z => F₂ (S.output h₁ h₂ u₁ u₂ z).2 ^ 2) +
    (s₂ ^ 4 / 12) * expect (fun u₁ u₂ z => F₂ (S.output h₁ h₂ u₁ u₂ z).2 ^ 4) -
    (s₂ ^ 6 / 45) * expect (fun u₁ u₂ z => F₂ (S.output h₁ h₂ u₁ u₂ z).2 ^ 6)

/-- Helper: if `f^6` is integrable on a probability space, then `|f|^p` for `p ∈ {1, 2, 4}`
    is integrable (`|x|^p ≤ 1 + x^6`). -/
lemma integrable_pow_of_sixth {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hm : Measurable f)
    (h6 : Integrable (fun x => f x ^ 6) μ) :
    Integrable f μ ∧ Integrable (fun x => f x ^ 2) μ ∧ Integrable (fun x => f x ^ 4) μ := by
  have hdom : Integrable (fun x => (1 : ℝ) + f x ^ 6) μ := (integrable_const 1).add h6
  have hle1 : ∀ x : ℝ, |x| ≤ 1 + x ^ 6 := by
    intro x
    by_cases hx : |x| ≤ 1
    · have : 0 ≤ x ^ 6 := by positivity
      linarith
    · push Not at hx
      have hsq : 1 ≤ |x| ^ 2 := by nlinarith
      have h6eq : |x| ^ 6 = x ^ 6 := by
        rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, sq_abs, ← pow_mul]
      have : |x| ≤ |x| ^ 6 := by nlinarith [sq_nonneg (|x| ^ 2 - 1), pow_nonneg (abs_nonneg x) 3]
      linarith
  have hle2 : ∀ x : ℝ, |x ^ 2| ≤ 1 + x ^ 6 := by
    intro x
    rw [abs_of_nonneg (sq_nonneg x)]
    by_cases hx : x ^ 2 ≤ 1
    · have : 0 ≤ x ^ 6 := by positivity
      linarith
    · push Not at hx
      have : x ^ 2 ≤ x ^ 6 := by nlinarith [sq_nonneg (x ^ 2 - 1)]
      linarith
  have hle4 : ∀ x : ℝ, |x ^ 4| ≤ 1 + x ^ 6 := by
    intro x
    rw [abs_of_nonneg (by positivity : 0 ≤ x ^ 4)]
    by_cases hx : x ^ 2 ≤ 1
    · have : x ^ 4 ≤ 1 := by nlinarith [sq_nonneg x]
      have : 0 ≤ x ^ 6 := by positivity
      linarith
    · push Not at hx
      have : x ^ 4 ≤ x ^ 6 := by nlinarith [sq_nonneg (x ^ 2)]
      linarith
  refine ⟨?_, ?_, ?_⟩
  · exact hdom.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hle1 (f x))
  · exact hdom.mono' (hm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hle2 (f x))
  · exact hdom.mono' (hm.pow_const 4).aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hle4 (f x))

/-- Per-`(u₁, u₂)` pointwise expectation inequality from Lemma 2. -/
lemma cond_mu_ge_momentBound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hm : Measurable f)
    (h6 : Integrable (fun x => f x ^ 6) μ) (u s : ℝ) (hu : |u| ≤ 1) :
    s * (∫ x, u * f x ∂μ) - (s ^ 2 / 2) * (∫ x, f x ^ 2 ∂μ) +
      (s ^ 4 / 12) * (∫ x, f x ^ 4 ∂μ) - (s ^ 6 / 45) * (∫ x, f x ^ 6 ∂μ) ≤
    ∫ x, (u * (s * f x) - Real.log (Real.cosh (s * f x))) ∂μ := by
  obtain ⟨h1, h2, h4⟩ := integrable_pow_of_sixth hm h6
  have hlhs_int : Integrable (fun x =>
      u * (s * f x) - ((s * f x) ^ 2 / 2 - (s * f x) ^ 4 / 12 + (s * f x) ^ 6 / 45)) μ := by
    have ha : Integrable (fun x => u * (s * f x)) μ := (h1.const_mul s).const_mul u
    have hb : Integrable (fun x => (s * f x) ^ 2 / 2) μ := by
      convert h2.const_mul (s ^ 2 / 2) using 1; funext x; ring
    have hc : Integrable (fun x => (s * f x) ^ 4 / 12) μ := by
      convert h4.const_mul (s ^ 4 / 12) using 1; funext x; ring
    have hd : Integrable (fun x => (s * f x) ^ 6 / 45) μ := by
      convert h6.const_mul (s ^ 6 / 45) using 1; funext x; ring
    exact ha.sub ((hb.sub hc).add hd)
  have hrhs_int : Integrable (fun x => u * (s * f x) - Real.log (Real.cosh (s * f x))) μ := by
    have hmeas : Measurable (fun x => u * (s * f x) - Real.log (Real.cosh (s * f x))) :=
      (hm.const_mul s |>.const_mul u).sub
        (Real.measurable_log.comp (Real.continuous_cosh.measurable.comp (hm.const_mul s)))
    have hdom : Integrable (fun x => 2 * |s| * |f x|) μ := h1.abs.const_mul (2 * |s|)
    exact hdom.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      calc |u * (s * f x) - Real.log (Real.cosh (s * f x))|
          ≤ 2 * |s * f x| := abs_mul_sub_log_cosh_le hu
        _ = 2 * |s| * |f x| := by rw [abs_mul]; ring)
  have hmono := integral_mono hlhs_int hrhs_int fun x => by
    have := log_cosh_le_poly (s * f x)
    linarith
  have heq : ∫ x, (u * (s * f x) -
        ((s * f x) ^ 2 / 2 - (s * f x) ^ 4 / 12 + (s * f x) ^ 6 / 45)) ∂μ =
      s * (∫ x, u * f x ∂μ) - (s ^ 2 / 2) * (∫ x, f x ^ 2 ∂μ) +
        (s ^ 4 / 12) * (∫ x, f x ^ 4 ∂μ) - (s ^ 6 / 45) * (∫ x, f x ^ 6 ∂μ) := by
    have ha : Integrable (fun x => s * (u * f x)) μ := (h1.const_mul u).const_mul s
    have hb : Integrable (fun x => (s ^ 2 / 2) * f x ^ 2) μ := h2.const_mul (s ^ 2 / 2)
    have hc : Integrable (fun x => (s ^ 4 / 12) * f x ^ 4) μ := h4.const_mul (s ^ 4 / 12)
    have hd : Integrable (fun x => (s ^ 6 / 45) * f x ^ 6) μ := h6.const_mul (s ^ 6 / 45)
    have hab : Integrable (fun x => s * (u * f x) - (s ^ 2 / 2) * f x ^ 2) μ := ha.sub hb
    have habc : Integrable (fun x => s * (u * f x) - (s ^ 2 / 2) * f x ^ 2 +
        (s ^ 4 / 12) * f x ^ 4) μ := hab.add hc
    have hfun : (fun x => u * (s * f x) -
        ((s * f x) ^ 2 / 2 - (s * f x) ^ 4 / 12 + (s * f x) ^ 6 / 45)) =
        (fun x => s * (u * f x) - (s ^ 2 / 2) * f x ^ 2 +
          (s ^ 4 / 12) * f x ^ 4 - (s ^ 6 / 45) * f x ^ 6) := by
      funext x; ring
    rw [hfun, integral_sub habc hd, integral_add hab hc, integral_sub ha hb]
    simp only [integral_const_mul]
  linarith

/-- **Corollary 1 (`cor:moment`), Receiver 1.**
    If `E[F₁(Y₁^n)^6] < ∞` for every `(u₁, u₂)`, then `B₁ ≤ μ₁`. -/
theorem momentBound1_le_mu1 {F₁ : (Fin n → ℝ) → ℝ} (hF₁ : Measurable F₁) (s₁ : ℝ)
    (h6 : ∀ u₁ u₂ : Bool,
      Integrable (fun z => F₁ (S.output h₁ h₂ u₁ u₂ z).1 ^ 6) (BcFeedbackCode.noise n)) :
    S.momentBound1 h₁ h₂ F₁ s₁ ≤ S.mu1 h₁ h₂ F₁ s₁ := by
  have := noise_isProb n
  unfold momentBound1 mu1 expect
  have hterm : ∀ u₁ u₂ : Bool,
      s₁ * (∫ z, bsign u₁ * F₁ (S.output h₁ h₂ u₁ u₂ z).1 ∂BcFeedbackCode.noise n) -
        (s₁ ^ 2 / 2) * (∫ z, F₁ (S.output h₁ h₂ u₁ u₂ z).1 ^ 2 ∂BcFeedbackCode.noise n) +
        (s₁ ^ 4 / 12) * (∫ z, F₁ (S.output h₁ h₂ u₁ u₂ z).1 ^ 4 ∂BcFeedbackCode.noise n) -
        (s₁ ^ 6 / 45) * (∫ z, F₁ (S.output h₁ h₂ u₁ u₂ z).1 ^ 6 ∂BcFeedbackCode.noise n) ≤
      ∫ z, (bsign u₁ * (s₁ * F₁ (S.output h₁ h₂ u₁ u₂ z).1) -
        Real.log (Real.cosh (s₁ * F₁ (S.output h₁ h₂ u₁ u₂ z).1))) ∂BcFeedbackCode.noise n := by
    intro u₁ u₂
    have hm : Measurable (fun z => F₁ (S.output h₁ h₂ u₁ u₂ z).1) :=
      hF₁.comp (measurable_fst.comp (S.measurable_output h₁ h₂ u₁ u₂))
    exact cond_mu_ge_momentBound hm (h6 u₁ u₂) (bsign u₁) s₁ (by rw [abs_bsign])
  have hsum : ∑ u₁ : Bool, ∑ u₂ : Bool,
      (s₁ * (∫ z, bsign u₁ * F₁ (S.output h₁ h₂ u₁ u₂ z).1 ∂BcFeedbackCode.noise n) -
        (s₁ ^ 2 / 2) * (∫ z, F₁ (S.output h₁ h₂ u₁ u₂ z).1 ^ 2 ∂BcFeedbackCode.noise n) +
        (s₁ ^ 4 / 12) * (∫ z, F₁ (S.output h₁ h₂ u₁ u₂ z).1 ^ 4 ∂BcFeedbackCode.noise n) -
        (s₁ ^ 6 / 45) * (∫ z, F₁ (S.output h₁ h₂ u₁ u₂ z).1 ^ 6 ∂BcFeedbackCode.noise n)) ≤
      ∑ u₁ : Bool, ∑ u₂ : Bool,
        ∫ z, (bsign u₁ * (s₁ * F₁ (S.output h₁ h₂ u₁ u₂ z).1) -
          Real.log (Real.cosh (s₁ * F₁ (S.output h₁ h₂ u₁ u₂ z).1))) ∂BcFeedbackCode.noise n :=
    Finset.sum_le_sum fun u₁ _ => Finset.sum_le_sum fun u₂ _ => hterm u₁ u₂
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  linarith

/-- **Corollary 1 (`cor:moment`), Receiver 2.**
    If `E[F₂(Y₂^n)^6] < ∞` for every `(u₁, u₂)`, then `B₂ ≤ μ₂`. -/
theorem momentBound2_le_mu2 {F₂ : (Fin n → ℝ) → ℝ} (hF₂ : Measurable F₂) (s₂ : ℝ)
    (h6 : ∀ u₁ u₂ : Bool,
      Integrable (fun z => F₂ (S.output h₁ h₂ u₁ u₂ z).2 ^ 6) (BcFeedbackCode.noise n)) :
    S.momentBound2 h₁ h₂ F₂ s₂ ≤ S.mu2 h₁ h₂ F₂ s₂ := by
  have := noise_isProb n
  unfold momentBound2 mu2 expect
  have hterm : ∀ u₁ u₂ : Bool,
      s₂ * (∫ z, bsign u₂ * F₂ (S.output h₁ h₂ u₁ u₂ z).2 ∂BcFeedbackCode.noise n) -
        (s₂ ^ 2 / 2) * (∫ z, F₂ (S.output h₁ h₂ u₁ u₂ z).2 ^ 2 ∂BcFeedbackCode.noise n) +
        (s₂ ^ 4 / 12) * (∫ z, F₂ (S.output h₁ h₂ u₁ u₂ z).2 ^ 4 ∂BcFeedbackCode.noise n) -
        (s₂ ^ 6 / 45) * (∫ z, F₂ (S.output h₁ h₂ u₁ u₂ z).2 ^ 6 ∂BcFeedbackCode.noise n) ≤
      ∫ z, (bsign u₂ * (s₂ * F₂ (S.output h₁ h₂ u₁ u₂ z).2) -
        Real.log (Real.cosh (s₂ * F₂ (S.output h₁ h₂ u₁ u₂ z).2))) ∂BcFeedbackCode.noise n := by
    intro u₁ u₂
    have hm : Measurable (fun z => F₂ (S.output h₁ h₂ u₁ u₂ z).2) :=
      hF₂.comp (measurable_snd.comp (S.measurable_output h₁ h₂ u₁ u₂))
    exact cond_mu_ge_momentBound hm (h6 u₁ u₂) (bsign u₂) s₂ (by rw [abs_bsign])
  have hsum : ∑ u₁ : Bool, ∑ u₂ : Bool,
      (s₂ * (∫ z, bsign u₂ * F₂ (S.output h₁ h₂ u₁ u₂ z).2 ∂BcFeedbackCode.noise n) -
        (s₂ ^ 2 / 2) * (∫ z, F₂ (S.output h₁ h₂ u₁ u₂ z).2 ^ 2 ∂BcFeedbackCode.noise n) +
        (s₂ ^ 4 / 12) * (∫ z, F₂ (S.output h₁ h₂ u₁ u₂ z).2 ^ 4 ∂BcFeedbackCode.noise n) -
        (s₂ ^ 6 / 45) * (∫ z, F₂ (S.output h₁ h₂ u₁ u₂ z).2 ^ 6 ∂BcFeedbackCode.noise n)) ≤
      ∑ u₁ : Bool, ∑ u₂ : Bool,
        ∫ z, (bsign u₂ * (s₂ * F₂ (S.output h₁ h₂ u₁ u₂ z).2) -
          Real.log (Real.cosh (s₂ * F₂ (S.output h₁ h₂ u₁ u₂ z).2))) ∂BcFeedbackCode.noise n :=
    Finset.sum_le_sum fun u₁ _ => Finset.sum_le_sum fun u₂ _ => hterm u₁ u₂
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  linarith

end BinaryFeedbackScheme

end InfoTheory.PaperProofs.GaussianBcNonlinearFeedbackSupport
