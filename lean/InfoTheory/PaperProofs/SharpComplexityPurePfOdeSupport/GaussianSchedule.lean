module
public import InfoTheory.PaperProofs.SharpComplexityPurePfOdeSupport.GaussianCancellation
public import InfoTheory.PaperProofs.SharpComplexityPurePfOdeSupport.GaussianFirstOrder
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.SharpComplexityPurePfOde

open Real ProbabilityTheory MeasureTheory
open scoped BigOperators NNReal

/-- OU-smoothed scalar variance and mean for the initial law `N(μ, initialVariance)`. -/
def gaussianVariance (initialVariance t : ℝ) : ℝ := 1 + signal t ^ 2 * (initialVariance - 1)

def gaussianMean (μ t : ℝ) : ℝ := signal t * μ

def timeOffset (τ t : ℝ) : ℝ := exp (2 * (t - τ)) - 1

def gaussianDrift (initialVariance t x : ℝ) : ℝ := x + score (gaussianVariance initialVariance t) 0 x

theorem gaussianVariance_pos {initialVariance t : ℝ} (hinitialVariance : 0 ≤ initialVariance) (ht : 0 < t) :
    0 < gaussianVariance initialVariance t := by
  have h : signal t < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  have hnonneg := signal_pos t
  unfold gaussianVariance
  have hs : signal t ^ 2 < 1 := by nlinarith
  nlinarith only [hs, mul_nonneg (sq_nonneg (signal t)) hinitialVariance]

/-- Independent Gaussian inputs produce the claimed OU-smoothed mean and
variance, including an initial point mass. -/
theorem gaussianOU_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X G : Ω → ℝ} {μ : ℝ} {initialVariance : ℝ≥0} {t : ℝ} (ht : 0 < t)
    (hX : HasLaw X (gaussianReal μ initialVariance) P) (hG : HasLaw G (gaussianReal 0 1) P)
    (hIndep : IndepFun X G P) :
    P.map (fun ω => signal t * X ω + noise t * G ω) =
      gaussianReal (gaussianMean μ t)
        (NNReal.mk (gaussianVariance (initialVariance : ℝ) t)
          (gaussianVariance_pos initialVariance.coe_nonneg ht).le) := by
  have hh := hIndep.comp (φ := fun y : ℝ => signal t * y)
    (ψ := fun y : ℝ => noise t * y) (by fun_prop) (by fun_prop)
  have hsum := gaussianReal_add_gaussianReal_of_indepFun hh
    (gaussianReal_const_mul hX (signal t)) (gaussianReal_const_mul hG (noise t))
  change P.map (fun ω => signal t * X ω + noise t * G ω) = _ at hsum
  rw [hsum, mul_zero, add_zero, mul_one]
  congr 1
  apply NNReal.eq
  change signal t ^ 2 * (initialVariance : ℝ) + noise t ^ 2 =
    gaussianVariance (initialVariance : ℝ) t
  have hs : signal t ^ 2 ≤ 1 := pow_le_one₀ (signal_pos t).le (signal_le_one ht.le)
  rw [noise, sq_sqrt (sub_nonneg.mpr hs)]
  unfold gaussianVariance
  ring

theorem gaussianScore_eq_deriv_log {m x : ℝ} {v : ℝ≥0} (hv : v ≠ 0) :
    deriv (fun y => log (gaussianPDFReal m v y)) x = score (v : ℝ) m x := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.mpr hv
  let c := (√(2 * π * (v : ℝ)))⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have heq : (fun y => log (gaussianPDFReal m v y)) =
      (fun y => log c - (y - m) ^ 2 / (2 * v)) := by
    funext y
    rw [gaussianPDFReal, log_mul hc.ne' (exp_pos _).ne', log_exp]
    ring
  rw [heq]
  have h := (hasDerivAt_const x (log c)).sub
    ((((hasDerivAt_id x).sub_const m).pow 2).div_const (2 * v : ℝ))
  have h' : HasDerivAt (fun y => log c - (y - m) ^ 2 / (2 * v))
      (score (v : ℝ) m x) x := by
    convert h using 1
    · rfl
    · unfold score
      norm_num
      field_simp [hv'.ne']
      ring
  exact h'.deriv

theorem gaussianVariance_time_step (initialVariance t u : ℝ) :
    gaussianVariance initialVariance u =
      exp (2 * (t - u)) * gaussianVariance initialVariance t - (exp (2 * (t - u)) - 1) := by
  have h : exp (2 * (t - u)) * signal t ^ 2 = signal u ^ 2 := by
    unfold signal
    rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
    congr 1
    push_cast
    ring
  unfold gaussianVariance
  linear_combination -(initialVariance - 1) * h

theorem gaussianDrift_at_timeOffset {initialVariance τ t : ℝ} (hinitialVariance : 0 ≤ initialVariance) (ht : 0 < t) (x : ℝ) :
    gaussianDrift initialVariance t x = drift (gaussianVariance initialVariance τ) (timeOffset τ t) x := by
  have hv := gaussianVariance_pos hinitialVariance ht
  have h := gaussianVariance_time_step initialVariance t τ
  have hden : gaussianVariance initialVariance τ + timeOffset τ t =
      exp (2 * (t - τ)) * gaussianVariance initialVariance t := by unfold timeOffset; linarith
  have hnum : gaussianVariance initialVariance τ - 1 = exp (2 * (t - τ)) * (gaussianVariance initialVariance t - 1) := by
    rw [h]
    ring
  unfold gaussianDrift score drift
  rw [hden, hnum]
  field_simp [hv.ne', (exp_pos _).ne']
  ring

theorem timeOffset_nonneg {τ t : ℝ} (h : τ ≤ t) : 0 ≤ timeOffset τ t := by
  unfold timeOffset
  have h' := exp_le_exp.mpr (show (0 : ℝ) ≤ 2 * (t - τ) by linarith)
  simpa using sub_nonneg.mpr (show 1 ≤ exp (2 * (t - τ)) by simpa using h')

theorem timeOffset_strictMono (τ : ℝ) : StrictMono (timeOffset τ) := by
  intro x y h
  unfold timeOffset
  exact sub_lt_sub_right (exp_lt_exp.mpr (by linarith)) 1

theorem jump_timeOffset (τ t s : ℝ) :
    jump (timeOffset τ t) (timeOffset τ s) = exp (2 * (t - s)) - 1 := by
  unfold jump timeOffset
  have h : exp (2 * (t - τ)) = exp (2 * (t - s)) * exp (2 * (s - τ)) := by
    rw [← exp_add]
    congr 1
    ring
  rw [show 1 + (exp (2 * (s - τ)) - 1) = exp (2 * (s - τ)) by ring, h]
  field_simp [(exp_pos (2 * (s - τ))).ne']
  ring

theorem gadget_eval_time_in_first_step {δ t : ℝ} (hδ : 0 < δ) :
    t + δ ∈ Set.Ioo t (t + (exp (2 * δ) - 1)) := by
  have h := add_one_le_exp (2 * δ)
  exact ⟨by linarith, by linarith⟩

/-- The three-step gadget (Theorem 6(3)(ii)) in the actual OU time variables,
with strictly positive smoothed variances and the prescribed step lengths. -/
theorem gaussianDistinctTimeGadget
    {initialVariance τ t₁ t₂ δ : ℝ} (hinitialVariance : 0 ≤ initialVariance) (hτ : 0 < τ)
    (h₂ : τ ≤ t₂) (h₁ : t₂ < t₁) (hδ : 0 < δ) (x W h₂step : ℝ) :
    let b := exp (2 * δ) - 1
    let c := exp (2 * (t₁ + δ - t₂)) - 1
    let h := t₁ - t₂
    let a := beta b c h
    let v₀ := gaussianDrift initialVariance (t₁ + δ) x
    let x₁ := x + b * v₀
    let v₁ := gaussianDrift initialVariance t₁ x₁
    let x₂ := x₁ + (h-a) * v₀ + a * v₁
    let v₂ := gaussianDrift initialVariance t₂ x₂
    0 < b ∧ b < c ∧ (h-a)+a = h ∧ h₂step+W*((c-b)-c+b) = h₂step ∧
      x₂ + h₂step*v₂ + W*((c-b)*v₀-c*v₁+b*v₂) = x₂+h₂step*v₂ := by
  have ht₂ := hτ.trans_le h₂
  have ht₁ := ht₂.trans h₁
  have htd : 0 < t₁ + δ := by linarith
  have hr := timeOffset_strictMono τ (show t₁ < t₁ + δ by linarith)
  have hs := timeOffset_strictMono τ h₁
  have hz : 0 < gaussianVariance initialVariance τ + timeOffset τ t₂ :=
    add_pos_of_pos_of_nonneg (gaussianVariance_pos hinitialVariance hτ) (timeOffset_nonneg h₂)
  have h := distinct_times hr hs (timeOffset_nonneg h₂) hz x (t₁ - t₂) W h₂step
  simp only [jump_timeOffset, show t₁ + δ - t₁ = δ by ring] at h
  dsimp only
  simp only [gaussianDrift_at_timeOffset (τ := τ) hinitialVariance ht₂,
    gaussianDrift_at_timeOffset (τ := τ) hinitialVariance ht₁,
    gaussianDrift_at_timeOffset (τ := τ) hinitialVariance htd]
  exact h

/-- The score discrepancy of the mismatched-propagator pair is exactly a
spatially constant vector, displayed here in a covariance eigencoordinate. -/
theorem gaussianMismatchedScore
    {initialVariance t u : ℝ} (hinitialVariance : 0 ≤ initialVariance) (ht : 0 < t) (hu : 0 < u) (μ x : ℝ) :
    let ρ := exp (2 * (t - u))
    let S := score (gaussianVariance initialVariance t) (gaussianMean μ t)
    let U := score (gaussianVariance initialVariance u) (gaussianMean μ u)
    U (ρ * x + (ρ - 1) * S x) - S x =
      (gaussianMean μ u - ρ * gaussianMean μ t) / gaussianVariance initialVariance u := by
  exact score_shift _ _ _ _ _ _ (gaussianVariance_pos hinitialVariance ht).ne'
    (gaussianVariance_pos hinitialVariance hu).ne' (gaussianVariance_time_step initialVariance t u)


/-- An isotropic Gaussian with variance `v` in each coordinate. -/
def isotropicGaussian (d : ℕ) (v : ℝ≥0) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ : Fin d => gaussianReal 0 v)

theorem isotropicGaussian_map_mul (d : ℕ) (v : ℝ≥0) (c : ℝ) :
    (isotropicGaussian d v).map (fun x i => c * x i) =
      isotropicGaussian d (NNReal.mk (c ^ 2) (sq_nonneg c) * v) := by
  have hp : (gaussianReal (0 : ℝ) v).map (fun y => c * y) =
      gaussianReal 0 (NNReal.mk (c ^ 2) (sq_nonneg c) * v) := by
    simpa using (gaussianReal_map_const_mul (μ := 0) (v := v) c)
  letI (_i : Fin d) : IsProbabilityMeasure ((gaussianReal (0 : ℝ) v).map (fun y => c * y)) := by
    rw [hp]
    infer_instance
  unfold isotropicGaussian
  rw [Measure.pi_map_pi (f := fun _ : Fin d => fun y : ℝ => c * y)
    (fun _ => (by fun_prop : Measurable (fun y : ℝ => c * y)).aemeasurable)]
  simp_rw [hp]

def stationaryIterate (step : ℝ → ℝ → ℝ → ℝ) (t : ℕ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => x
  | j + 1 => step (t j) (t (j + 1)) (stationaryIterate step t x j)

theorem stationaryIterate_eq_product (step : ℝ → ℝ → ℝ → ℝ) (t : ℕ → ℝ)
    (x : ℝ) (m : ℕ) (hStep : ∀ j < m, ∀ y,
      step (t j) (t (j + 1)) y = cos (angleIncrement t j) * y) :
    stationaryIterate step t x m = (∏ j : Fin m, cos (angleIncrement t j)) * x := by
  induction m with
  | zero => simp [stationaryIterate]
  | succ m ih =>
    rw [stationaryIterate, hStep m (Nat.lt_succ_self _),
      ih (fun j hj => hStep j (Nat.lt_succ_of_lt hj)), Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    ring

/-- On the stationary target, the two first-order predictor forms have exactly
the variance obtained by squaring the product of all stepwise angle factors. -/
theorem stationary_output_law (d m : ℕ) (t : ℕ → ℝ)
    (hgrid : ∀ j < m, 0 < t (j + 1) ∧ t (j + 1) < t j) (noisePrediction : Bool) :
    let step := if noisePrediction then stationaryNoiseStep else stationaryDataStep
    let R := ∏ j : Fin m, cos (angleIncrement t j)
    (isotropicGaussian d 1).map (fun x i => stationaryIterate step t (x i) m) =
      isotropicGaussian d (NNReal.mk (R ^ 2) (sq_nonneg R)) := by
  dsimp only
  let step := if noisePrediction then stationaryNoiseStep else stationaryDataStep
  have he (x : ℝ) : stationaryIterate step t x m =
      (∏ j : Fin m, cos (angleIncrement t j)) * x := by
    apply stationaryIterate_eq_product
    intro j hj y
    obtain ⟨hpos, hts⟩ := hgrid j hj
    obtain ⟨hn, hd⟩ := stationaryStep_eq_cos (hpos.trans hts) hpos.le y
    cases noisePrediction
    · simpa [step, angleIncrement] using hd
    · simpa [step, angleIncrement] using hn
  change (isotropicGaussian d 1).map (fun x i => stationaryIterate step t (x i) m) = _
  simp_rw [he]
  rw [isotropicGaussian_map_mul, mul_one]

end InfoTheory.PaperProofs.SharpComplexityPurePfOde
