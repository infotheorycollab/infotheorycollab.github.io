import InfoTheory.Bridge.Coding
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.LowSnrAntipodalTrial

/-! Quantitative control of the optimizer's sign law near the uniform output. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open MeasureTheory ProbabilityTheory Real
open InfoTheory.Bridge (absCont_uniform klDivergence_uniform pinsker_inequality)
open InfoTheory.Known (shannonEntropy_eq_sum_negMulLog)

variable {n r : ℕ}

/-- The finite law induced by a Borel input to the Gaussian sign channel. -/
noncomputable def gaussianMimoOutputDist (H : Fin r → Fin n → ℝ)
    (μ : ProbabilityMeasure (Fin n → ℝ)) : ProbDist (Fin r → Bool) :=
  ⟨gaussianMimoOutputMass H μ, fun y => (gaussianMimoOutputMass_pos H μ y).le,
    gaussianMimoOutputMass_sum H μ⟩

theorem gaussianSignOutputDeficit_eq_kl (H : Fin r → Fin n → ℝ)
    (μ : ProbabilityMeasure (Fin n → ℝ)) : gaussianSignOutputDeficit H μ =
      log 2 * klDivergence (gaussianMimoOutputDist H μ) ProbDist.uniform := by
  rw [klDivergence_uniform, shannonEntropy_eq_sum_negMulLog, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, log2, log_pow]
  unfold gaussianSignOutputDeficit gaussianMimoOutputDist
  field_simp [(log_pos (by norm_num : (1 : ℝ) < 2)).ne'] <;> ring

/-- A single output mass is within the square-root Pinsker bound from its uniform value. -/
theorem gaussianMimoOutputMass_sub_uniform_sq_le (H : Fin r → Fin n → ℝ)
    (μ : ProbabilityMeasure (Fin n → ℝ)) (y : Fin r → Bool) :
    (gaussianMimoOutputMass H μ y - ((2 : ℝ) ^ r)⁻¹) ^ 2 ≤ 2 * gaussianSignOutputDeficit H μ := by
  let F := gaussianMimoOutputDist H μ
  let U : ProbDist (Fin r → Bool) := ProbDist.uniform
  have htv := pinsker_inequality F U (absCont_uniform F)
  have hsum (z : Fin r → Bool) : 0 ≤ |F.pmf z - U.pmf z| := abs_nonneg _
  have hy := Finset.single_le_sum (fun z _ => hsum z) (Finset.mem_univ y)
  have hmul : (∑ z, |F.pmf z - U.pmf z|) = 2 * tvDistance F U := by
    unfold tvDistance
    ring
  have hcoord := pow_le_pow_left₀ (hsum y) hy 2
  rw [hmul, sq_abs] at hcoord
  rw [gaussianSignOutputDeficit_eq_kl]
  change (F.pmf y - ((2 : ℝ) ^ r)⁻¹) ^ 2 ≤ 2 * (log 2 * klDivergence F U)
  have hU : U.pmf y = ((2 : ℝ) ^ r)⁻¹ := by
    simp [U, ProbDist.uniform, Fintype.card_fun]
  rw [← hU]
  nlinarith only [htv, hcoord]

theorem gaussianSignOutputDeficit_le_gap (H : Fin r → Fin n → ℝ)
    (μ : ProbabilityMeasure (Fin n → ℝ)) :
    gaussianSignOutputDeficit H μ ≤ (r : ℝ) * log 2 - gaussianMimoInformation H μ := by
  have hcond (x : Fin n → ℝ) : 0 ≤ conditionalSignEntropy H x := by
    rw [conditionalSignEntropy_eq_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    exact binEntropy_nonneg (cdf_nonneg _ _) (cdf_le_one _ _)
  have hnon := integral_nonneg (μ := μ.toMeasure) hcond
  unfold gaussianMimoInformation gaussianSignOutputDeficit
  linarith only [hnon]

/-- The divergence entering the KKT condition is the conditional entropy deficit minus the
expected log ratio of the optimal output to uniform signs. -/
theorem gaussianMimoConditionalKl_eq_uniform_cross (H : Fin r → Fin n → ℝ)
    (μ : ProbabilityMeasure (Fin n → ℝ)) (x : Fin n → ℝ) :
    gaussianMimoConditionalKl H μ x = (r : ℝ) * log 2 - conditionalSignEntropy H x -
      ∑ y, gaussianMimoMass H x y * log (gaussianMimoOutputMass H μ y * (2 : ℝ) ^ r) := by
  let p := gaussianMimoMass H x
  let q := gaussianMimoOutputMass H μ
  have hr : (2 : ℝ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
  have he (y : Fin r → Bool) : p y * log (p y / q y) = -negMulLog (p y) -
      p y * log (q y * (2 : ℝ) ^ r) + p y * ((r : ℝ) * log 2) := by
    have hp := (gaussianMimoMass_pos H x y).ne'
    have hq := (gaussianMimoOutputMass_pos H μ y).ne'
    rw [log_div hp hq, log_mul hq hr, log_pow, negMulLog]
    ring
  change (∑ y, p y * log (p y / q y)) = (r : ℝ) * log 2 - conditionalSignEntropy H x -
    ∑ y, p y * log (q y * (2 : ℝ) ^ r)
  simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, ← Finset.sum_mul]
  rw [show (∑ y, p y) = 1 from gaussianMimoMass_sum H x, one_mul]
  unfold conditionalSignEntropy
  ring

/-- Small output entropy deficit bounds every output log ratio to uniform signs. -/
theorem gaussianMimoOutput_log_small_of_deficit (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ (H : Fin r → Fin n → ℝ) (μ : ProbabilityMeasure (Fin n → ℝ)),
      gaussianSignOutputDeficit H μ ≤ η →
      ∀ y, |log (gaussianMimoOutputMass H μ y * (2 : ℝ) ^ r)| < ε := by
  let S := (2 : ℝ) ^ r
  let u := S⁻¹
  have hS : S ≠ 0 := pow_ne_zero r (by norm_num)
  have hu : u * S = 1 := inv_mul_cancel₀ hS
  have hc₀ : Continuous (fun z : ℝ => z * S) := by fun_prop
  have hc : ContinuousAt (fun z : ℝ => log (z * S)) u :=
    hc₀.continuousAt.log (by change u * S ≠ 0; rw [hu]; exact one_ne_zero)
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hc ε hε
  refine ⟨δ ^ 2 / 4, by positivity, ?_⟩
  intro H μ hμ y
  let p := gaussianMimoOutputMass H μ y
  have hsq : (p - u) ^ 2 ≤ 2 * (δ ^ 2 / 4) :=
    (gaussianMimoOutputMass_sub_uniform_sq_le H μ y).trans
      (mul_le_mul_of_nonneg_left hμ (by norm_num))
  have hdist : dist p u < δ := by
    rw [Real.dist_eq]
    by_contra! h
    have hc' := pow_le_pow_left₀ hδ.le h 2
    rw [sq_abs] at hc'
    linarith only [hc', hsq, sq_pos_of_ne_zero hδ.ne']
  have h := hd hdist
  change dist (log (p * S)) (log (u * S)) < ε at h
  rw [hu, log_one, Real.dist_eq, sub_zero] at h
  exact h

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``gaussianSignOutputDeficit_eq_kl, ``gaussianMimoOutputMass_sub_uniform_sq_le,
      ``gaussianSignOutputDeficit_le_gap, ``gaussianMimoConditionalKl_eq_uniform_cross,
      ``gaussianMimoOutput_log_small_of_deficit] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
