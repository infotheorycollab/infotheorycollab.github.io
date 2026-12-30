import InfoTheory.Bridge.ChannelCoding
import Mathlib.Analysis.InnerProductSpace.PiL2
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.GaussianRankOneMaxima

/-! The strict pointwise quadratic bound for the Gaussian sign channel in arbitrary dimensions. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open MeasureTheory Real Set
open InfoTheory.Bridge (piProdDist shannonEntropy_piProdDist shannonEntropy_le_log2_card)
open InfoTheory.Known (shannonEntropy_eq_sum_negMulLog)

variable {n r : ℕ}

private noncomputable def gaussianBitLaw (t : ℝ) : ProbDist Bool where
  pmf b := gaussianPlus (if b then t else -t)
  nonneg b := by
    rw [gaussianPlus_eq_normalCdf]
    exact (InfoTheory.PaperProofs.OpticalIntensityPeakPlateau.normalCdf_pos _).le
  sum_one := by simp [gaussianPlus_neg]

/-- Conditional sign entropy is the sum of the scalar conditional entropies in nats. -/
theorem conditionalSignEntropy_eq_sum (H : Fin r → Fin n → ℝ) (x : Fin n → ℝ) :
    conditionalSignEntropy H x = ∑ i, binEntropy (gaussianPlus (rowReadout (H i) x)) := by
  let Q := fun i : Fin r => gaussianBitLaw (rowReadout (H i) x)
  have hlog : log 2 ≠ 0 := (log_pos one_lt_two).ne'
  have h := congrArg (fun a : ℝ => a * log 2) (shannonEntropy_piProdDist r Q)
  simp only [shannonEntropy_eq_sum_negMulLog, Finset.sum_mul, div_mul_cancel₀ _ hlog] at h
  change (∑ y, negMulLog ((piProdDist Q).pmf y)) = _
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp only [Q, gaussianBitLaw, Bool.false_eq_true, ↓reduceIte, gaussianPlus_neg,
    negMulLog, binEntropy, log_inv]
  ring

/-- Divergence of the conditional sign word from the uniform law. -/
noncomputable def gaussianSignAmplitude (H : Fin r → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, gaussianDivergence (rowReadout (H i) x)

theorem gaussianSignAmplitude_eq_entropy_deficit (H : Fin r → Fin n → ℝ) (x : Fin n → ℝ) :
    gaussianSignAmplitude H x = (r : ℝ) * log 2 - conditionalSignEntropy H x := by
  simp only [gaussianSignAmplitude, gaussianDivergence, gaussianPlus_neg, binEntropy_one_sub,
    conditionalSignEntropy_eq_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

private theorem scalarDivergence_at_zero : gaussianDivergence 0 = 0 := by
  have hz := gaussianPlus_neg 0
  rw [neg_zero] at hz
  rw [gaussianDivergence, neg_zero, show gaussianPlus 0 = (2 : ℝ)⁻¹ by linarith,
    binEntropy_two_inv, sub_self]

/-- Strict pointwise quadratic domination for each nonzero input, including the nullspace. -/
theorem gaussianSignAmplitude_lt_quadratic (H : Fin r → Fin n → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hH : ∀ x, (∑ i, rowReadout (H i) x ^ 2) ≤ π * ρ * inputPower x)
    {x : Fin n → ℝ} (hx : x ≠ 0) : gaussianSignAmplitude H x < ρ * inputPower x := by
  have hle (i : Fin r) : gaussianDivergence (rowReadout (H i) x) ≤ rowReadout (H i) x ^ 2 / π := by
    by_cases hi : rowReadout (H i) x = 0
    · simp [hi, scalarDivergence_at_zero]
    · exact (gaussianDivergence_lt_sq_div_pi hi).le
  by_cases h : ∃ i, rowReadout (H i) x ≠ 0
  · obtain ⟨i, hi⟩ := h
    calc
      gaussianSignAmplitude H x < ∑ j, rowReadout (H j) x ^ 2 / π :=
        Finset.sum_lt_sum (fun j _ => hle j)
          ⟨i, Finset.mem_univ i, gaussianDivergence_lt_sq_div_pi hi⟩
      _ ≤ ρ * inputPower x := by
        rw [← Finset.sum_div, div_le_iff₀ pi_pos]
        convert hH x using 1
        ring
  · push Not at h
    simp only [gaussianSignAmplitude, h, scalarDivergence_at_zero, Finset.sum_const_zero]
    exact mul_pos hρ (inputPower_pos_of_nonzero hx)

/-- The strict domination has a uniform positive gap on every bounded power annulus. -/
theorem gaussianSignAmplitude_uniform_gap (H : Fin r → Fin n → ℝ) {ρ ε B : ℝ}
    (hρ : 0 < ρ) (hε : 0 < ε)
    (hH : ∀ x, (∑ i, rowReadout (H i) x ^ 2) ≤ π * ρ * inputPower x) :
    ∃ d > 0, ∀ x, ε ≤ inputPower x → inputPower x ≤ B →
      gaussianSignAmplitude H x + d ≤ ρ * inputPower x := by
  let S := {x : Fin n → ℝ | inputPower x ≤ B} ∩ {x | ε ≤ inputPower x}
  let gap := fun x => ρ * inputPower x - gaussianSignAmplitude H x
  have hPower : Continuous (inputPower (n := n)) := by unfold inputPower; fun_prop
  have hGap : Continuous gap := by
    simp only [gap, gaussianSignAmplitude_eq_entropy_deficit]
    exact (continuous_const.mul hPower).sub (continuous_const.sub (continuous_conditionalSignEntropy H))
  have hS : IsCompact S := (isCompact_power_sublevel B).inter_right (isClosed_le continuous_const hPower)
  by_cases hn : S.Nonempty
  · obtain ⟨x, hx, hm⟩ := hS.exists_isMinOn hn hGap.continuousOn
    have hx₀ : x ≠ 0 := by
      intro he
      have hl : ε ≤ inputPower x := hx.2
      rw [he, show inputPower (0 : Fin n → ℝ) = 0 by simp [inputPower]] at hl
      exact hε.not_ge hl
    have hpos : 0 < gap x := sub_pos.mpr (gaussianSignAmplitude_lt_quadratic H hρ hH hx₀)
    refine ⟨gap x, hpos, ?_⟩
    intro y hy₀ hy₁
    have hy : y ∈ S := ⟨hy₁, hy₀⟩
    have h := hm hy
    change gap x ≤ ρ * inputPower y - gaussianSignAmplitude H y at h
    linarith only [h]
  · exact ⟨1, one_pos, fun x hx₀ hx₁ => (hn ⟨x, hx₁, hx₀⟩).elim⟩

/-- Uniform signs maximize the output entropy among all output laws. -/
theorem gaussianMimoOutputEntropy_le_uniform (H : Fin r → Fin n → ℝ)
    (μ : ProbabilityMeasure (Fin n → ℝ)) :
    (∑ y, negMulLog (gaussianMimoOutputMass H μ y)) ≤ (r : ℝ) * log 2 := by
  let Q : ProbDist (Fin r → Bool) :=
    ⟨gaussianMimoOutputMass H μ, fun y => (gaussianMimoOutputMass_pos H μ y).le,
      gaussianMimoOutputMass_sum H μ⟩
  have hlog : 0 < log 2 := log_pos one_lt_two
  have hQ := shannonEntropy_le_log2_card Q
  rw [shannonEntropy_eq_sum_negMulLog, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, log2, log_pow] at hQ
  exact (div_le_div_iff_of_pos_right hlog).mp hQ

/-- The first-order upper bound holds over all Borel input laws with the average power budget. -/
theorem gaussianMimoCapacity_le_quadratic (H : Fin r → Fin n → ℝ) {ρ P : ℝ}
    (hρ : 0 < ρ) (hP : 0 ≤ P)
    (hH : ∀ x, (∑ i, rowReadout (H i) x ^ 2) ≤ π * ρ * inputPower x) :
    gaussianMimoCapacity H P ≤ ρ * P := by
  obtain ⟨μ, hμ, hC⟩ := gaussianMimoCapacity_attained H hP
  obtain ⟨hint, hpow⟩ := (powerFeasible_iff hP μ).mp hμ
  have hout := gaussianMimoOutputEntropy_le_uniform H μ
  have hpoint (x : Fin n → ℝ) : (r : ℝ) * log 2 - conditionalSignEntropy H x ≤ ρ * inputPower x := by
    rw [← gaussianSignAmplitude_eq_entropy_deficit]
    by_cases hx : x = 0
    · simp [hx, gaussianSignAmplitude, rowReadout, inputPower, scalarDivergence_at_zero]
    · exact (gaussianSignAmplitude_lt_quadratic H hρ hH hx).le
  have hi := integral_mono ((integrable_const _).sub (conditionalSignEntropy_integrable H μ))
    (hint.const_mul ρ) hpoint
  simp only [Pi.sub_apply] at hi
  rw [integral_sub (integrable_const _) (conditionalSignEntropy_integrable H μ),
    integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, integral_const_mul] at hi
  rw [← hC, gaussianMimoInformation]
  linarith only [hi, hout, mul_le_mul_of_nonneg_left hpow hρ.le]

/-- The channel matrix as an operator between the Euclidean transmit and receive spaces. -/
noncomputable def gaussianReadoutOperator (H : Fin r → Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  (Matrix.toEuclideanLin H).toContinuousLinearMap

/-- The capacity upper bound has slope equal to the squared largest singular value divided by π. -/
theorem gaussianMimoCapacity_le_readout_norm (H : Fin r → Fin n → ℝ)
    (hH : 0 < ‖gaussianReadoutOperator H‖) {P : ℝ} (hP : 0 ≤ P) :
    gaussianMimoCapacity H P ≤ ‖gaussianReadoutOperator H‖ ^ 2 / π * P := by
  refine gaussianMimoCapacity_le_quadratic H (div_pos (sq_pos_of_pos hH) pi_pos) hP ?_
  intro x
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  let L := gaussianReadoutOperator H
  have hnorm : ‖L u‖ ≤ ‖L‖ * ‖u‖ := L.le_opNorm u
  have hsq := (sq_le_sq₀ (norm_nonneg (L u)) (mul_nonneg (norm_nonneg L) (norm_nonneg u))).mpr hnorm
  rw [EuclideanSpace.real_norm_sq_eq (L u), mul_pow, EuclideanSpace.real_norm_sq_eq u] at hsq
  change (∑ i, rowReadout (H i) x ^ 2) ≤ ‖L‖ ^ 2 * inputPower x at hsq
  rw [show π * (‖L‖ ^ 2 / π) = ‖L‖ ^ 2 by field_simp [pi_ne_zero]]
  exact hsq

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``conditionalSignEntropy_eq_sum, ``gaussianSignAmplitude_eq_entropy_deficit,
      ``gaussianSignAmplitude_lt_quadratic, ``gaussianSignAmplitude_uniform_gap,
      ``gaussianMimoOutputEntropy_le_uniform, ``gaussianMimoCapacity_le_quadratic,
      ``gaussianMimoCapacity_le_readout_norm] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
