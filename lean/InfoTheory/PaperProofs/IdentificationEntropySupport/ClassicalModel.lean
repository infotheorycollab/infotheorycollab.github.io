import InfoTheory.PaperProofs.IdentificationEntropySupport.Packing
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Classical Channel Model, Hellinger Distance, and Identification Codes

Defines the classical Hellinger affinity `A(p, q) = ∫ √(dp/dm · dq/dm) dm` (independent of
dominating measure), squared distance `h(p, q)² = 2 - 2 A(p, q)`, triangle inequality,
product multiplicativity on `Measure.pi`, and deterministic identification codes (with both
general measurable binary effects `0 ≤ Q_i ≤ 1` and ordinary measurable sets `A_i`).
-/

open scoped BigOperators ENNReal
open MeasureTheory

namespace InfoTheory.PaperProofs.IdentificationEntropy

section ClassicalAffinity

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Mean of two measures `(1/2) μ + (1/2) ν`. -/
noncomputable def halfMean (μ ν : Measure Ω) : Measure Ω :=
  (1 / 2 : ℝ≥0∞) • μ + (1 / 2 : ℝ≥0∞) • ν

instance halfMean_isProbabilityMeasure (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (halfMean μ ν) := by
  constructor
  simp only [halfMean, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]

lemma absolutelyContinuous_halfMean_left (μ ν : Measure Ω) :
    μ ≪ halfMean μ ν := by
  intro s hs
  simp only [halfMean, Measure.add_apply, Measure.smul_apply, smul_eq_mul] at hs
  have h1 : (1 / 2 : ℝ≥0∞) * μ s = 0 := (add_eq_zero.mp hs).1
  rcases mul_eq_zero.mp h1 with h | h
  · exact absurd h (by norm_num)
  · exact h

lemma absolutelyContinuous_halfMean_right (μ ν : Measure Ω) :
    ν ≪ halfMean μ ν := by
  intro s hs
  simp only [halfMean, Measure.add_apply, Measure.smul_apply, smul_eq_mul] at hs
  have h2 : (1 / 2 : ℝ≥0∞) * ν s = 0 := (add_eq_zero.mp hs).2
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd h (by norm_num)
  · exact h

/-- Classical Hellinger affinity `A(μ, ν) = ∫ √(dμ/dm · dν/dm) dm` with `m = (μ + ν) / 2`. -/
noncomputable def classicalAffinity (μ ν : Measure Ω) : ℝ :=
  ∫ ω, Real.sqrt ((μ.rnDeriv (halfMean μ ν) ω).toReal *
    (ν.rnDeriv (halfMean μ ν) ω).toReal) ∂(halfMean μ ν)

/-- Squared classical Hellinger distance `h(μ, ν)² = 2 - 2 A(μ, ν)`. -/
noncomputable def classicalHellingerSq (μ ν : Measure Ω) : ℝ :=
  2 - 2 * classicalAffinity μ ν

/-- Classical Hellinger distance `h(μ, ν) = √(2 - 2 A(μ, ν))`. -/
noncomputable def classicalHellinger (μ ν : Measure Ω) : ℝ :=
  Real.sqrt (classicalHellingerSq μ ν)

lemma integrable_toReal_rnDeriv_prob (μ η : Measure Ω) [IsProbabilityMeasure μ] [SigmaFinite η] :
    Integrable (fun ω => (μ.rnDeriv η ω).toReal) η :=
  integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top μ Set.univ))

/-- Integrability of `√((dμ/dη).toReal * (dν/dη).toReal)` for probability measures dominated by `η`. -/
lemma integrable_sqrt_rnDeriv_mul (μ ν η : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [SigmaFinite η] :
    Integrable (fun ω => Real.sqrt ((μ.rnDeriv η ω).toReal * (ν.rnDeriv η ω).toReal)) η := by
  have hf : Integrable (fun ω => (μ.rnDeriv η ω).toReal) η := integrable_toReal_rnDeriv_prob μ η
  have hg : Integrable (fun ω => (ν.rnDeriv η ω).toReal) η := integrable_toReal_rnDeriv_prob ν η
  have hmeas : Measurable (fun ω => Real.sqrt ((μ.rnDeriv η ω).toReal * (ν.rnDeriv η ω).toReal)) :=
    ((Measure.measurable_rnDeriv μ η).ennreal_toReal.mul
      (Measure.measurable_rnDeriv ν η).ennreal_toReal).sqrt
  refine (hf.add hg).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h1 : 0 ≤ (μ.rnDeriv η ω).toReal := ENNReal.toReal_nonneg
  have h2 : 0 ≤ (ν.rnDeriv η ω).toReal := ENNReal.toReal_nonneg
  have hsq : Real.sqrt ((μ.rnDeriv η ω).toReal * (ν.rnDeriv η ω).toReal) ^ 2 ≤
      ((μ.rnDeriv η ω).toReal + (ν.rnDeriv η ω).toReal) ^ 2 := by
    rw [Real.sq_sqrt (mul_nonneg h1 h2)]
    nlinarith [sq_nonneg ((μ.rnDeriv η ω).toReal - (ν.rnDeriv η ω).toReal)]
  have hnn : 0 ≤ (μ.rnDeriv η ω).toReal + (ν.rnDeriv η ω).toReal := add_nonneg h1 h2
  change Real.sqrt ((μ.rnDeriv η ω).toReal * (ν.rnDeriv η ω).toReal) ≤
    (μ.rnDeriv η ω).toReal + (ν.rnDeriv η ω).toReal
  nlinarith [hsq, hnn, Real.sqrt_nonneg ((μ.rnDeriv η ω).toReal * (ν.rnDeriv η ω).toReal)]

/-- Independence of the classical Hellinger affinity from the dominating σ-finite measure `η`. -/
lemma classicalAffinity_eq_of_dominating (μ ν η : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [SigmaFinite η]
    (hμ : μ ≪ η) (hν : ν ≪ η) :
    classicalAffinity μ ν =
      ∫ ω, Real.sqrt ((μ.rnDeriv η ω).toReal * (ν.rnDeriv η ω).toReal) ∂η := by
  set m := halfMean μ ν
  have hm_ac : m ≪ η := by
    intro s hs
    simp only [m, halfMean, Measure.add_apply, Measure.smul_apply, smul_eq_mul, hμ hs, hν hs,
      mul_zero, add_zero]
  have hchain_μ : (fun ω => μ.rnDeriv m ω * m.rnDeriv η ω) =ᵐ[η] μ.rnDeriv η :=
    Measure.rnDeriv_mul_rnDeriv (absolutelyContinuous_halfMean_left μ ν)
  have hchain_ν : (fun ω => ν.rnDeriv m ω * m.rnDeriv η ω) =ᵐ[η] ν.rnDeriv η :=
    Measure.rnDeriv_mul_rnDeriv (absolutelyContinuous_halfMean_right μ ν)
  have hm_lt_top : ∀ᵐ ω ∂η, m.rnDeriv η ω < ⊤ := Measure.rnDeriv_lt_top m η
  have hμ_lt_top : ∀ᵐ ω ∂η, μ.rnDeriv η ω < ⊤ := Measure.rnDeriv_lt_top μ η
  have hν_lt_top : ∀ᵐ ω ∂η, ν.rnDeriv η ω < ⊤ := Measure.rnDeriv_lt_top ν η
  -- Rewrite the `m`-integral as an `η`-integral via `m = η.withDensity (m.rnDeriv η)`.
  have hint_m :
      classicalAffinity μ ν =
      ∫ ω, (m.rnDeriv η ω).toReal *
        Real.sqrt ((μ.rnDeriv m ω).toReal * (ν.rnDeriv m ω).toReal) ∂η := by
    unfold classicalAffinity
    have hm_eq : halfMean μ ν = η.withDensity (m.rnDeriv η) :=
      (Measure.withDensity_rnDeriv_eq m η hm_ac).symm
    change ∫ ω, Real.sqrt ((μ.rnDeriv m ω).toReal * (ν.rnDeriv m ω).toReal) ∂(halfMean μ ν) = _
    rw [hm_eq, integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv m η) hm_lt_top]
    simp only [smul_eq_mul]
  rw [hint_m]
  refine integral_congr_ae ?_
  filter_upwards [hchain_μ, hchain_ν, hm_lt_top] with ω h1 h2 hlt
  have hm0 : 0 ≤ (m.rnDeriv η ω).toReal := ENNReal.toReal_nonneg
  have hμ0 : 0 ≤ (μ.rnDeriv m ω).toReal := ENNReal.toReal_nonneg
  have hν0 : 0 ≤ (ν.rnDeriv m ω).toReal := ENNReal.toReal_nonneg
  calc
    (m.rnDeriv η ω).toReal * Real.sqrt ((μ.rnDeriv m ω).toReal * (ν.rnDeriv m ω).toReal)
      = Real.sqrt ((m.rnDeriv η ω).toReal ^ 2) *
          Real.sqrt ((μ.rnDeriv m ω).toReal * (ν.rnDeriv m ω).toReal) := by
          rw [Real.sqrt_sq hm0]
    _ = Real.sqrt (((μ.rnDeriv m ω).toReal * (m.rnDeriv η ω).toReal) *
          ((ν.rnDeriv m ω).toReal * (m.rnDeriv η ω).toReal)) := by
          rw [← Real.sqrt_mul (sq_nonneg _)]
          congr 1; ring
    _ = Real.sqrt ((μ.rnDeriv η ω).toReal * (ν.rnDeriv η ω).toReal) := by
          rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul, h1, h2]

lemma classicalAffinity_nonneg (μ ν : Measure Ω) : 0 ≤ classicalAffinity μ ν :=
  integral_nonneg fun _ => Real.sqrt_nonneg _

lemma classicalAffinity_symm (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    classicalAffinity μ ν = classicalAffinity ν μ := by
  have h1 := classicalAffinity_eq_of_dominating μ ν (halfMean μ ν)
    (absolutelyContinuous_halfMean_left μ ν) (absolutelyContinuous_halfMean_right μ ν)
  have h2 := classicalAffinity_eq_of_dominating ν μ (halfMean μ ν)
    (absolutelyContinuous_halfMean_right μ ν) (absolutelyContinuous_halfMean_left μ ν)
  rw [h1, h2]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  dsimp only
  rw [mul_comm]

lemma classicalAffinity_self (μ : Measure Ω) [IsProbabilityMeasure μ] :
    classicalAffinity μ μ = 1 := by
  rw [classicalAffinity_eq_of_dominating μ μ μ Measure.AbsolutelyContinuous.rfl
    Measure.AbsolutelyContinuous.rfl]
  have h1 : μ.rnDeriv μ =ᵐ[μ] 1 := Measure.rnDeriv_self μ
  calc
    ∫ ω, Real.sqrt ((μ.rnDeriv μ ω).toReal * (μ.rnDeriv μ ω).toReal) ∂μ
      = ∫ _ω, (1 : ℝ) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [h1] with ω hω
        have : μ.rnDeriv μ ω = 1 := hω
        simp [this]
    _ = 1 := by
        rw [integral_const, smul_eq_mul, mul_one, Measure.real, measure_univ, ENNReal.toReal_one]

/-- Express `h(μ, ν)²` as the L² squared distance `∫ (√f - √g)² dη` with respect to any dominating `η`. -/
lemma classicalHellingerSq_eq_integral (μ ν η : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [SigmaFinite η]
    (hμ : μ ≪ η) (hν : ν ≪ η) :
    classicalHellingerSq μ ν =
      ∫ ω, (Real.sqrt (μ.rnDeriv η ω).toReal - Real.sqrt (ν.rnDeriv η ω).toReal) ^ 2 ∂η := by
  have hf_int : Integrable (fun ω => (μ.rnDeriv η ω).toReal) η := integrable_toReal_rnDeriv_prob μ η
  have hg_int : Integrable (fun ω => (ν.rnDeriv η ω).toReal) η := integrable_toReal_rnDeriv_prob ν η
  have hfg_int : Integrable (fun ω => Real.sqrt ((μ.rnDeriv η ω).toReal * (ν.rnDeriv η ω).toReal)) η :=
    integrable_sqrt_rnDeriv_mul μ ν η
  have hf_sum : ∫ ω, (μ.rnDeriv η ω).toReal ∂η = 1 := by
    have h := Measure.integral_toReal_rnDeriv hμ
    simpa using h
  have hg_sum : ∫ ω, (ν.rnDeriv η ω).toReal ∂η = 1 := by
    have h := Measure.integral_toReal_rnDeriv hν
    simpa using h
  have hexp : ∀ ω, (Real.sqrt (μ.rnDeriv η ω).toReal - Real.sqrt (ν.rnDeriv η ω).toReal) ^ 2 =
      ((μ.rnDeriv η ω).toReal + (ν.rnDeriv η ω).toReal) -
        2 * Real.sqrt ((μ.rnDeriv η ω).toReal * (ν.rnDeriv η ω).toReal) := by
    intro ω
    rw [sub_sq, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg,
      Real.sqrt_mul ENNReal.toReal_nonneg]
    ring
  simp_rw [hexp]
  have hfg_sum : Integrable (fun ω => (μ.rnDeriv η ω).toReal + (ν.rnDeriv η ω).toReal) η :=
    hf_int.add hg_int
  have h2fg : Integrable (fun ω => 2 * Real.sqrt ((μ.rnDeriv η ω).toReal * (ν.rnDeriv η ω).toReal)) η :=
    hfg_int.const_mul 2
  rw [integral_sub hfg_sum h2fg, integral_add hf_int hg_int, integral_const_mul,
    hf_sum, hg_sum, ← classicalAffinity_eq_of_dominating μ ν η hμ hν]
  unfold classicalHellingerSq
  ring

lemma classicalHellingerSq_nonneg (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    0 ≤ classicalHellingerSq μ ν := by
  rw [classicalHellingerSq_eq_integral μ ν (halfMean μ ν)
    (absolutelyContinuous_halfMean_left μ ν) (absolutelyContinuous_halfMean_right μ ν)]
  exact integral_nonneg fun _ => sq_nonneg _

lemma classicalAffinity_le_one (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    classicalAffinity μ ν ≤ 1 := by
  have h := classicalHellingerSq_nonneg μ ν
  unfold classicalHellingerSq at h
  linarith

lemma classicalHellinger_nonneg (μ ν : Measure Ω) : 0 ≤ classicalHellinger μ ν :=
  Real.sqrt_nonneg _

lemma classicalHellinger_self (μ : Measure Ω) [IsProbabilityMeasure μ] :
    classicalHellinger μ μ = 0 := by
  unfold classicalHellinger classicalHellingerSq
  rw [classicalAffinity_self]; norm_num

lemma classicalHellinger_symm (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    classicalHellinger μ ν = classicalHellinger ν μ := by
  unfold classicalHellinger classicalHellingerSq
  rw [classicalAffinity_symm]

/-- Triangle inequality for the classical Hellinger distance (via L² Minkowski on `(μ+τ+ν)/3`). -/
lemma classicalHellinger_triangle (μ τ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure τ] [IsProbabilityMeasure ν] :
    classicalHellinger μ ν ≤ classicalHellinger μ τ + classicalHellinger τ ν := by
  let η : Measure Ω := μ + τ + ν
  haveI : IsFiniteMeasure η := inferInstance
  have hμ : μ ≪ η := Measure.AbsolutelyContinuous.rfl.trans
    ((Measure.le_add_right le_rfl).absolutelyContinuous.trans
      (Measure.le_add_right le_rfl).absolutelyContinuous)
  have hτ : τ ≪ η := Measure.AbsolutelyContinuous.rfl.trans
    ((Measure.le_add_left le_rfl).absolutelyContinuous.trans
      (Measure.le_add_right le_rfl).absolutelyContinuous)
  have hν : ν ≪ η := Measure.AbsolutelyContinuous.rfl.trans
    (Measure.le_add_left le_rfl).absolutelyContinuous
  set a : Ω → ℝ := fun ω => Real.sqrt (μ.rnDeriv η ω).toReal - Real.sqrt (τ.rnDeriv η ω).toReal
  set b : Ω → ℝ := fun ω => Real.sqrt (τ.rnDeriv η ω).toReal - Real.sqrt (ν.rnDeriv η ω).toReal
  have hsq_μτ : classicalHellingerSq μ τ = ∫ ω, (a ω) ^ 2 ∂η :=
    classicalHellingerSq_eq_integral μ τ η hμ hτ
  have hsq_τν : classicalHellingerSq τ ν = ∫ ω, (b ω) ^ 2 ∂η :=
    classicalHellingerSq_eq_integral τ ν η hτ hν
  have hsq_μν : classicalHellingerSq μ ν = ∫ ω, (a ω + b ω) ^ 2 ∂η := by
    have h := classicalHellingerSq_eq_integral μ ν η hμ hν
    have hab : ∀ ω, a ω + b ω = Real.sqrt (μ.rnDeriv η ω).toReal - Real.sqrt (ν.rnDeriv η ω).toReal :=
      fun ω => by simp [a, b]
    simpa [hab] using h
  -- Integrability of `a^2`, `b^2`, and `a * b`.
  have ha2 : Integrable (fun ω => (a ω) ^ 2) η := by
    have h1 : Integrable (fun ω => (μ.rnDeriv η ω).toReal) η := integrable_toReal_rnDeriv_prob μ η
    have h2 : Integrable (fun ω => (τ.rnDeriv η ω).toReal) η := integrable_toReal_rnDeriv_prob τ η
    have h3 : Integrable (fun ω => Real.sqrt ((μ.rnDeriv η ω).toReal * (τ.rnDeriv η ω).toReal)) η :=
      integrable_sqrt_rnDeriv_mul μ τ η
    have heq : (fun ω => (a ω) ^ 2) = fun ω => (μ.rnDeriv η ω).toReal + (τ.rnDeriv η ω).toReal -
        2 * Real.sqrt ((μ.rnDeriv η ω).toReal * (τ.rnDeriv η ω).toReal) := by
      funext ω; simp only [a]; rw [sub_sq, Real.sq_sqrt ENNReal.toReal_nonneg,
        Real.sq_sqrt ENNReal.toReal_nonneg, Real.sqrt_mul ENNReal.toReal_nonneg]; ring
    rw [heq]; exact (h1.add h2).sub (h3.const_mul 2)
  have hb2 : Integrable (fun ω => (b ω) ^ 2) η := by
    have h1 : Integrable (fun ω => (τ.rnDeriv η ω).toReal) η := integrable_toReal_rnDeriv_prob τ η
    have h2 : Integrable (fun ω => (ν.rnDeriv η ω).toReal) η := integrable_toReal_rnDeriv_prob ν η
    have h3 : Integrable (fun ω => Real.sqrt ((τ.rnDeriv η ω).toReal * (ν.rnDeriv η ω).toReal)) η :=
      integrable_sqrt_rnDeriv_mul τ ν η
    have heq : (fun ω => (b ω) ^ 2) = fun ω => (τ.rnDeriv η ω).toReal + (ν.rnDeriv η ω).toReal -
        2 * Real.sqrt ((τ.rnDeriv η ω).toReal * (ν.rnDeriv η ω).toReal) := by
      funext ω; simp only [b]; rw [sub_sq, Real.sq_sqrt ENNReal.toReal_nonneg,
        Real.sq_sqrt ENNReal.toReal_nonneg, Real.sqrt_mul ENNReal.toReal_nonneg]; ring
    rw [heq]; exact (h1.add h2).sub (h3.const_mul 2)
  have hab_int : Integrable (fun ω => a ω * b ω) η := by
    have hmeas : Measurable (fun ω => a ω * b ω) :=
      (((Measure.measurable_rnDeriv μ η).ennreal_toReal.sqrt.sub
        (Measure.measurable_rnDeriv τ η).ennreal_toReal.sqrt).mul
      ((Measure.measurable_rnDeriv τ η).ennreal_toReal.sqrt.sub
        (Measure.measurable_rnDeriv ν η).ennreal_toReal.sqrt))
    refine (ha2.add hb2).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hsq1 : |a ω| ^ 2 = (a ω) ^ 2 := sq_abs (a ω)
    have hsq2 : |b ω| ^ 2 = (b ω) ^ 2 := sq_abs (b ω)
    have hnn : 0 ≤ (|a ω| - |b ω|) ^ 2 := sq_nonneg _
    change |a ω| * |b ω| ≤ (a ω) ^ 2 + (b ω) ^ 2
    nlinarith
  -- Cauchy–Schwarz via `0 ≤ ∫ (t * a + b)^2` for all `t : ℝ`.
  have hcs : (∫ ω, a ω * b ω ∂η) ^ 2 ≤ (∫ ω, (a ω) ^ 2 ∂η) * (∫ ω, (b ω) ^ 2 ∂η) := by
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ ω, (a ω) ^ 2 ∂η) +
        2 * t * (∫ ω, a ω * b ω ∂η) + (∫ ω, (b ω) ^ 2 ∂η) := by
      intro t
      have hnn : 0 ≤ ∫ ω, (t * a ω + b ω) ^ 2 ∂η := integral_nonneg fun _ => sq_nonneg _
      have ht1 : Integrable (fun ω => t ^ 2 * (a ω) ^ 2) η := ha2.const_mul (t ^ 2)
      have ht2 : Integrable (fun ω => (2 * t) * (a ω * b ω)) η := hab_int.const_mul (2 * t)
      have ht12 : Integrable (fun ω => t ^ 2 * (a ω) ^ 2 + (2 * t) * (a ω * b ω)) η := ht1.add ht2
      have hexp : ∫ ω, (t * a ω + b ω) ^ 2 ∂η =
          t ^ 2 * (∫ ω, (a ω) ^ 2 ∂η) + 2 * t * (∫ ω, a ω * b ω ∂η) + (∫ ω, (b ω) ^ 2 ∂η) := by
        have hfun : (fun ω => (t * a ω + b ω) ^ 2) =
            fun ω => (t ^ 2 * (a ω) ^ 2 + (2 * t) * (a ω * b ω)) + (b ω) ^ 2 := by
          funext ω; ring
        rw [hfun, integral_add ht12 hb2, integral_add ht1 ht2,
          integral_const_mul, integral_const_mul]
      linarith
    set A := ∫ ω, (a ω) ^ 2 ∂η
    set B := ∫ ω, a ω * b ω ∂η
    set C := ∫ ω, (b ω) ^ 2 ∂η
    have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
    have hC : 0 ≤ C := integral_nonneg fun _ => sq_nonneg _
    by_cases hA0 : A = 0
    · have hB0 : B = 0 := by
        by_contra hne
        have h1 := hquad (- (C + 1) / (2 * B))
        rw [hA0, mul_zero, zero_add] at h1
        have h2 : 2 * (- (C + 1) / (2 * B)) * B = -(C + 1) := by field_simp [hne]
        linarith
      rw [hB0, hA0]; norm_num
    · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have h1 := hquad (-B / A)
      have h2 : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = C - B ^ 2 / A := by
        field_simp [hA_pos.ne']; ring
      rw [h2] at h1
      have h3 : B ^ 2 / A ≤ C := by linarith
      have h4 := (div_le_iff₀ hA_pos).mp h3
      linarith
  -- Conclude `h(μ, ν)² ≤ (h(μ, τ) + h(τ, ν))²`.
  have hsq_le : classicalHellinger μ ν ^ 2 ≤ (classicalHellinger μ τ + classicalHellinger τ ν) ^ 2 := by
    rw [classicalHellinger, classicalHellinger, classicalHellinger,
      Real.sq_sqrt (classicalHellingerSq_nonneg μ ν), add_sq,
      Real.sq_sqrt (classicalHellingerSq_nonneg μ τ),
      Real.sq_sqrt (classicalHellingerSq_nonneg τ ν),
      hsq_μν, hsq_μτ, hsq_τν]
    have hexp : ∫ ω, (a ω + b ω) ^ 2 ∂η =
        (∫ ω, (a ω) ^ 2 ∂η) + 2 * (∫ ω, a ω * b ω ∂η) + (∫ ω, (b ω) ^ 2 ∂η) := by
      have h2ab : Integrable (fun ω => 2 * (a ω * b ω)) η := hab_int.const_mul 2
      have ha2ab : Integrable (fun ω => (a ω) ^ 2 + 2 * (a ω * b ω)) η := ha2.add h2ab
      have hfun : (fun ω => (a ω + b ω) ^ 2) = fun ω => ((a ω) ^ 2 + 2 * (a ω * b ω)) + (b ω) ^ 2 := by
        funext ω; ring
      rw [hfun, integral_add ha2ab hb2, integral_add ha2 h2ab, integral_const_mul]
    rw [hexp]
    have hprod_le : ∫ ω, a ω * b ω ∂η ≤
        Real.sqrt (∫ ω, (a ω) ^ 2 ∂η) * Real.sqrt (∫ ω, (b ω) ^ 2 ∂η) := by
      rw [← Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
      exact Real.le_sqrt_of_sq_le hcs
    linarith
  nlinarith [classicalHellinger_nonneg μ ν, classicalHellinger_nonneg μ τ,
    classicalHellinger_nonneg τ ν]

set_option backward.isDefEq.respectTransparency false in
/-- Tonelli's theorem for `lintegral` of a product of nonnegative measurable functions on `Fin n → Ω`. -/
lemma lintegral_fin_prod_eq_prod {n : ℕ} (μ : Fin n → Measure Ω) [∀ i, SigmaFinite (μ i)]
    (f : Fin n → Ω → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → Ω, ∏ i : Fin n, f i (x i) ∂(Measure.pi μ) =
      ∏ i : Fin n, ∫⁻ x : Ω, f i x ∂(μ i) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul]
    rw [Measure.pi_univ]
    simp
  | succ n ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω) 0).symm
    have hmp : MeasurePreserving e ((μ 0).prod (Measure.pi fun i : Fin n => μ i.succ)) (Measure.pi μ) :=
      (measurePreserving_piFinSuccAbove (α := fun _ : Fin (n + 1) => Ω) μ 0).symm
    calc
      ∫⁻ x : Fin (n + 1) → Ω, ∏ i : Fin (n + 1), f i (x i) ∂(Measure.pi μ)
        = ∫⁻ x : Ω × (Fin n → Ω),
            ∏ i : Fin (n + 1), f i (e x i)
            ∂((μ 0).prod (Measure.pi fun i => μ i.succ)) := by
          exact (hmp.lintegral_comp_emb e.measurableEmbedding _).symm
      _ = ∫⁻ x : Ω × (Fin n → Ω),
            f 0 x.1 * ∏ i : Fin n, f i.succ (x.2 i)
            ∂((μ 0).prod (Measure.pi fun i => μ i.succ)) := by
          refine lintegral_congr fun x => ?_
          rw [Fin.prod_univ_succ]
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      _ = (∫⁻ x, f 0 x ∂(μ 0)) *
            ∫⁻ y : Fin n → Ω, (∏ i : Fin n, f i.succ (y i)) ∂(Measure.pi fun i => μ i.succ) := by
          have hmf0 : AEMeasurable (f 0) (μ 0) := (hf 0).aemeasurable
          have hmrest : AEMeasurable (fun y : Fin n → Ω => ∏ i : Fin n, f i.succ (y i))
              (Measure.pi fun i => μ i.succ) :=
            (Finset.measurable_prod Finset.univ fun i _ => (hf i.succ).comp (measurable_pi_apply i)).aemeasurable
          exact lintegral_prod_mul hmf0 hmrest
      _ = (∫⁻ x, f 0 x ∂(μ 0)) * ∏ i : Fin n, ∫⁻ x, f i.succ x ∂(μ i.succ) := by
          rw [ih (fun i => μ i.succ) (fun i => f i.succ) (fun i => hf i.succ)]
      _ = ∏ i : Fin (n + 1), ∫⁻ x, f i x ∂(μ i) := by rw [Fin.prod_univ_succ]

/-- Multiplicativity of classical Hellinger affinity on finite product measures `Measure.pi`. -/
lemma classicalAffinity_pi {n : ℕ} (μ ν : Fin n → Measure Ω)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    classicalAffinity (Measure.pi μ) (Measure.pi ν) = ∏ i : Fin n, classicalAffinity (μ i) (ν i) := by
  set m : Fin n → Measure Ω := fun i => halfMean (μ i) (ν i)
  have hm_prob : ∀ i, IsProbabilityMeasure (m i) := fun i => halfMean_isProbabilityMeasure (μ i) (ν i)
  set η : Measure (Fin n → Ω) := Measure.pi m
  have hpi_wd : ∀ (p : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (p i)],
      (∀ i, p i ≪ m i) →
      Measure.pi p = η.withDensity (fun ω => ∏ i : Fin n, (p i).rnDeriv (m i) (ω i)) := by
    intro p _ hpac
    refine Measure.pi_eq (α := fun _ : Fin n => Ω) (μ := p) fun s hs => ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
    have hprod :
        ∫⁻ ω in Set.univ.pi s, (∏ i : Fin n, (p i).rnDeriv (m i) (ω i)) ∂η =
        ∏ i : Fin n, ∫⁻ x in s i, (p i).rnDeriv (m i) x ∂(m i) := by
      have hres : η.restrict (Set.univ.pi s) = Measure.pi (fun i => (m i).restrict (s i)) := by
        simpa [η] using Measure.restrict_pi_pi (μ := m) s
      rw [hres]
      exact lintegral_fin_prod_eq_prod
        (fun i => (m i).restrict (s i))
        (fun i x => (p i).rnDeriv (m i) x)
        (fun i => Measure.measurable_rnDeriv (p i) (m i))
    rw [hprod]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact Measure.setLIntegral_rnDeriv (hpac i) (s i)
  have hμ_wd := hpi_wd μ (fun i => absolutelyContinuous_halfMean_left (μ i) (ν i))
  have hν_wd := hpi_wd ν (fun i => absolutelyContinuous_halfMean_right (μ i) (ν i))
  have hμ_ac : Measure.pi μ ≪ η := by rw [hμ_wd]; exact withDensity_absolutelyContinuous _ _
  have hν_ac : Measure.pi ν ≪ η := by rw [hν_wd]; exact withDensity_absolutelyContinuous _ _
  have hμ_rn : (Measure.pi μ).rnDeriv η =ᵐ[η] fun ω => ∏ i : Fin n, (μ i).rnDeriv (m i) (ω i) := by
    rw [hμ_wd]
    exact Measure.rnDeriv_withDensity η
      (Finset.measurable_prod Finset.univ fun i _ =>
        (Measure.measurable_rnDeriv (μ i) (m i)).comp (measurable_pi_apply i))
  have hν_rn : (Measure.pi ν).rnDeriv η =ᵐ[η] fun ω => ∏ i : Fin n, (ν i).rnDeriv (m i) (ω i) := by
    rw [hν_wd]
    exact Measure.rnDeriv_withDensity η
      (Finset.measurable_prod Finset.univ fun i _ =>
        (Measure.measurable_rnDeriv (ν i) (m i)).comp (measurable_pi_apply i))
  rw [classicalAffinity_eq_of_dominating (Measure.pi μ) (Measure.pi ν) η hμ_ac hν_ac]
  have hcongr :
      ∫ ω, Real.sqrt (((Measure.pi μ).rnDeriv η ω).toReal * ((Measure.pi ν).rnDeriv η ω).toReal) ∂η =
      ∫ ω, ∏ i : Fin n, Real.sqrt (((μ i).rnDeriv (m i) (ω i)).toReal *
        ((ν i).rnDeriv (m i) (ω i)).toReal) ∂η := by
    refine integral_congr_ae ?_
    filter_upwards [hμ_rn, hν_rn] with ω h1 h2
    rw [h1, h2, ENNReal.toReal_prod, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
    exact Real.sqrt_prod Finset.univ fun i _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  rw [hcongr]
  exact MeasureTheory.integral_fintype_prod_eq_prod
    (fun i x => Real.sqrt (((μ i).rnDeriv (m i) x).toReal * ((ν i).rnDeriv (m i) x).toReal))

end ClassicalAffinity

section ClassicalCodes

variable {X Ω : Type*} [MeasurableSpace Ω]

/-- A deterministic classical identification code of blocklength `n`, size `M`, and error tolerances
`(eps₁, eps₂)` using measurable binary effects `0 ≤ Q_i ≤ 1`. -/
structure ClassicalIdCode (p : X → Measure Ω) [∀ x, IsProbabilityMeasure (p x)]
    (n M : ℕ) (eps₁ eps₂ : ℝ) where
  code : Fin M → (Fin n → X)
  test : Fin M → (Fin n → Ω) → ℝ
  test_measurable : ∀ i, Measurable (test i)
  test_nonneg : ∀ i ω, 0 ≤ test i ω
  test_le_one : ∀ i ω, test i ω ≤ 1
  err1 : ∀ i, ∫ ω, (1 - test i ω) ∂(Measure.pi fun k => p (code i k)) ≤ eps₁
  err2 : ∀ i j, j ≠ i → ∫ ω, test i ω ∂(Measure.pi fun k => p (code j k)) ≤ eps₂

/-- A deterministic classical identification code using ordinary measurable acceptance sets `A_i`. -/
structure ClassicalSetIdCode (p : X → Measure Ω) [∀ x, IsProbabilityMeasure (p x)]
    (n M : ℕ) (eps₁ eps₂ : ℝ) where
  code : Fin M → (Fin n → X)
  accept : Fin M → Set (Fin n → Ω)
  accept_measurable : ∀ i, MeasurableSet (accept i)
  err1 : ∀ i, ((Measure.pi fun k => p (code i k)) (accept i)ᶜ).toReal ≤ eps₁
  err2 : ∀ i j, j ≠ i → ((Measure.pi fun k => p (code j k)) (accept i)).toReal ≤ eps₂

/-- Every measurable-set identification code is a binary-effect identification code. -/
noncomputable def ClassicalSetIdCode.toClassicalIdCode {p : X → Measure Ω}
    [∀ x, IsProbabilityMeasure (p x)] {n M : ℕ} {eps₁ eps₂ : ℝ}
    (C : ClassicalSetIdCode p n M eps₁ eps₂) : ClassicalIdCode p n M eps₁ eps₂ where
  code := C.code
  test := fun i => (C.accept i).indicator (fun _ => (1 : ℝ))
  test_measurable := fun i => measurable_const.indicator (C.accept_measurable i)
  test_nonneg := fun i ω => by
    by_cases h : ω ∈ C.accept i <;> simp [Set.indicator, h]
  test_le_one := fun i ω => by
    by_cases h : ω ∈ C.accept i <;> simp [Set.indicator, h]
  err1 := fun i => by
    have hfun : (fun ω => 1 - (C.accept i).indicator (fun _ => (1 : ℝ)) ω) =
        (C.accept i)ᶜ.indicator (fun _ => (1 : ℝ)) := by
      funext ω
      by_cases h : ω ∈ C.accept i <;> simp [Set.indicator, h]
    rw [hfun, integral_indicator_const (1 : ℝ) (C.accept_measurable i).compl]
    simpa [Measure.real] using C.err1 i
  err2 := fun i j hne => by
    rw [integral_indicator_const (1 : ℝ) (C.accept_measurable i)]
    simpa [Measure.real] using C.err2 i j hne

/-- Cost-constrained classical identification code with average cost budget `Γ`. -/
structure ClassicalCostIdCode (p : X → Measure Ω) [∀ x, IsProbabilityMeasure (p x)]
    (c : X → ℝ) (Γ : ℝ) (n M : ℕ) (eps₁ eps₂ : ℝ) extends ClassicalIdCode p n M eps₁ eps₂ where
  cost_le : ∀ i : Fin M, ∑ k : Fin n, c (code i k) ≤ (n : ℝ) * Γ

/-- Cost-constrained classical identification code using ordinary measurable acceptance sets. -/
structure ClassicalCostSetIdCode (p : X → Measure Ω) [∀ x, IsProbabilityMeasure (p x)]
    (c : X → ℝ) (Γ : ℝ) (n M : ℕ) (eps₁ eps₂ : ℝ) extends ClassicalSetIdCode p n M eps₁ eps₂ where
  cost_le : ∀ i : Fin M, ∑ k : Fin n, c (code i k) ≤ (n : ℝ) * Γ

noncomputable def ClassicalCostSetIdCode.toClassicalCostIdCode {p : X → Measure Ω}
    [∀ x, IsProbabilityMeasure (p x)] {c : X → ℝ} {Γ : ℝ} {n M : ℕ} {eps₁ eps₂ : ℝ}
    (C : ClassicalCostSetIdCode p c Γ n M eps₁ eps₂) : ClassicalCostIdCode p c Γ n M eps₁ eps₂ where
  toClassicalIdCode := C.toClassicalSetIdCode.toClassicalIdCode
  cost_le := C.cost_le

/-- Supremal message count `N` for unconstrained classical deterministic identification. -/
noncomputable def classicalSupCodeSize (p : X → Measure Ω) [∀ x, IsProbabilityMeasure (p x)]
    (n : ℕ) (eps₁ eps₂ : ℝ) : ENat :=
  ⨆ (M : ℕ) (_ : Nonempty (ClassicalIdCode p n M eps₁ eps₂)), (M : ENat)

/-- Supremal message count `N` for cost-constrained classical deterministic identification. -/
noncomputable def classicalCostSupCodeSize (p : X → Measure Ω) [∀ x, IsProbabilityMeasure (p x)]
    (c : X → ℝ) (Γ : ℝ) (n : ℕ) (eps₁ eps₂ : ℝ) : ENat :=
  ⨆ (M : ℕ) (_ : Nonempty (ClassicalCostIdCode p c Γ n M eps₁ eps₂)), (M : ENat)

end ClassicalCodes

end InfoTheory.PaperProofs.IdentificationEntropy
