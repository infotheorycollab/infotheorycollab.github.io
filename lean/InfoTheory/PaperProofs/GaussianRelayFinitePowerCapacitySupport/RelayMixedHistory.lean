import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.BlockOutputLaw
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.MixedHistoryEntropy

/-! The mixed-history entropy identity for the operational Gaussian relay law. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity

open InfoTheory MimoIcConstantDof

/-- Negative log density of the scalar unit Gaussian, in nats. -/
def unitGaussianCost (y : ℝ) : ℝ := (Real.log (2 * Real.pi) + y ^ 2) / 2

theorem measurable_unitGaussianCost : Measurable unitGaussianCost := by
  unfold unitGaussianCost
  fun_prop

theorem integrable_unitGaussianCost {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {y : Ω → ℝ} (h : Integrable (fun p ↦ y p ^ 2) μ) : Integrable (unitGaussianCost ∘ y) μ :=
  ((integrable_const _).add h).div_const _

namespace RelayCode

variable {n M : ℕ}

/-- The two averaged output blocks have finite divergence to the independent
unit Gaussian blocks under the code's original average-power constraints. -/
theorem outputs_marginal_kl_finite (code : RelayCode n M) (a b : ℝ) (hM : 0 < M)
    {P₁ P₂ : ℝ} (hPow : code.RespectsPowers a P₁ P₂) :
    let B := (awgnNoise n 1).prod (awgnNoise n 1)
    let ξ := (uniformFin hM).toMeasure
    klDiv ((ξ.prod B).map (fun p ↦ code.outputs a b p.1 p.2)) B ≠ ⊤ := by
  intro B ξ
  let J := (ξ.prod B).map (fun p ↦ (p.1, code.outputs a b p.1 p.2))
  have h := klDiv_map_le J (ξ.prod B) measurable_snd
  rw [show J = (ξ.prod B).map (fun p ↦ (p.1, code.outputs a b p.1 p.2)) from rfl,
    Measure.map_map measurable_snd (measurable_fst.prodMk (code.measurable_outputs_on_message a b)),
    Measure.map_snd_prod, measure_univ, one_smul] at h
  exact ne_top_of_le_ne_top (code.joint_outputsLaw_kl_finite a b hM hPow) h

/-- The mixed-history entropy sum identity for the actual relay outputs under
the code's independent noises and uniform message. -/
theorem relay_mixed_history_entropy (code : RelayCode (n + 1) M) (a b : ℝ) (hM : 0 < M)
    {P₁ P₂ : ℝ} (hPow : code.RespectsPowers a P₁ P₂) :
    let Q := gaussianReal 0 1
    let B := (awgnNoise (n + 1) 1).prod (awgnNoise (n + 1) 1)
    let μ := (uniformFin hM).toMeasure.prod B
    let relay (p : Fin M × OutputPair (n + 1)) := code.relayOutput a p.1 p.2.1
    let dest (p : Fin M × OutputPair (n + 1)) := code.destinationOutput a b p.1 p.2.1 p.2.2
    let H (f : (Fin M × OutputPair (n + 1)) → Fin (n + 1) → ℝ) :=
      (∫ y, ∑ j, unitGaussianCost (y j) ∂(μ.map f)) - (klDiv (μ.map f) (awgnNoise (n + 1) 1)).toReal
    H dest - H relay = ∑ i : Fin (n + 1),
      (conditionalReferenceEntropy (μ.map (fun p ↦ (mixedBlockRest relay dest i p, dest p i))) Q unitGaussianCost -
        conditionalReferenceEntropy (μ.map (fun p ↦ (mixedBlockRest relay dest i p, relay p i))) Q unitGaussianCost) := by
  intro Q B μ relay dest H
  have hm := code.measurable_outputs_on_message a b
  have hr : Measurable relay := measurable_fst.comp hm
  have hd : Measurable dest := measurable_snd.comp hm
  have hRInt (j : Fin (n + 1)) : Integrable (fun p ↦ unitGaussianCost (relay p j)) μ := by
    have h := code.outputs_marginal_integrable a b hM (fun y ↦ y.1 j ^ 2)
      (((measurable_pi_apply j).comp measurable_fst).pow_const 2)
      (fun m ↦ (code.outputsLaw_coordinate_squares_integrable a b m hPow j).1)
    exact integrable_unitGaussianCost h
  have hDInt (j : Fin (n + 1)) : Integrable (fun p ↦ unitGaussianCost (dest p j)) μ := by
    have h := code.outputs_marginal_integrable a b hM (fun y ↦ y.2 j ^ 2)
      (((measurable_pi_apply j).comp measurable_snd).pow_const 2)
      (fun m ↦ (code.outputsLaw_coordinate_squares_integrable a b m hPow j).2)
    exact integrable_unitGaussianCost h
  have hKL := code.outputs_marginal_kl_finite a b hM hPow
  have hMixedKL (k : ℕ) : klDiv (μ.map (mixedBlockOutput relay dest k))
      (Measure.pi (fun _ : Fin (n + 1) ↦ Q)) ≠ ⊤ :=
    mixed_block_kl_finite μ relay dest hr hd Q hKL k
  exact mixed_block_entropy_chain μ relay dest hr hd Q unitGaussianCost measurable_unitGaussianCost
    hRInt hDInt hMixedKL

end RelayCode

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
