import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.OperationalModel
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Variance
import Lean.Util.CollectAxioms

/-! The centered power of the linear part of the coupled Gaussian channel. -/

open MeasureTheory ProbabilityTheory

noncomputable section

namespace InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational

private theorem coord_memLp_of_power {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {f : Ω → Block n} (hf : Measurable f)
    (h : Integrable (fun p => ∑ i, f p i ^ 2) μ) (i : Fin n) :
    MemLp (fun p => f p i) 2 μ := by
  have hm := (measurable_pi_apply i).comp hf
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  refine h.mono' (hm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (f p j)) (Finset.mem_univ i)

namespace Code

variable {n : ℕ} (code : Code n)

/-- The message, encoder output, helper block, and the eavesdropper's standard noise. -/
abbrev Latent := ((Fin (code.m + 1) × Block n) × Block n) × Block n

def latentLaw : Measure code.Latent := code.transmissionLaw.prod (standardNoise n)

instance : IsProbabilityMeasure code.latentLaw := by
  unfold latentLaw
  infer_instance

/-- The linear signal `A X + B J + T N'` in a residual formed by subtracting `k E` from `Y`. -/
def residualSignal (A B T : ℝ) (p : code.Latent) : Block n :=
  A • p.1.1.2 + B • p.1.2 + T • p.2

/-- The componentwise mean of `residualSignal`. -/
def residualMean (A B T : ℝ) : Block n :=
  fun i => ∫ p, code.residualSignal A B T p i ∂code.latentLaw

@[fun_prop]
theorem measurable_residualSignal (A B T : ℝ) : Measurable (code.residualSignal A B T) := by
  unfold residualSignal
  fun_prop

/-- The centered residual has no cross terms, since the sender, helper, and eavesdropper
noise blocks are independent. Its total variance is bounded by the three power budgets. -/
theorem residual_energy_le {P Q : ℝ} (hpower : code.PowerOK P Q) (A B T : ℝ) :
    let a := fun p => code.residualSignal A B T p - code.residualMean A B T
    Integrable (fun p => ∑ i, a p i ^ 2) code.latentLaw ∧
      (∫ p, ∑ i, a p i ^ 2 ∂code.latentLaw) ≤ (n : ℝ) * (A ^ 2 * P + B ^ 2 * Q + T ^ 2) := by
  intro a
  let X (i : Fin n) (p : Fin (code.m + 1) × Block n) := p.2 i
  let J (i : Fin n) (p : Block n) := p i
  let N (i : Fin n) (p : Block n) := p i
  have hX (i : Fin n) : MemLp (X i) 2 code.senderLaw :=
    coord_memLp_of_power measurable_snd hpower.1 i
  have hJ (i : Fin n) : MemLp (J i) 2 code.helper :=
    coord_memLp_of_power measurable_id hpower.2.1 i
  have hNoiseEval (i : Fin n) : MeasurePreserving (N i) (standardNoise n) (gaussianReal 0 1) :=
    measurePreserving_eval (μ := fun _ : Fin n => gaussianReal 0 1) i
  have hN (i : Fin n) : MemLp (N i) 2 (standardNoise n) :=
    IsGaussian.memLp_two_id.comp_measurePreserving (hNoiseEval i)
  have hNvar (i : Fin n) : variance (N i) (standardNoise n) = 1 := by
    rw [← variance_id_map (hN i).aemeasurable, (hNoiseEval i).map_eq,
      variance_id_gaussianReal] <;> norm_num
  let xPart (i : Fin n) := fun p : Fin (code.m + 1) × Block n => A * X i p
  let jPart (i : Fin n) := fun p : Block n => B * J i p
  let zPart (i : Fin n) := fun p : Block n => T * N i p
  have hxPart (i : Fin n) : MemLp (xPart i) 2 code.senderLaw := (hX i).const_mul A
  have hjPart (i : Fin n) : MemLp (jPart i) 2 code.helper := (hJ i).const_mul B
  have hzPart (i : Fin n) : MemLp (zPart i) 2 (standardNoise n) := (hN i).const_mul T
  have hMixed (i : Fin n) : MemLp (fun p => xPart i p.1 + jPart i p.2) 2
      code.transmissionLaw := ((hxPart i).comp_fst code.helper).add
        ((hjPart i).comp_snd code.senderLaw)
  have hRes (i : Fin n) : MemLp (fun p => code.residualSignal A B T p i) 2 code.latentLaw :=
    ((hMixed i).comp_fst (standardNoise n)).add ((hzPart i).comp_snd code.transmissionLaw)
  have hcenter (i : Fin n) : Integrable (fun p => a p i ^ 2) code.latentLaw := by
    have hp : MemLp (fun p => a p i) 2 code.latentLaw :=
      (hRes i).sub (memLp_const (code.residualMean A B T i))
    exact (memLp_two_iff_integrable_sq hp.aestronglyMeasurable).mp hp
  have hvar (i : Fin n) :
      (∫ p, a p i ^ 2 ∂code.latentLaw) ≤
        A ^ 2 * (∫ p, X i p ^ 2 ∂code.senderLaw) +
        B ^ 2 * (∫ p, J i p ^ 2 ∂code.helper) + T ^ 2 := by
    have hXvar := variance_le_expectation_sq (hX i).aestronglyMeasurable
    have hJvar := variance_le_expectation_sq (hJ i).aestronglyMeasurable
    change (∫ p, (code.residualSignal A B T p i - code.residualMean A B T i) ^ 2
      ∂code.latentLaw) ≤ _
    rw [residualMean, ← variance_eq_integral (hRes i).aemeasurable]
    change variance (fun p => (xPart i p.1.1 + jPart i p.1.2) + zPart i p.2)
      (code.transmissionLaw.prod (standardNoise n)) ≤ _
    rw [variance_add_prod (hMixed i) (hzPart i)]
    change variance (fun p => xPart i p.1 + jPart i p.2)
      (code.senderLaw.prod code.helper) + variance (zPart i) (standardNoise n) ≤ _
    rw [variance_add_prod (hxPart i) (hjPart i)]
    simp only [xPart, jPart, zPart, variance_const_mul, hNvar, mul_one]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hXvar (sq_nonneg A))
      (mul_le_mul_of_nonneg_left hJvar (sq_nonneg B))) le_rfl
  have hsX := integral_finsetSum Finset.univ (f := fun i p => X i p ^ 2)
    (fun i _ => (memLp_two_iff_integrable_sq (hX i).aestronglyMeasurable).mp (hX i))
  have hsJ := integral_finsetSum Finset.univ (f := fun i p => J i p ^ 2)
    (fun i _ => (memLp_two_iff_integrable_sq (hJ i).aestronglyMeasurable).mp (hJ i))
  refine ⟨integrable_finsetSum Finset.univ (fun i _ => hcenter i), ?_⟩
  rw [integral_finsetSum Finset.univ (fun i _ => hcenter i)]
  calc
    _ ≤ ∑ i : Fin n, (A ^ 2 * (∫ p, X i p ^ 2 ∂code.senderLaw) +
        B ^ 2 * (∫ p, J i p ^ 2 ∂code.helper) + T ^ 2) := Finset.sum_le_sum fun i _ => hvar i
    _ = A ^ 2 * (∫ p, ∑ i, X i p ^ 2 ∂code.senderLaw) +
        B ^ 2 * (∫ p, ∑ i, J i p ^ 2 ∂code.helper) + (n : ℝ) * T ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← hsX, ← hsJ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (n : ℝ) * (A ^ 2 * P + B ^ 2 * Q + T ^ 2) := by
      have hXpower := mul_le_mul_of_nonneg_left hpower.2.2.1 (sq_nonneg A)
      have hJpower := mul_le_mul_of_nonneg_left hpower.2.2.2 (sq_nonneg B)
      dsimp [X, J]
      nlinarith only [hXpower, hJpower]

end Code

open Lean in
run_cmd do
  let decl := ``Code.residual_energy_le
  let extra := (← Lean.collectAxioms decl).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational
