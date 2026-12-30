import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.OperationalModel
import Lean.Util.CollectAxioms

/-! Gaussian noise coupling for the canonical wiretap channel. -/

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory NNReal

noncomputable section

namespace InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational

private theorem standardGaussian_mix (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun p => a * p.1 + b * p.2) = gaussianReal 0 1 := by
  let ν := gaussianReal 0 1
  calc
    _ = ((ν.map (a * ·)).prod (ν.map (b * ·))).map (fun p => p.1 + p.2) := by
      rw [Measure.map_prod_map ν ν (by fun_prop) (by fun_prop),
        Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = gaussianReal 0 1 := by
      change (ν.map (a * ·)) ∗ (ν.map (b * ·)) = _
      simp only [ν, gaussianReal_map_const_mul, mul_zero, mul_one,
        gaussianReal_conv_gaussianReal, zero_add]
      congr 1
      apply NNReal.eq
      exact h

/-- One independent pair of standard Gaussian noises in each coordinate. -/
def pairedNoise (n : ℕ) : Measure (Fin n → ℝ × ℝ) :=
  Measure.pi fun _ => (gaussianReal 0 1).prod (gaussianReal 0 1)

instance (n : ℕ) : IsProbabilityMeasure (pairedNoise n) := by
  unfold pairedNoise
  infer_instance

/-- Splitting the coordinate pairs yields two independent standard Gaussian blocks. -/
theorem pairedNoise_split (n : ℕ) :
    (pairedNoise n).map (fun p => (fun i => (p i).1, fun i => (p i).2)) =
      (standardNoise n).prod (standardNoise n) :=
  (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ => gaussianReal 0 1) (fun _ => gaussianReal 0 1)).map_eq

/-- Blockwise mix of the two standard Gaussian noises. -/
def mixNoise {n : ℕ} (a b : ℝ) (p : Fin n → ℝ × ℝ) : Block n :=
  fun i => a * (p i).1 + b * (p i).2

@[fun_prop]
theorem measurable_mixNoise {n : ℕ} (a b : ℝ) : Measurable (mixNoise (n := n) a b) := by
  unfold mixNoise
  exact measurable_pi_iff.mpr fun _ => by fun_prop

theorem map_mixNoise {n : ℕ} (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    (pairedNoise n).map (mixNoise a b) = standardNoise n := by
  let f : ℝ × ℝ → ℝ := fun p => a * p.1 + b * p.2
  have hf : Measurable f := by fun_prop
  have hmap : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map f = gaussianReal 0 1 :=
    standardGaussian_mix a b h
  let (i : Fin n) : IsProbabilityMeasure
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).map ((fun _ : Fin n => f) i)) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  change (Measure.pi (fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))).map
    (fun p i => f (p i)) = standardNoise n
  rw [Measure.pi_map_pi (fun _ => hf.aemeasurable)]
  simp only [hmap, standardNoise]

namespace Code

variable {n : ℕ} (code : Code n)

/-- Joint law of the message, Bob's output, and Eve's output under the coupling
`N = ρ N' + √(1-ρ²) G`. The first member of each noise pair is `N'`, the second is `G`. -/
def coupledObservation (d τ ρ : ℝ) : Measure (Fin (code.m + 1) × Block n × Block n) :=
  (code.transmissionLaw.prod (pairedNoise n)).map fun p =>
    (p.1.1.1, p.1.1.2 + (1 + d) • p.1.2 + mixNoise ρ (Real.sqrt (1 - ρ ^ 2)) p.2,
      p.1.1.2 + p.1.2 + τ • mixNoise 1 0 p.2)

theorem coupledObservation_bob (d τ ρ : ℝ) (hρ : ρ ^ 2 ≤ 1) :
    (code.coupledObservation d τ ρ).map (fun p => (p.1, p.2.1)) =
      code.messageObservation (1 + d) 1 := by
  have hvar : ρ ^ 2 + (Real.sqrt (1 - ρ ^ 2)) ^ 2 = 1 := by
    rw [Real.sq_sqrt (sub_nonneg.mpr hρ)]
    ring
  have hprod := Measure.map_prod_map code.transmissionLaw (pairedNoise n) measurable_id
    (measurable_mixNoise ρ (Real.sqrt (1 - ρ ^ 2)))
  rw [Measure.map_id, map_mixNoise _ _ hvar] at hprod
  unfold coupledObservation messageObservation
  rw [hprod, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq, one_smul]

theorem coupledObservation_eve (d τ ρ : ℝ) :
    (code.coupledObservation d τ ρ).map (fun p => (p.1, p.2.2)) =
      code.messageObservation 1 τ := by
  have hvar : (1 : ℝ) ^ 2 + 0 ^ 2 = 1 := by norm_num
  have hprod := Measure.map_prod_map code.transmissionLaw (pairedNoise n) measurable_id
    (measurable_mixNoise 1 0)
  rw [Measure.map_id, map_mixNoise _ _ hvar] at hprod
  unfold coupledObservation messageObservation
  rw [hprod, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq, one_smul]

end Code

open Lean in
run_cmd do
  for decl in [``pairedNoise_split, ``Code.coupledObservation_bob, ``Code.coupledObservation_eve] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational
