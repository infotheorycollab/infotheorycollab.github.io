import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.StandardBlockNoise
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.VectorLinearMMSE
import Mathlib.MeasureTheory.Integral.Prod
noncomputable section
namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
open MeasureTheory ProbabilityTheory InformationTheory
open scoped Classical ENNReal NNReal BigOperators
set_option maxHeartbeats 300000

theorem blockGaussianProduct_rawMoments {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (hcoord : ∀ i, Integrable (fun x : Fin n → ℝ => (x i)^2) μ)
    (v : ℝ) (hpow : (∫ x, blockPower x ∂μ) = n*v) :
    let J := μ.prod (Measure.pi (fun _ : Fin n => gaussianReal 0 1))
    Integrable (fun z => ∑ i, (z.1 i)^2) J ∧
    Integrable (fun z => ∑ i, (z.2 i)^2) J ∧
    Integrable (fun z => ∑ i, z.1 i*z.2 i) J ∧
    (∫ z, ∑ i, (z.1 i)^2 ∂J) = n*v ∧
    (∫ z, ∑ i, (z.2 i)^2 ∂J) = n ∧
    (∫ z, ∑ i, z.1 i*z.2 i ∂J) = 0 := by
  let G := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
  let J := μ.prod G
  have hG (i : Fin n) := standardBlockNoise_coordinate i
  have hμ1 (i : Fin n) : Integrable (fun x : Fin n → ℝ => x i) μ := by
    apply memLp_one_iff_integrable.mp
    apply MemLp.mono_exponent _ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    exact (memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable).2 (hcoord i)
  have hpowμ : Integrable blockPower μ := integrable_finsetSum _ (fun i _ => hcoord i)
  have hpowG : Integrable blockPower G := integrable_finsetSum _ (fun i _ => (hG i).2.1)
  have hx : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => ∑ i, (z.1 i)^2) J := hpowμ.comp_fst G
  have hn : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => ∑ i, (z.2 i)^2) J := hpowG.comp_snd μ
  have hc : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => ∑ i, z.1 i*z.2 i) J :=
    integrable_finsetSum _ (fun i _ => (hμ1 i).mul_prod ((hG i).1))
  have hGpow : (∫ x, blockPower x ∂G) = n := by
    unfold blockPower
    rw [integral_finsetSum _ (fun i _ => (hG i).2.1)]
    simp only [(hG _).2.2.2, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  have hfmap : J.map Prod.fst = μ := by simp [J, G]
  have hsmap : J.map Prod.snd = G := by simp [J, G]
  have hmeas : Measurable (blockPower : (Fin n → ℝ) → ℝ) := by unfold blockPower; fun_prop
  have hxf := integral_map (μ := J) measurable_fst.aemeasurable (f := blockPower) hmeas.aestronglyMeasurable
  have hnf := integral_map (μ := J) measurable_snd.aemeasurable (f := blockPower) hmeas.aestronglyMeasurable
  rw [hfmap] at hxf
  rw [hsmap] at hnf
  have hcross0 : (∫ z, ∑ i, z.1 i*z.2 i ∂J) = 0 := by
    rw [integral_finsetSum _ (fun i _ => (hμ1 i).mul_prod ((hG i).1))]
    apply Finset.sum_eq_zero
    intro i _
    have h := integral_prod_mul (μ := μ) (ν := G)
      (fun x : Fin n → ℝ => x i) (fun x : Fin n → ℝ => x i)
    rw [(hG i).2.2.1, mul_zero] at h
    exact h
  exact ⟨hx,hn,hc,hxf.symm.trans hpow,hnf.symm.trans hGpow,hcross0⟩

open Lean in
run_cmd do
  for decl in #[``blockGaussianProduct_rawMoments] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
