import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryInformation
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeInnovation
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayGaussianInformation
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! The innovation divergence splits into output divergence and probe information. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- A product reference with the correct input marginal splits into mutual information
and the divergence of the output marginal to its reference. -/
theorem klDiv_with_product_reference {E O : Type*} [MeasurableSpace E] [MeasurableSpace O]
    [StandardBorelSpace E] [Nonempty E] (J : Measure (E × O)) [IsProbabilityMeasure J]
    (γ : Measure O) [IsProbabilityMeasure γ] :
    klDiv J ((J.map Prod.fst).prod γ) =
      klDiv (J.map Prod.snd) γ + klDiv J ((J.map Prod.fst).prod (J.map Prod.snd)) := by
  let P := J.map Prod.swap
  let A := J.map Prod.snd
  let B := J.map Prod.fst
  haveI : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure A :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure B :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have hFst : P.fst = A := by
    change (J.map Prod.swap).map Prod.fst = J.map Prod.snd
    rw [Measure.map_map measurable_fst measurable_swap]
    rfl
  have hDis : A ⊗ₘ P.condKernel = P := by
    rw [← hFst]
    exact P.disintegrate P.condKernel
  have hKL := klDiv_compProd_eq_add A γ P.condKernel (Kernel.const O B)
  rw [hDis, Measure.compProd_const, Measure.compProd_const] at hKL
  rw [← klDiv_map_swap J (B.prod γ), Measure.prod_swap,
    ← klDiv_map_swap J (B.prod A), Measure.prod_swap]
  exact hKL

/-- For a Gaussian observation, divergence to the independent Gaussian reference
is the input-noise power contribution. Subtracting the mutual information leaves
the divergence of the observation marginal. -/
theorem awgn_output_divergence_add_information {n : ℕ}
    (μ : Measure (V n)) [IsProbabilityMeasure μ] (t : ℝ)
    (hSq : Integrable (nsq : V n → ℝ) μ) :
    let J := awgnJoint μ t
    let A := awgnMarg μ t
    klDiv A (gam n 1) ≠ ⊤ ∧ klDiv J (μ.prod A) ≠ ⊤ ∧
      (klDiv A (gam n 1)).toReal + awgnMI μ t =
        (Real.sqrt t) ^ 2 / 2 * ∫ z, nsq z ∂μ := by
  let γ := gam n 1
  let J := awgnJoint μ t
  let A := awgnMarg μ t
  let ζ := μ.prod γ
  let X (z : V n) := Real.sqrt t • z
  let G (p : V n × V n) := (p.1, X p.1 + p.2)
  let E (p : V n × V n) := nsq (X p.1)
  let N (p : V n × V n) := nsq p.2
  let C (p : V n × V n) := dot (X p.1) p.2
  have hX : Measurable X := (measurable_const (a := Real.sqrt t)).smul measurable_id
  have hG : Measurable G := measurable_fst.prodMk ((hX.comp measurable_fst).add measurable_snd)
  haveI : IsProbabilityMeasure J := (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).2 inferInstance
  have hFst : J.map Prod.fst = μ := by
    change ((μ.prod γ).map G).map Prod.fst = μ
    rw [Measure.map_map measurable_fst hG]
    change (μ.prod γ).map Prod.fst = μ
    simp [Measure.map_fst_prod]
  have iE : Integrable E ζ := by
    simp_rw [E, X, nsq_smul]
    exact (hSq.comp_fst γ).const_mul _
  have iN : Integrable N ζ := integrable_nsq_gam_one.comp_snd μ
  have iC : Integrable C ζ := ((iE.add iN).div_const 2).mono'
    (measurable_dot.comp ((hX.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
    (ae_of_all _ fun p => by change |dot (X p.1) p.2| ≤ _; exact abs_dot_le _ _)
  have hYsq : (fun p => nsq (X p.1 + p.2)) = E + (fun p => 2 * C p) + N :=
    funext fun p => nsq_add (X p.1) p.2
  have iY : Integrable (fun p => nsq (X p.1 + p.2)) ζ := by
    rw [hYsq]
    exact (iE.add (iC.const_mul _)).add iN
  have eC : ∫ p, C p ∂ζ = 0 := by
    rw [integral_prod _ iC]
    simp [C, γ, integral_dot_const_gam_one]
  have eN : ∫ p, N p ∂ζ = (n : ℝ) := by
    rw [integral_prod _ iN]
    simp [N, γ, integral_nsq_gam_one]
  have eE : ∫ p, E p ∂ζ = (Real.sqrt t) ^ 2 * ∫ z, nsq z ∂μ := by
    rw [integral_prod _ iE]
    simp [E, X, nsq_smul, integral_const_mul]
  obtain ⟨hFin, hVal⟩ := gaussian_output_joint_divergence hX (v := 1) zero_lt_one iY
  change klDiv J (μ.prod γ) ≠ ⊤ at hFin
  change (klDiv J (μ.prod γ)).toReal = _ at hVal
  have hSplit := klDiv_with_product_reference J γ
  rw [hFst] at hSplit
  change klDiv J (μ.prod γ) = klDiv A γ + klDiv J (μ.prod A) at hSplit
  rw [hSplit] at hFin hVal
  have hFinA : klDiv A γ ≠ ⊤ := fun h => hFin (by simp [h])
  have hFinI : klDiv J (μ.prod A) ≠ ⊤ := fun h => hFin (by simp [h])
  refine ⟨hFinA, hFinI, ?_⟩
  rw [ENNReal.toReal_add hFinA hFinI, hYsq, integral_add' (iE.add (iC.const_mul 2)) iN,
    integral_add' iE (iC.const_mul 2), integral_const_mul, eC, eN, eE] at hVal
  unfold awgnMI
  rw [hVal]
  simp only [Real.log_one, mul_zero, zero_add]
  ring

/-- The centered innovation in each state is the Gaussian output for the posterior
input translated by its state-dependent center. -/
theorem relayProbeInnovationKernel_eq_awgnMarg {F : Type*} [MeasurableSpace F] {n : ℕ}
    (κ : Kernel F (V n)) [IsMarkovKernel κ] {m : F → V n} (hm : Measurable m)
    {u : ℝ} (hu : 0 ≤ u) (f : F) :
    relayProbeInnovationKernel κ m u f =
      awgnMarg ((κ f).map (fun z => z - m f)) (u ^ 2) := by
  let Y (p : V n × V n) := u • p.1 + p.2
  let R (z : V n) := z - m f
  have hY : Measurable Y :=
    ((measurable_const (a := u)).smul measurable_fst).add measurable_snd
  have hR : Measurable R := measurable_id.sub measurable_const
  have hRI : Measurable (Prod.map R (id : V n → V n)) :=
    (hR.comp measurable_fst).prodMk measurable_snd
  rw [relayProbeInnovationKernel_apply κ hm u, awgnMarg, awgnJoint, Real.sqrt_sq hu,
    Measure.map_map measurable_snd (measurable_fst.prodMk hY)]
  change ((κ f).prod (gam n 1)).map (Y ∘ Prod.map R id) =
    (((κ f).map R).prod (gam n 1)).map Y
  rw [← Measure.map_map hY hRI, ← Measure.map_prod_map _ _ hR measurable_id, Measure.map_id]

/-- The innovation divergence in each state is finite. Adding its conditional
information recovers the signal power of the centered posterior input. -/
theorem relayProbeInnovationKernel_divergence_add_information {F : Type*}
    [MeasurableSpace F] {n : ℕ} (κ : Kernel F (V n)) [IsMarkovKernel κ]
    {m : F → V n} (hm : Measurable m) {u : ℝ} (hu : 0 ≤ u) (f : F)
    (hSq : Integrable (fun z => nsq (z - m f)) (κ f)) :
    let ν := (κ f).map (fun z => z - m f)
    klDiv (relayProbeInnovationKernel κ m u f) (gam n 1) ≠ ⊤ ∧
      (klDiv (relayProbeInnovationKernel κ m u f) (gam n 1)).toReal +
        awgnMI ν (u ^ 2) = (u ^ 2 / 2) * ∫ z, nsq (z - m f) ∂(κ f) := by
  let R (z : V n) := z - m f
  let ν := (κ f).map R
  have hR : Measurable R := measurable_id.sub measurable_const
  haveI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 inferInstance
  have hνSq : Integrable (nsq : V n → ℝ) ν :=
    (integrable_map_measure measurable_nsq.aestronglyMeasurable hR.aemeasurable).2 hSq
  obtain ⟨hFin, _, hInfo⟩ := awgn_output_divergence_add_information ν (u ^ 2) hνSq
  rw [Real.sqrt_sq hu, integral_map hR.aemeasurable measurable_nsq.aestronglyMeasurable] at hInfo
  rw [relayProbeInnovationKernel_eq_awgnMarg κ hm hu f]
  exact ⟨hFin, hInfo⟩

/-- The integrated innovation divergence is the centered probe power minus the
average probe information. This is the input to the conditional transport bound. -/
theorem relayProbeInnovation_integrated_divergence {F : Type*} [MeasurableSpace F]
    {n : ℕ} (ρ : Measure F) [IsProbabilityMeasure ρ] (κ : Kernel F (V n)) [IsMarkovKernel κ]
    {m : F → V n} (hm : Measurable m) {u : ℝ} (hu : 0 ≤ u)
    (hSq : ∀ᵐ f ∂ρ, Integrable (fun z => nsq (z - m f)) (κ f))
    (hRisk : Integrable (fun f => ∫ z, nsq (z - m f) ∂(κ f)) ρ)
    (hI : Integrable (fun f => awgnMI ((κ f).map (fun z => z - m f)) (u ^ 2)) ρ) :
    let D (f : F) := klDiv (relayProbeInnovationKernel κ m u f) (gam n 1)
    (∫⁻ f, D f ∂ρ) ≠ ⊤ ∧
      (∫⁻ f, D f ∂ρ).toReal =
        (u ^ 2 / 2) * (∫ f, ∫ z, nsq (z - m f) ∂(κ f) ∂ρ) -
          ∫ f, awgnMI ((κ f).map (fun z => z - m f)) (u ^ 2) ∂ρ := by
  let D (f : F) := klDiv (relayProbeInnovationKernel κ m u f) (gam n 1)
  let r (f : F) := ∫ z, nsq (z - m f) ∂(κ f)
  let I (f : F) := awgnMI ((κ f).map (fun z => z - m f)) (u ^ 2)
  let B (f : F) := (u ^ 2 / 2) * r f - I f
  have hB : Integrable B ρ := (hRisk.const_mul (u ^ 2 / 2)).sub hI
  have hCell : ∀ᵐ f ∂ρ, D f ≠ ⊤ ∧ (D f).toReal = B f := by
    filter_upwards [hSq] with f hf
    obtain ⟨hFin, hEq⟩ := relayProbeInnovationKernel_divergence_add_information κ hm hu f hf
    exact ⟨hFin, eq_sub_of_add_eq hEq⟩
  have hNN : 0 ≤ᵐ[ρ] B := hCell.mono fun f h => h.2 ▸ ENNReal.toReal_nonneg
  have hDensity : D =ᵐ[ρ] fun f => ENNReal.ofReal (B f) := by
    filter_upwards [hCell] with f hf
    rw [← hf.2, ENNReal.ofReal_toReal hf.1]
  change (∫⁻ f, D f ∂ρ) ≠ ⊤ ∧ (∫⁻ f, D f ∂ρ).toReal =
    (u ^ 2 / 2) * (∫ f, r f ∂ρ) - ∫ f, I f ∂ρ
  rw [lintegral_congr_ae hDensity]
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hB.aestronglyMeasurable hNN).2 hB, ?_⟩
  rw [← integral_eq_lintegral_of_nonneg_ae hNN hB.aestronglyMeasurable]
  change (∫ f, (u ^ 2 / 2) * r f - I f ∂ρ) = _
  rw [integral_sub (hRisk.const_mul _) hI, integral_const_mul]

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
