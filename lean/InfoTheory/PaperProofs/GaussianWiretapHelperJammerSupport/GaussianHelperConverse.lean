import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.GaussianGarbling
import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.OperationalConverse
import Lean.Util.CollectAxioms

/-! The zero-capacity region for an arbitrary jointly Gaussian helper. -/

open InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory

noncomputable section

namespace InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational

open DirtyPaperWiretapCapacity (blockMutualInformation blockMutualInformation_ne_top noisyMessageLaw)
open RdpFisherWassersteinLaw (heatNoise heatNoise_conv)

variable {M : Type*} [MeasurableSpace M] {n : ℕ}

private def addNoise (μ : Measure (M × Block n)) (ν : Measure (Block n)) :
    Measure (M × Block n) :=
  (μ.prod ν).map (fun p => (p.1.1, p.1.2 + p.2))

private theorem addNoise_fst (μ : Measure (M × Block n)) (ν : Measure (Block n))
    [IsProbabilityMeasure ν] : (addNoise μ ν).fst = μ.fst := by
  change (addNoise μ ν).map Prod.fst = μ.map Prod.fst
  rw [addNoise, Measure.map_map measurable_fst (by fun_prop)]
  change (μ.prod ν).map (Prod.fst ∘ Prod.fst) = _
  rw [← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod]
  simp

private theorem addNoise_snd (μ : Measure (M × Block n)) (ν : Measure (Block n))
    [IsProbabilityMeasure ν] : (addNoise μ ν).snd = μ.snd ∗ ν := by
  change (addNoise μ ν).map Prod.snd = _
  rw [addNoise, Measure.map_map measurable_snd (by fun_prop), Measure.conv]
  change _ = ((μ.map Prod.snd).prod ν).map _
  rw [← Measure.map_id (μ := ν), Measure.map_prod_map _ _ measurable_snd measurable_id,
    Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Measure.map_id]
  rfl

private theorem addNoise_prod (ζ : Measure M) [SFinite ζ] (μ ν : Measure (Block n))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    addNoise (ζ.prod μ) ν = ζ.prod (μ ∗ ν) := by
  let add : Block n × Block n → Block n := fun p => p.1 + p.2
  have hadd : Measurable add := by fun_prop
  change ((ζ.prod μ).prod ν).map (fun p => (p.1.1, p.1.2 + p.2)) =
    ζ.prod ((μ.prod ν).map add)
  have hζ : (ζ.map id).prod ((μ.prod ν).map add) = ζ.prod ((μ.prod ν).map add) := by
    rw [Measure.map_id]
  rw [← hζ, Measure.map_prod_map _ _ measurable_id hadd, ← Measure.prodAssoc_prod,
    Measure.map_map (measurable_id.prodMap hadd) (MeasurableEquiv.measurable _)]
  rfl

private theorem addNoise_assoc (μ : Measure (M × Block n)) [SFinite μ] (ν ξ : Measure (Block n))
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ] :
    addNoise (addNoise μ ν) ξ = addNoise μ (ν ∗ ξ) := by
  let obs : (M × Block n) × Block n → M × Block n := fun p => (p.1.1, p.1.2 + p.2)
  let add : Block n × Block n → Block n := fun p => p.1 + p.2
  have hobs : Measurable obs := by fun_prop
  have hadd : Measurable add := by fun_prop
  change (((μ.prod ν).map obs).prod ξ).map obs =
    (μ.prod ((ν.prod ξ).map add)).map obs
  have hξ : ξ.map id = ξ := Measure.map_id
  rw [← hξ, Measure.map_prod_map _ _ hobs measurable_id,
    Measure.map_map hobs (hobs.prodMap measurable_id)]
  have hμ : μ.map id = μ := Measure.map_id
  rw [← hμ, Measure.map_prod_map _ _ measurable_id hadd, ← Measure.prodAssoc_prod,
    Measure.map_map hobs (measurable_id.prodMap hadd),
    Measure.map_map (hobs.comp (measurable_id.prodMap hadd)) (MeasurableEquiv.measurable _)]
  simp only [Measure.map_id]
  congr 1
  funext p
  change (p.1.1.1, p.1.1.2 + p.1.2 + p.2) = (p.1.1.1, p.1.1.2 + (p.1.2 + p.2))
  rw [add_assoc]

private theorem blockMutualInformation_addNoise_le (μ : Measure (M × Block n))
    (ν : Measure (Block n)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    blockMutualInformation (addNoise μ ν) ≤ blockMutualInformation μ := by
  have href : (addNoise μ ν).fst.prod (addNoise μ ν).snd = addNoise (μ.fst.prod μ.snd) ν := by
    rw [addNoise_fst, addNoise_snd, addNoise_prod]
  unfold blockMutualInformation
  rw [href]
  unfold addNoise
  calc
    _ ≤ klDiv (μ.prod ν) ((μ.fst.prod μ.snd).prod ν) := klDiv_map_le _ _ (by fun_prop)
    _ = klDiv μ (μ.fst.prod μ.snd) := by
      rw [← Measure.compProd_const, ← Measure.compProd_const]
      exact klDiv_compProd_left μ (μ.fst.prod μ.snd) (Kernel.const _ ν)

namespace Code

variable (code : Code n)

private theorem signalLaw_eq_addNoise (b : ℝ) :
    code.signalLaw b = addNoise code.senderLaw (code.helper.map (fun x => b • x)) := by
  unfold signalLaw transmissionLaw addNoise
  have hinput : code.senderLaw.map id = code.senderLaw := Measure.map_id
  rw [← hinput, Measure.map_prod_map _ _ measurable_id (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_id]
  rfl

private theorem messageObservation_eq_addNoise (b τ : ℝ) :
    code.messageObservation b τ =
      addNoise code.senderLaw ((code.helper.map (fun x => b • x)) ∗ heatNoise n (τ ^ 2)) := by
  letI : IsProbabilityMeasure (code.helper.map (fun x => b • x)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  rw [code.messageObservation_eq_noisy, code.signalLaw_eq_addNoise]
  change addNoise (addNoise code.senderLaw (code.helper.map (fun x => b • x)))
    (heatNoise n (τ ^ 2)) = _
  exact addNoise_assoc _ _ _

/-- In the zero-capacity region, independent fresh Gaussian noise and a fresh helper copy
garble the message/Eve observation into the message/Bob observation. -/
theorem gaussian_messageInformation_le_leakage (d τ : ℝ) (hτ : τ ^ 2 ≤ 1)
    (hd : 1 ≤ (1 + d) ^ 2) [IsGaussian code.helper] :
    blockMutualInformation (code.messageObservation (1 + d) 1) ≤ code.leakage τ := by
  let b : ℝ := 1 + d
  let s : ℝ := Real.sqrt (b ^ 2 - 1)
  let ζ := code.helper.map (fun x => s • x + (b - 1 - s) • (∫ y, y ∂code.helper))
  let η := ζ ∗ heatNoise n (1 - τ ^ 2)
  letI : IsProbabilityMeasure ζ :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hs : 1 + s ^ 2 = b ^ 2 := by
    rw [Real.sq_sqrt (sub_nonneg.mpr hd)]
    ring
  have hconv : (code.helper ∗ heatNoise n (τ ^ 2)) ∗ η =
      (code.helper.map (fun x => b • x)) ∗ heatNoise n 1 := by
    let ν := heatNoise n (τ ^ 2)
    let ξ := heatNoise n (1 - τ ^ 2)
    change (code.helper ∗ ν) ∗ (ζ ∗ ξ) = _
    calc
      _ = ((code.helper ∗ ν) ∗ ζ) ∗ ξ := (Measure.conv_assoc _ _ _).symm
      _ = (code.helper ∗ (ν ∗ ζ)) ∗ ξ := by rw [Measure.conv_assoc code.helper ν ζ]
      _ = (code.helper ∗ (ζ ∗ ν)) ∗ ξ := by rw [Measure.conv_comm ν ζ]
      _ = ((code.helper ∗ ζ) ∗ ν) ∗ ξ := by rw [Measure.conv_assoc code.helper ζ ν]
      _ = (code.helper ∗ ζ) ∗ (ν ∗ ξ) := Measure.conv_assoc _ _ _
      _ = _ := by
        have hnoise : ν ∗ ξ = heatNoise n 1 := by
          change heatNoise n (τ ^ 2) ∗ heatNoise n (1 - τ ^ 2) = _
          have ht : τ ^ 2 + (1 - τ ^ 2) = 1 := by ring
          rw [heatNoise_conv (sq_nonneg τ) (sub_nonneg.mpr hτ), ht]
        have hhelper : code.helper ∗ ζ = code.helper.map (fun x => b • x) :=
          gaussian_self_conv_affine code.helper b s hs
        rw [hnoise, hhelper]
  have hE : code.messageObservation 1 τ = addNoise code.senderLaw
      (code.helper ∗ heatNoise n (τ ^ 2)) := by
    rw [code.messageObservation_eq_addNoise]
    simp
  have hB : addNoise (code.messageObservation 1 τ) η = code.messageObservation b 1 := by
    rw [hE, addNoise_assoc, hconv, code.messageObservation_eq_addNoise, one_pow]
  change blockMutualInformation (code.messageObservation b 1) ≤
    blockMutualInformation (code.messageObservation 1 τ)
  rw [← hB]
  exact blockMutualInformation_addNoise_le _ _

end Code

/-- Theorem 3(1): the jointly Gaussian helper capacity is zero for both secrecy criteria
when the helper's gain magnitude is at least one at Bob and Eve has smaller noise. -/
theorem gaussian_capacity_zero (secrecy : Secrecy) (P Q d τ : ℝ) (hτ : τ ^ 2 ≤ 1)
    (hd : 0 ≤ d ∨ d ≤ -2) : capacity secrecy .gaussian P Q τ d = 0 := by
  have hd' : 1 ≤ (1 + d) ^ 2 := by
    rcases hd with hd | hd
    · nlinarith [sq_nonneg d]
    · nlinarith [mul_nonneg (show 0 ≤ -d by linarith) (show 0 ≤ -2 - d by linarith)]
  have hweak : capacity .weak .gaussian P Q τ d ≤ 0 := by
    rw [← ENNReal.ofReal_zero]
    apply weak_capacity_le_of_information_gap .gaussian le_rfl
    intro n code _ hcode
    letI : IsGaussian code.helper := hcode
    have h := ENNReal.toReal_mono
      (blockMutualInformation_ne_top (code.messageObservation 1 τ))
      (code.gaussian_messageInformation_le_leakage d τ hτ hd')
    rw [mul_zero]
    exact sub_nonpos.mpr h
  apply le_antisymm _ zero_le
  cases secrecy
  · exact hweak
  · exact (strong_capacity_le_weak .gaussian P Q τ d).trans hweak

/-- The zero-capacity clause of Theorem 3 in the manuscript's real units. -/
theorem real_gaussian_capacity_zero (secrecy : Secrecy) {P Q d τ : ℝ}
    (_hP : 0 < P) (_hQ : 0 < Q) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hd : 0 ≤ d ∨ d ≤ -2) : (capacity secrecy .gaussian P Q τ d).toReal = 0 := by
  have hτ : τ ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hτ0.le hτ1.le 2
  rw [gaussian_capacity_zero secrecy P Q d τ hτ hd, ENNReal.toReal_zero]

open Lean in
run_cmd do
  for decl in [``Code.gaussian_messageInformation_le_leakage, ``gaussian_capacity_zero, ``real_gaussian_capacity_zero] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational
