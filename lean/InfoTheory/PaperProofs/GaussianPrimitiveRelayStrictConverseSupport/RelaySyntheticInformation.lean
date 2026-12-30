import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelaySyntheticConditional
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeInnovationIndependence
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeConditionalProjectionData
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayGaussianInformation

/-! The synthetic receiver's conditional information cost after observing the relay output. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

/-- The linear estimator of the actual codeword from the relay output has error
power at most `n/(1+S)` under any finite input prior. -/
theorem relayLinearResidual_power [NeZero M] {S : ℝ} (hS : 0 ≤ S)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let μ := priorLaw n π
    let R (p : Fin M × V n × V n) :=
      c.x p.1 - (Real.sqrt S / (1 + S)) • c.Z S p
    Integrable (fun p => nsq (R p)) μ ∧ (∫ p, nsq (R p) ∂μ) ≤ (n : ℝ) / (1 + S) := by
  let Ω := Fin M × V n × V n
  let γ := gam n 1
  let μ := priorLaw n π
  let X (p : Ω) := c.x p.1
  let G (p : Ω) := p.2.1
  let coef := Real.sqrt S / (1 + S)
  let R (p : Ω) := X p - coef • c.Z S p
  let r := 1 - coef * Real.sqrt S
  have hX : Measurable X := (measurable_of_finite c.x).comp measurable_fst
  have hG : Measurable G := measurable_fst.comp measurable_snd
  have iX : Integrable (fun p => nsq (X p)) μ := by
    refine (integrable_const (n : ℝ)).mono' (measurable_nsq.comp hX).aestronglyMeasurable ?_
    exact ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (nsq_nonneg _)]
      exact c.hpow p.1
  have hXG : μ.map (fun p => (X p, G p)) = (π.map c.x).prod γ := by
    change (π.prod (γ.prod γ)).map (Prod.map c.x Prod.fst) = _
    rw [← Measure.map_prod_map _ _ (measurable_of_finite c.x) measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hXm : μ.map X = π.map c.x := by
    have h := congrArg (fun P : Measure (V n × V n) => P.map Prod.fst) hXG
    rw [Measure.map_map measurable_fst (hX.prodMk hG), Measure.map_fst_prod, measure_univ,
      one_smul] at h
    exact h
  have hGm : μ.map G = γ := by
    have h := congrArg (fun P : Measure (V n × V n) => P.map Prod.snd) hXG
    haveI : IsProbabilityMeasure (π.map c.x) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_of_finite c.x).aemeasurable).2 inferInstance
    rw [Measure.map_map measurable_snd (hX.prodMk hG), Measure.map_snd_prod, measure_univ,
      one_smul] at h
    exact h
  have iG : Integrable (fun p => nsq (G p)) μ :=
    (integrable_map_measure measurable_nsq.aestronglyMeasurable hG.aemeasurable).1
      (hGm.symm ▸ integrable_nsq_gam_one)
  have hCross : (∫ p, dot (X p) (G p) ∂μ) = 0 :=
    integral_dot_eq_zero_of_gaussian_product hX hG iX (by rw [hXm]; exact hXG)
  have hXSq : (∫ p, nsq (X p) ∂μ) ≤ n := by
    have h := integral_mono iX (integrable_const (n : ℝ)) (fun p : Ω => c.hpow p.1)
    simpa using h
  have hGSq : (∫ p, nsq (G p) ∂μ) = n := by
    rw [← integral_map hG.aemeasurable measurable_nsq.aestronglyMeasurable, hGm,
      integral_nsq_gam_one]
  have hR (p : Ω) : R p = r • X p - coef • G p := by
    funext i
    simp only [R, RelayCode.Z, X, G, r, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have i₀ : Integrable (fun p => nsq (r • X p)) μ := by
    simp_rw [nsq_smul]
    exact iX.const_mul _
  have i₁ : Integrable (fun p => nsq (coef • G p)) μ := by
    simp_rw [nsq_smul]
    exact iG.const_mul _
  change Integrable (fun p => nsq (R p)) μ ∧ (∫ p, nsq (R p) ∂μ) ≤ _
  refine ⟨(integrable_square_sub ((measurable_const (a := r)).smul hX)
    ((measurable_const (a := coef)).smul hG) i₀ i₁).congr
      (ae_of_all _ fun p => (congrArg nsq (hR p)).symm), ?_⟩
  have iDot : Integrable (fun p => dot (X p) (G p)) μ :=
    integrable_dot_of_square hX hG iX iG
  have hSq (p : Ω) :
      nsq (R p) = r ^ 2 * nsq (X p) - 2 * r * coef * dot (X p) (G p) + coef ^ 2 * nsq (G p) := by
    rw [hR, nsq_sub, nsq_smul, nsq_smul, dot_smul_left, dot_smul_right]
    ring
  let sx (p : Ω) := r ^ 2 * nsq (X p)
  let sc (p : Ω) := (2 * r * coef) * dot (X p) (G p)
  let sg (p : Ω) := coef ^ 2 * nsq (G p)
  have isx : Integrable sx μ := iX.const_mul _
  have isc : Integrable sc μ := iDot.const_mul _
  have isg : Integrable sg μ := iG.const_mul _
  have hIntegral : (∫ p, sx p - sc p + sg p ∂μ) =
      (∫ p, sx p ∂μ) - (∫ p, sc p ∂μ) + (∫ p, sg p ∂μ) := by
    calc
      _ = (∫ p, sx p - sc p ∂μ) + ∫ p, sg p ∂μ := integral_add (isx.sub isc) isg
      _ = _ := by rw [integral_sub isx isc]
  simp_rw [hSq]
  change (∫ p, sx p - sc p + sg p ∂μ) ≤ _
  rw [hIntegral]
  dsimp only [sx, sc, sg]
  rw [integral_const_mul,
    integral_const_mul, hCross, integral_const_mul, hGSq, mul_zero, sub_zero]
  calc
    _ ≤ r ^ 2 * (n : ℝ) + coef ^ 2 * n :=
      add_le_add (mul_le_mul_of_nonneg_left hXSq (sq_nonneg r)) le_rfl
    _ = _ := by
      have h1 : 0 < 1 + S := by linarith
      have hr : r = 1 / (1 + S) := by
        dsimp [r, coef]
        rw [div_mul_eq_mul_div, Real.mul_self_sqrt hS]
        field_simp [h1.ne']
        <;> ring
      rw [hr]
      dsimp [coef]
      simp only [div_pow, one_pow, Real.sq_sqrt hS]
      field_simp [h1.ne']
      <;> ring

set_option maxHeartbeats 500000 in
/-- The additional normalized information carried by the synthetic observation
given the relay output is bounded by the Gaussian channel with residual power
`1/(1+S)`. The input is the true transmitted vector. -/
theorem relaySynthetic_conditionalInformation_B [NeZero M] {S : ℝ}
    (hS : 0 ≤ S) {w : ℝ} (hw : 0 < w) (hn : 0 < n)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let P := relaySyntheticLaw n π
    let X (p : (Fin M × V n × V n) × V n) := c.codewordLabel p.1.1
    let Z (p : (Fin M × V n × V n) × V n) := c.Z S p.1
    (1 / (n : ℝ)) * cmi P X (c.relaySyntheticB S w) Z ≤
      (1 / 2 : ℝ) * Real.log (1 + w * S / (1 + S)) := by
  let Ω₀ := Fin M × V n × V n
  let Ω := Ω₀ × V n
  let μ := priorLaw n π
  let γ := gam n 1
  let P := relaySyntheticLaw n π
  let X₀ (p : Ω₀) := c.codewordLabel p.1
  let Z₀ := c.Z S
  let X := X₀ ∘ (Prod.fst : Ω → Ω₀)
  let Z := Z₀ ∘ (Prod.fst : Ω → Ω₀)
  let B := c.relaySyntheticB S w
  let coef := Real.sqrt S / (1 + S)
  let R (p : Ω₀) := c.x p.1 - coef • Z₀ p
  let Y (p : Ω₀) := Real.sqrt (w * S) • R p
  let D (p : Ω) := Y p.1 + p.2
  let v := 1 + w * S / (1 + S)
  let r := 1 + w * Real.sqrt S * coef
  haveI : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (μ.prod γ))
  have hX₀ : Measurable X₀ := (measurable_of_finite c.codewordLabel).comp measurable_fst
  have hZ₀ : Measurable Z₀ := c.measurable_Z S
  have hX : Measurable X := hX₀.comp measurable_fst
  have hZ : Measurable Z := hZ₀.comp measurable_fst
  have hB : Measurable B := c.measurable_relaySyntheticB S w
  have hR : Measurable R := ((measurable_of_finite c.x).comp measurable_fst).sub
    ((measurable_const (a := coef)).smul hZ₀)
  have hY : Measurable Y := (measurable_const (a := Real.sqrt (w * S))).smul hR
  have hD : Measurable D := (hY.comp measurable_fst).add measurable_snd
  have hWS : 0 ≤ w * S := mul_nonneg hw.le hS
  have hS1 : 0 < 1 + S := by linarith
  have hv : 0 < v := by dsimp [v]; positivity
  have hWsqrt : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw
  obtain ⟨iR, hRpow⟩ := c.relayLinearResidual_power hS π
  have iY : Integrable (fun p => nsq (Y p)) μ := by
    simp_rw [Y, nsq_smul]
    exact iR.const_mul _
  have iG : Integrable (fun p : Ω => nsq p.2) P := integrable_nsq_gam_one.comp_snd μ
  have iD : Integrable (fun p => nsq (D p)) P :=
    integrable_square_add (hY.comp measurable_fst) measurable_snd (iY.comp_fst γ) iG
  have iCor : Integrable (fun p : Ω => dot (Y p.1) p.2) P :=
    integrable_dot_of_square (hY.comp measurable_fst) measurable_snd (iY.comp_fst γ) iG
  have hCor : (∫ p : Ω, dot (Y p.1) p.2 ∂P) = 0 := by
    change (∫ p : Ω, dot (Y p.1) p.2 ∂(μ.prod γ)) = 0
    rw [integral_prod _ iCor]
    simp [γ, integral_dot_const_gam_one]
  have hYpow : (∫ p : Ω, nsq (Y p.1) ∂P) ≤ (w * S) * ((n : ℝ) / (1 + S)) := by
    change (∫ p : Ω, nsq (Y p.1) ∂(μ.prod γ)) ≤ _
    rw [integral_prod _ (iY.comp_fst γ)]
    simp [Y, nsq_smul, Real.sq_sqrt hWS, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hRpow hWS
  have hGpow : (∫ p : Ω, nsq p.2 ∂P) = n := by
    change (∫ p : Ω, nsq p.2 ∂(μ.prod γ)) = n
    rw [integral_prod _ iG]
    simp [γ, integral_nsq_gam_one]
  have hPow : (∫ p, nsq (D p) ∂P) ≤ (n : ℝ) * v := by
    let sy (p : Ω) := nsq (Y p.1)
    let sc (p : Ω) := 2 * dot (Y p.1) p.2
    let sg (p : Ω) := nsq p.2
    have iy : Integrable sy P := iY.comp_fst γ
    have ic : Integrable sc P := iCor.const_mul 2
    have hIntegral : (∫ p, sy p + sc p + sg p ∂P) =
        (∫ p, sy p ∂P) + (∫ p, sc p ∂P) + (∫ p, sg p ∂P) := by
      calc
        _ = (∫ p, sy p + sc p ∂P) + ∫ p, sg p ∂P := integral_add (iy.add ic) iG
        _ = _ := by rw [integral_add iy ic]
    simp_rw [D, nsq_add]
    change (∫ p, sy p + sc p + sg p ∂P) ≤ _
    rw [hIntegral]
    dsimp only [sy, sc, sg]
    rw [integral_const_mul, hCor, mul_zero, add_zero, hGpow]
    calc
      _ ≤ (w * S) * ((n : ℝ) / (1 + S)) + n := add_le_add hYpow le_rfl
      _ = _ := by dsimp [v]; ring
  have hInfo : cmi P X D Z ≤ (n : ℝ) / 2 * Real.log v :=
    cmi_le_log_gaussian_output_power hX₀ hZ₀ hY hv iD hPow
  have hScale : Real.sqrt w * Real.sqrt (w * S) = w * Real.sqrt S := by
    rw [Real.sqrt_mul hw.le, ← mul_assoc, Real.mul_self_sqrt hw.le]
  have hBexpr (p : Ω) : B p = r • Z p + Real.sqrt w • D p := by
    funext i
    simp only [B, relaySyntheticB, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Z,
      Function.comp_apply, Z₀, D, Y, R, Pi.sub_apply, r]
    calc
      _ = (1 + w * Real.sqrt S * coef) * c.Z S p.1 i +
          (Real.sqrt w * Real.sqrt (w * S)) *
            (c.x p.1.1 i - coef * c.Z S p.1 i) + Real.sqrt w * p.2 i := by
        rw [hScale]
        ring
      _ = _ := by ring
  let F (p : V n × V n) := ((1 / Real.sqrt w) • (p.1 - r • p.2), p.2)
  let G (p : V n × V n) := (r • p.2 + Real.sqrt w • p.1, p.2)
  have hF : Measurable F := ((measurable_const (a := 1 / Real.sqrt w)).smul
    (measurable_fst.sub ((measurable_const (a := r)).smul measurable_snd))).prodMk measurable_snd
  have hG : Measurable G := (((measurable_const (a := r)).smul measurable_snd).add
    ((measurable_const (a := Real.sqrt w)).smul measurable_fst)).prodMk measurable_snd
  have hForward : (fun p => (B p, Z p)) = G ∘ (fun p => (D p, Z p)) := by
    funext p
    exact congrArg (fun z => (z, Z p)) (hBexpr p)
  have hBack : (fun p => (D p, Z p)) = F ∘ (fun p => (B p, Z p)) := by
    funext p
    change (D p, Z p) = ((1 / Real.sqrt w) • (B p - r • Z p), Z p)
    rw [hBexpr, add_sub_cancel_left, smul_smul, one_div_mul_cancel hWsqrt.ne', one_smul]
  have hEnt : condEnt P X (fun p => (B p, Z p)) = condEnt P X (fun p => (D p, Z p)) := by
    apply le_antisymm
    · have h := condEnt_le_comp (μ := P) hX (hB.prodMk hZ) hF
      rw [← hBack] at h
      exact h
    · have h := condEnt_le_comp (μ := P) hX (hD.prodMk hZ) hG
      rw [← hForward] at h
      exact h
  have hCmi : cmi P X B Z = cmi P X D Z := congrArg (fun h => condEnt P X Z - h) hEnt
  change (1 / (n : ℝ)) * cmi P X B Z ≤ (1 / 2 : ℝ) * Real.log v
  rw [hCmi]
  refine (mul_le_mul_of_nonneg_left hInfo (by positivity)).trans_eq ?_
  field_simp [(Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn) : (n : ℝ) ≠ 0)]
  <;> ring

/-- The probe conveys no additional codeword information once both the relay
output and synthetic observation are given. -/
theorem relaySynthetic_probe_given_relay_and_synthetic [NeZero M] (S t w : ℝ)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let P := relaySyntheticLaw n π
    let O (p : (Fin M × V n × V n) × V n) := (c.Z S p.1, c.relaySyntheticB S w p)
    let hO : Measurable O := ((c.measurable_Z S).comp measurable_fst).prodMk
      (c.measurable_relaySyntheticB S w)
    let X (p : (Fin M × V n × V n) × V n) := c.codewordLabel p.1.1
    let A (p : (Fin M × V n × V n) × V n) := c.relayProbe S t p.1
    X ⟂ᵢ[O, hO; P] A := by
  let Ω := (Fin M × V n × V n) × V n
  let B := V n × V n
  let W := Set.range c.x
  let P := relaySyntheticLaw n π
  let γ := gam n 1
  let O (p : Ω) : B := (c.Z S p.1, c.relaySyntheticB S w p)
  let X (p : Ω) : W := c.codewordLabel p.1.1
  let A (p : Ω) := c.relayProbe S t p.1
  let G (p : Ω) := p.1.2.2
  let T (p : Ω) := (O p, X p)
  let Q := P.map T
  let newProbe (p : B × V n) := Real.sqrt t • p.1.1 + p.2
  let η := (Kernel.id ×ₖ Kernel.const B γ).map newProbe
  let R (p : (B × W) × V n) := (p.1, newProbe (p.1.1, p.2))
  haveI : IsProbabilityMeasure P := inferInstanceAs
    (IsProbabilityMeasure ((priorLaw n π).prod γ))
  have hO : Measurable O :=
    ((c.measurable_Z S).comp measurable_fst).prodMk (c.measurable_relaySyntheticB S w)
  have hX : Measurable X :=
    (measurable_of_finite c.codewordLabel).comp (measurable_fst.comp measurable_fst)
  have hG : Measurable G := measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hT : Measurable T := hO.prodMk hX
  have hNew : Measurable newProbe :=
    ((measurable_const (a := Real.sqrt t)).smul (measurable_fst.comp measurable_fst)).add measurable_snd
  have hR : Measurable R := measurable_fst.prodMk
    (hNew.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hA : Measurable A := hNew.comp (hO.prodMk hG)
  haveI : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  haveI : IsMarkovKernel η := Kernel.IsMarkovKernel.map _ hNew
  have hQ : P.map (fun p => (T p, G p)) = Q.prod γ :=
    c.relaySynthetic_probeNoise_independent S w π
  have hRlaw : (Q.prod γ).map R = Q ⊗ₘ η.comap Prod.fst measurable_fst := by
    refine Measure.ext_of_lintegral _ fun L hL => ?_
    have hLR : Measurable (fun p => L (R p)) := hL.comp hR
    rw [lintegral_map hL hR, lintegral_prod _ hLR.aemeasurable, Measure.lintegral_compProd hL]
    refine lintegral_congr fun p => ?_
    have hLp : Measurable (fun a => L (p, a)) := hL.comp measurable_prodMk_left
    change (∫⁻ z, L (p, newProbe (p.1, z)) ∂γ) = ∫⁻ a, L (p, a) ∂η p.1
    rw [Kernel.map_apply _ hNew, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map hNew measurable_prodMk_left]
    exact (lintegral_map hLp (hNew.comp measurable_prodMk_left)).symm
  have hLaw : P.map (fun p => (T p, A p)) = Q ⊗ₘ η.comap Prod.fst measurable_fst := by
    change P.map (R ∘ fun p => (T p, G p)) = _
    rw [← Measure.map_map hR (hT.prodMk hG), hQ, hRlaw]
  let ρ := P.map O
  let κ := condDistrib X O P
  have hQdis : ρ ⊗ₘ κ = Q := compProd_map_condDistrib hO.aemeasurable hX.aemeasurable
  have hAssoc : Measurable (MeasurableEquiv.prodAssoc : (B × W) × V n ≃ᵐ B × W × V n) :=
    MeasurableEquiv.prodAssoc.measurable
  have hProd : P.map (fun p => (O p, X p, A p)) = ρ ⊗ₘ (κ ×ₖ η) := by
    change P.map (MeasurableEquiv.prodAssoc ∘ fun p => (T p, A p)) = _
    rw [← Measure.map_map hAssoc (hT.prodMk hA), hLaw, ← hQdis]
    exact compProd_state_independent_extension ρ κ η
  exact condIndepFun_of_product_disintegration P hO hX hA κ η hProd

set_option maxHeartbeats 500000 in
/-- Lemma 6(iii). The information paid by the actual synthetic observation and
probe is at most the relay-output information plus the Gaussian residual cost. -/
theorem relaySynthetic_information_cost [NeZero M] [NeZero K] {S : ℝ}
    (hS : 0 ≤ S) (t : ℝ) {w : ℝ} (hw : 0 < w) (hn : 0 < n)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let P := relaySyntheticLaw n π
    let X (p : (Fin M × V n × V n) × V n) := c.codewordLabel p.1.1
    let J (p : (Fin M × V n × V n) × V n) := c.J S p.1
    let Z (p : (Fin M × V n × V n) × V n) := c.Z S p.1
    let U (p : (Fin M × V n × V n) × V n) := (c.relayProbe S t p.1, c.relaySyntheticB S w p)
    (1 / (n : ℝ)) * cmi P X U J ≤
      (1 / (n : ℝ)) * cmi P X Z J + (1 / 2 : ℝ) * Real.log (1 + w * S / (1 + S)) := by
  let Ω := (Fin M × V n × V n) × V n
  let P := relaySyntheticLaw n π
  let X (p : Ω) := c.codewordLabel p.1.1
  let J (p : Ω) := c.J S p.1
  let Z (p : Ω) := c.Z S p.1
  let A (p : Ω) := c.relayProbe S t p.1
  let B := c.relaySyntheticB S w
  let U (p : Ω) := (A p, B p)
  let O (p : Ω) := (Z p, B p)
  haveI : IsProbabilityMeasure P := inferInstanceAs
    (IsProbabilityMeasure ((priorLaw n π).prod (gam n 1)))
  have hX : Measurable X := (measurable_of_finite c.codewordLabel).comp
    (measurable_fst.comp measurable_fst)
  have hJ : Measurable J := (c.measurable_J S).comp measurable_fst
  have hZ : Measurable Z := (c.measurable_Z S).comp measurable_fst
  have hA : Measurable A :=
    (((measurable_const (a := Real.sqrt t)).smul (c.measurable_Z S)).add
      (measurable_snd.comp measurable_snd)).comp measurable_fst
  have hB : Measurable B := c.measurable_relaySyntheticB S w
  have hO : Measurable O := hZ.prodMk hB
  have hU : Measurable U := hA.prodMk hB
  have hInd : X ⟂ᵢ[O, hO; P] A := c.relaySynthetic_probe_given_relay_and_synthetic S t w π
  have hKernel := (condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight hX hA hO).1 hInd.symm
  have hKernelPull := ae_of_ae_map (hO.prodMk hA).aemeasurable hKernel
  have hEntA : condEnt P X (fun p => (O p, A p)) = condEnt P X O := by
    unfold condEnt post
    apply congrArg Neg.neg
    apply integral_congr_ae
    filter_upwards [hKernelPull] with p hp
    have hK : condDistrib X (fun p => (O p, A p)) P (O p, A p) =
        (condDistrib X O P).prodMkRight (V n) (O p, A p) := hp
    rw [hK, Kernel.prodMkRight_apply]
  let E : ((V n × V n) × V n) ≃ᵐ ((V n × V n) × V n) :=
    (MeasurableEquiv.prodAssoc (α := V n) (β := V n) (γ := V n)).trans
      ((MeasurableEquiv.prodComm (α := V n) (β := V n × V n)).trans
        ((MeasurableEquiv.prodComm (α := V n) (β := V n)).prodCongr
          (MeasurableEquiv.refl (V n))))
  have hEO : E ∘ (fun p => (U p, Z p)) = fun p => (O p, A p) := rfl
  have hRelabel := condEnt_relabel_observation (μ := P) hX (hU.prodMk hZ) E
  rw [hEO] at hRelabel
  let F (p : (V n × V n) × V n) := (p.1, c.f p.2)
  have hF : Measurable F := measurable_fst.prodMk (c.hf.comp measurable_snd)
  have hUY : (fun p => (U p, J p)) = F ∘ (fun p => (U p, Z p)) := rfl
  have hLower := condEnt_le_comp (μ := P) hX (hU.prodMk hZ) hF
  rw [← hUY, ← hRelabel, hEntA] at hLower
  have hZJ : condEnt P X (fun p => (Z p, J p)) = condEnt P X Z := by
    let ZJ (p : Ω) := (Z p, J p)
    let append (z : V n) := (z, c.f z)
    have hZJm : Measurable ZJ := hZ.prodMk hJ
    have ha : Measurable append := measurable_id.prodMk c.hf
    have hDrop : Prod.fst ∘ ZJ = Z := rfl
    have hAppend : append ∘ Z = ZJ := rfl
    have hfwd := condEnt_le_comp (μ := P) hX hZJm (g := Prod.fst) measurable_fst
    have hrev := condEnt_le_comp (μ := P) hX hZ (g := append) ha
    rw [hDrop] at hfwd
    rw [hAppend] at hrev
    exact le_antisymm hfwd hrev
  have hOB : condEnt P X (fun p => (B p, Z p)) = condEnt P X O :=
    condEnt_relabel_observation (μ := P) hX hO MeasurableEquiv.prodComm
  have hChain : cmi P X U J ≤ cmi P X Z J + cmi P X B Z := by
    unfold cmi
    rw [hZJ, hOB]
    linarith only [hLower]
  calc
    (1 / (n : ℝ)) * cmi P X U J ≤ (1 / (n : ℝ)) * (cmi P X Z J + cmi P X B Z) :=
      mul_le_mul_of_nonneg_left hChain (by positivity)
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add le_rfl (c.relaySynthetic_conditionalInformation_B hS hw hn π)

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
