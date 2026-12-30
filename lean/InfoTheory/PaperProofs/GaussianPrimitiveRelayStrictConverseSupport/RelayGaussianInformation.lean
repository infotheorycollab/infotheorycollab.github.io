import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.Pinning
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayConditionalDivergence

/-! A second-moment bound for conditional information after Gaussian smoothing. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- Log density of the isotropic Gaussian law with positive variance. -/
theorem log_gaussian_density {n : ℕ} {v : ℝ} (hv : 0 < v) (y : V n) :
    Real.log (gd v y) = -((n : ℝ) / 2) * Real.log (2 * Real.pi * v) - nsq y / (2 * v) := by
  unfold gd
  have hNorm : 0 < 2 * Real.pi * v := by positivity
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, one_div, Real.log_inv,
    Real.log_sqrt hNorm.le, Real.log_exp]
  ring

/-- The divergence to an independent Gaussian reference is finite and can be computed
from the output second moment. -/
theorem gaussian_output_joint_divergence {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → V n} (hX : Measurable X)
    {v : ℝ} (hv : 0 < v)
    (hInt : Integrable (fun p : Ω × V n => nsq (X p.1 + p.2)) (μ.prod (gam n 1))) :
    let T := fun p : Ω × V n => (p.1, X p.1 + p.2)
    let J := (μ.prod (gam n 1)).map T
    klDiv J (μ.prod (gam n v)) ≠ ⊤ ∧
      (klDiv J (μ.prod (gam n v))).toReal = (n : ℝ) / 2 * Real.log v +
        (∫ p : Ω × V n, nsq (X p.1 + p.2) ∂(μ.prod (gam n 1))) / (2 * v) - (n : ℝ) / 2 := by
  let ζ := μ.prod (gam n 1)
  let T (p : Ω × V n) := (p.1, X p.1 + p.2)
  let J := ζ.map T
  let Q := μ.prod (gam n v)
  let B := μ.prod (volume : Measure (V n))
  let f (p : Ω × V n) := ENNReal.ofReal (gd 1 (p.2 - X p.1))
  let g (p : Ω × V n) := ENNReal.ofReal (gd v p.2)
  have hT : Measurable T := measurable_fst.prodMk ((hX.comp measurable_fst).add measurable_snd)
  have hf : Measurable f := ((measurable_gd 1).comp (measurable_snd.sub (hX.comp measurable_fst))).ennreal_ofReal
  have hg : Measurable g := ((measurable_gd v).comp measurable_snd).ennreal_ofReal
  have hJd : J = B.withDensity f := by
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    have hFT : Measurable (fun p => F (T p)) := hF.comp hT
    rw [show J = ζ.map T from rfl, lintegral_map hF hT,
      lintegral_withDensity_eq_lintegral_mul _ hf hF, lintegral_prod _ hFT.aemeasurable]
    change (∫⁻ x, ∫⁻ z, F (x, X x + z) ∂(gam n 1) ∂μ) = ∫⁻ p, f p * F p ∂B
    have hProd : Measurable (fun p => f p * F p) := hf.mul hF
    rw [lintegral_prod _ hProd.aemeasurable]
    refine lintegral_congr fun x => ?_
    have hFx : Measurable (fun y : V n => F (x, y)) := hF.comp measurable_prodMk_left
    rw [lintegral_gam_shift_one (X x) hFx]
    exact lintegral_congr fun y => mul_comm _ _
  have hQd : Q = B.withDensity g := by
    unfold Q B g
    rw [gam_eq_withDensity hv, prod_withDensity_right (measurable_gd v).ennreal_ofReal]
  have hJB : J ≪ B := hJd.symm ▸ withDensity_absolutelyContinuous _ _
  have hgPos (p : Ω × V n) : 0 < g p := ENNReal.ofReal_pos.mpr (gd_pos hv _)
  have hAC : J ≪ Q := by
    rw [hQd]
    exact hJB.trans (withDensity_absolutelyContinuous' hg.aemeasurable (ae_of_all _ fun p => (hgPos p).ne'))
  have hfDeriv : J.rnDeriv B =ᵐ[B] f := by
    rw [hJd]
    exact Measure.rnDeriv_withDensity B hf
  have hgDeriv : Q.rnDeriv B =ᵐ[B] g := by
    rw [hQd]
    exact Measure.rnDeriv_withDensity B hg
  have hLLR : llr J Q =ᵐ[J] fun p =>
      (n : ℝ) / 2 * Real.log v + nsq p.2 / (2 * v) - nsq (p.2 - X p.1) / 2 := by
    filter_upwards [hJB hfDeriv, hJB hgDeriv, hJB (Measure.rnDeriv_mul_rnDeriv hAC)] with p hfp hgp hp
    simp only [Pi.mul_apply] at hp
    rw [hfp, hgp] at hp
    have hDiv : J.rnDeriv Q p = ENNReal.ofReal (gd 1 (p.2 - X p.1) / gd v p.2) := by
      rw [ENNReal.ofReal_div_of_pos (gd_pos hv p.2)]
      apply (ENNReal.eq_div_iff (hgPos p).ne' ENNReal.ofReal_ne_top).mpr
      simpa only [mul_comm] using hp
    unfold llr
    rw [hDiv, ENNReal.toReal_ofReal (div_nonneg (gd_pos zero_lt_one _).le (gd_pos hv _).le),
      Real.log_div (gd_pos zero_lt_one _).ne' (gd_pos hv _).ne', log_gd_one,
      log_gaussian_density hv, Real.log_mul (show 2 * Real.pi ≠ 0 by positivity) hv.ne']
    ring
  have hNoise : (fun p : Ω × V n => nsq (p.2 - X p.1)) ∘ T = fun p => nsq p.2 := by
    funext p
    simp [T]
  have hNoiseMeas : Measurable (fun p : Ω × V n => nsq (p.2 - X p.1)) :=
    measurable_nsq.comp (measurable_snd.sub (hX.comp measurable_fst))
  have iNoise : Integrable (fun p : Ω × V n => nsq (p.2 - X p.1)) J := by
    change Integrable (fun p : Ω × V n => nsq (p.2 - X p.1)) (ζ.map T)
    rw [integrable_map_measure hNoiseMeas.aestronglyMeasurable hT.aemeasurable, hNoise]
    exact integrable_nsq_gam_one.comp_snd μ
  have iOutput : Integrable (fun p : Ω × V n => nsq p.2) J :=
    (integrable_map_measure (measurable_nsq.comp measurable_snd).aestronglyMeasurable hT.aemeasurable).2 hInt
  have iLLR : Integrable (llr J Q) J :=
    (((integrable_const _).add (iOutput.div_const _)).sub (iNoise.div_const _)).congr hLLR.symm
  have hNoisePow : (∫ p : Ω × V n, nsq (p.2 - X p.1) ∂J) = (n : ℝ) := by
    rw [show J = ζ.map T from rfl, integral_map hT.aemeasurable hNoiseMeas.aestronglyMeasurable]
    change (∫ p, ((fun q : Ω × V n => nsq (q.2 - X q.1)) ∘ T) p ∂ζ) = _
    rw [hNoise, integral_prod _ (integrable_nsq_gam_one.comp_snd μ)]
    simp [integral_nsq_gam_one]
  have hOutputPow : (∫ p : Ω × V n, nsq p.2 ∂J) = ∫ p, nsq (X p.1 + p.2) ∂ζ :=
    integral_map hT.aemeasurable (measurable_nsq.comp measurable_snd).aestronglyMeasurable
  change klDiv J Q ≠ ⊤ ∧ _
  refine ⟨klDiv_ne_top hAC iLLR, ?_⟩
  rw [toReal_klDiv_of_measure_eq hAC (by simp), integral_congr_ae hLLR]
  let const (p : Ω × V n) := (n : ℝ) / 2 * Real.log v
  let out (p : Ω × V n) := nsq p.2 / (2 * v)
  let noise (p : Ω × V n) := nsq (p.2 - X p.1) / 2
  have iConst : Integrable const J := integrable_const _
  have iOut : Integrable out J := iOutput.div_const _
  have iNoiseScaled : Integrable noise J := iNoise.div_const _
  change (∫ p, (const + out - noise) p ∂J) = _
  rw [integral_sub' (iConst.add iOut) iNoiseScaled, integral_add' iConst iOut]
  dsimp [const, out, noise]
  rw [integral_div, integral_div, integral_const, probReal_univ, one_smul, hNoisePow, hOutputPow]

/-- For a finite label and side information from the original probability space, adding
fresh standard Gaussian noise bounds the conditional information by the output power. -/
theorem cmi_le_log_gaussian_output_power {Ω A ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A]
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → ι} {Z : Ω → A} {X : Ω → V n}
    (hW : Measurable W) (hZ : Measurable Z) (hX : Measurable X)
    {v : ℝ} (hv : 0 < v)
    (hInt : Integrable (fun p : Ω × V n => nsq (X p.1 + p.2)) (μ.prod (gam n 1)))
    (hPower : (∫ p : Ω × V n, nsq (X p.1 + p.2) ∂(μ.prod (gam n 1))) ≤ (n : ℝ) * v) :
    cmi (μ.prod (gam n 1)) (W ∘ Prod.fst) (fun p => X p.1 + p.2) (Z ∘ Prod.fst) ≤
      (n : ℝ) / 2 * Real.log v := by
  let ζ := μ.prod (gam n 1)
  let Y (p : Ω × V n) := X p.1 + p.2
  let T (p : Ω × V n) := (p.1, Y p)
  let J := ζ.map T
  let S (p : Ω) := (W p, Z p)
  let F (p : Ω × V n) := (S p.1, p.2)
  have hY : Measurable Y := (hX.comp measurable_fst).add measurable_snd
  have hT : Measurable T := measurable_fst.prodMk hY
  have hS : Measurable S := hW.prodMk hZ
  have hF : Measurable F := (hS.comp measurable_fst).prodMk measurable_snd
  obtain ⟨hFin, hExact⟩ := gaussian_output_joint_divergence hX hv hInt
  have hFullBound : (klDiv J (μ.prod (gam n v))).toReal ≤ (n : ℝ) / 2 * Real.log v := by
    change (klDiv J (μ.prod (gam n v))).toReal = _ at hExact
    rw [hExact]
    have hDiv := div_le_div_of_nonneg_right hPower (show 0 ≤ 2 * v from by positivity)
    have hCancel : ((n : ℝ) * v) / (2 * v) = (n : ℝ) / 2 := by field_simp [hv.ne']
    rw [hCancel] at hDiv
    linarith
  have hSide : ζ.map (S ∘ Prod.fst) = μ.map S := by
    rw [← Measure.map_map hS measurable_fst, show ζ = μ.prod (gam n 1) from rfl, Measure.map_fst_prod]
    simp
  have hReferenceMap : (μ.prod (gam n v)).map F = (μ.map S).prod (gam n v) := by
    change (μ.prod (gam n v)).map (Prod.map S id) = _
    rw [← Measure.map_prod_map _ _ hS measurable_id, Measure.map_id]
  have hData := klDiv_map_le J (μ.prod (gam n v)) hF
  rw [show J.map F = ζ.map (F ∘ T) from Measure.map_map hF hT, hReferenceMap, ← hSide] at hData
  have hFinite := ne_top_of_le_ne_top hFin hData
  exact (cmi_le_klDiv_independent_reference (hW.comp measurable_fst) (hZ.comp measurable_fst) hY
    (gam n v) hFinite).trans ((ENNReal.toReal_mono hFin hData).trans hFullBound)

/-- The AWGN information bound for a finite label with an arbitrary law on the original
probability space. The measurable input can depend on that entire space. -/
theorem mi_le_awgn_of_uniform_power {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → ι} {X : Ω → V n}
    (hW : Measurable W) (hX : Measurable X) {S : ℝ} (hS : 0 ≤ S)
    (hPow : ∀ x, nsq (X x) ≤ (n : ℝ) * S) :
    mi (μ.prod (gam n 1)) (W ∘ Prod.fst) (fun p => X p.1 + p.2) ≤
      (n : ℝ) / 2 * Real.log (1 + S) := by
  let ζ := μ.prod (gam n 1)
  let Y (p : Ω × V n) := X p.1 + p.2
  let A (p : Ω × V n) := nsq (X p.1)
  let B (p : Ω × V n) := nsq p.2
  let C (p : Ω × V n) := dot (X p.1) p.2
  have hY : Measurable Y := (hX.comp measurable_fst).add measurable_snd
  have hLabel : Measurable (W ∘ (Prod.fst : Ω × V n → Ω)) := hW.comp measurable_fst
  have iA : Integrable A ζ := by
    refine (integrable_const ((n : ℝ) * S)).mono'
      (measurable_nsq.comp (hX.comp measurable_fst)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    change |nsq (X p.1)| ≤ _
    rw [abs_of_nonneg (nsq_nonneg _)]
    exact hPow p.1
  have iB : Integrable B ζ := integrable_nsq_gam_one.comp_snd μ
  have iC : Integrable C ζ := ((iA.add iB).div_const 2).mono'
    (measurable_dot.comp ((hX.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
    (ae_of_all _ fun p => by change |dot (X p.1) p.2| ≤ _; exact abs_dot_le _ _)
  have eA : ∫ p, A p ∂ζ ≤ (n : ℝ) * S := by
    simpa using integral_mono iA (integrable_const ((n : ℝ) * S)) fun p => hPow p.1
  have eB : ∫ p, B p ∂ζ = (n : ℝ) := by
    rw [integral_prod _ iB]
    simp [B, integral_nsq_gam_one]
  have eC : ∫ p, C p ∂ζ = 0 := by
    rw [integral_prod _ iC]
    simp [C, integral_dot_const_gam_one]
  have hYsq : (fun p => nsq (Y p)) = A + (fun p => 2 * C p) + B := funext fun p => nsq_add (X p.1) p.2
  have iY : Integrable (fun p => nsq (Y p)) ζ := by
    rw [hYsq]
    exact (iA.add (iC.const_mul _)).add iB
  have eY : (∫ p, nsq (Y p) ∂ζ) ≤ (n : ℝ) * (1 + S) := by
    rw [hYsq, integral_add' (iA.add (iC.const_mul 2)) iB, integral_add' iA (iC.const_mul 2),
      integral_const_mul, eB, eC]
    linarith only [eA]
  have hInfo := cmi_le_log_gaussian_output_power hW (measurable_const (a := ())) hX
    (show 0 < 1 + S from by linarith) iY eY
  have hCond : condEnt ζ (W ∘ Prod.fst) (fun p => (Y p, ())) = condEnt ζ (W ∘ Prod.fst) Y :=
    le_antisymm (condEnt_le_comp (g := Prod.fst) hLabel (hY.prodMk measurable_const) measurable_fst)
      (condEnt_le_comp (g := fun y => (y, ())) hLabel hY (measurable_id.prodMk measurable_const))
  change condEnt ζ (W ∘ Prod.fst) (fun _ => ()) - condEnt ζ (W ∘ Prod.fst) (fun p => (Y p, ())) ≤ _ at hInfo
  rw [hCond] at hInfo
  exact hInfo

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
