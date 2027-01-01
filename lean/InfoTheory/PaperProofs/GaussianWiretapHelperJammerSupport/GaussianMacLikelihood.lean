import InfoTheory.Known.GaussianAchievability
import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.GaussianPdfConvolution
import Lean.Util.CollectAxioms

/-! The conditional and joint Gaussian MAC likelihood scores. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

namespace InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational

open InfoTheory.Known.GaussianAchievability (gLLR continuous_gLLR pdf_mul_exp_gLLR)

/-- The Gaussian log likelihood for a competing input is normalized for every output. -/
theorem gaussian_input_likelihood_normalized {p s : ℝ} (hp : 0 ≤ p) (hs : 0 < s) (y : ℝ) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (gLLR s (p + s) x y)) ∂gaussianReal 0 p.toNNReal) = 1 := by
  have hT : 0 < p + s := by positivity
  let c := gaussianPDF 0 (p + s).toNNReal y
  have hc : c ≠ 0 := (gaussianPDF_pos _ (Real.toNNReal_pos.mpr hT).ne' _).ne'
  have hF : Measurable (fun x => ENNReal.ofReal (Real.exp (gLLR s (p + s) x y))) :=
    ((continuous_gLLR s (p + s)).comp (continuous_id.prodMk continuous_const)).measurable.exp.ennreal_ofReal
  have h (x : ℝ) : c * ENNReal.ofReal (Real.exp (gLLR s (p + s) x y)) = gaussianPDF x s.toNNReal y := by
    unfold c gaussianPDF
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), pdf_mul_exp_gLLR hs hT]
  apply (ENNReal.mul_right_inj hc gaussianPDF_ne_top).mp
  rw [← lintegral_const_mul _ hF, mul_one]
  simp_rw [h]
  exact lintegral_gaussian_pdf_convolution hp hs y

theorem scaled_gaussian_law {q : ℝ} (hq : 0 ≤ q) (b : ℝ) :
    (gaussianReal 0 q.toNNReal).map (fun j => b * j) = gaussianReal 0 (b ^ 2 * q).toNNReal := by
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  apply NNReal.eq
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hq, Real.coe_toNNReal _ (by positivity)]
  rfl

/-- The total received input is centered Gaussian of the sum variance. -/
theorem gaussian_mac_input_sum {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (b : ℝ) :
    ((gaussianReal 0 p.toNNReal).prod (gaussianReal 0 q.toNNReal)).map
      (fun z => z.1 + b * z.2) = gaussianReal 0 (p + b ^ 2 * q).toNNReal := by
  let μ := gaussianReal 0 p.toNNReal
  let ν := gaussianReal 0 (b ^ 2 * q).toNNReal
  have hSum : (μ.prod ν).map (fun z => z.1 + z.2) = gaussianReal 0 (p + b ^ 2 * q).toNNReal := by
    have hX : HasLaw (Prod.fst : ℝ × ℝ → ℝ) μ (μ.prod ν) := ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
    have hJ : HasLaw (Prod.snd : ℝ × ℝ → ℝ) ν (μ.prod ν) := ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
    have h := gaussianReal_add_gaussianReal_of_indepFun
      (indepFun_prod (μ := μ) (ν := ν) measurable_id measurable_id) hX hJ
    change (μ.prod ν).map (fun z => z.1 + z.2) = gaussianReal (0 + 0) _ at h
    simpa only [zero_add, Real.toNNReal_add hp (show 0 ≤ b ^ 2 * q by positivity)] using h
  have hScale : Measurable (fun j : ℝ => b * j) := measurable_const.mul measurable_id
  have hProd := Measure.map_prod_map μ (gaussianReal 0 q.toNNReal) measurable_id hScale
  rw [Measure.map_id, scaled_gaussian_law hq b] at hProd
  rw [← hSum, show μ.prod ν = _ from hProd,
    Measure.map_map (by fun_prop) (measurable_id.prodMap hScale)]
  rfl

/-- Bob's score when only the sender word competes. -/
def gaussianMacSenderScore (b s p : ℝ) (u : ℝ × ℝ × ℝ) : ℝ :=
  gLLR s (p + s) u.2.1 (u.1 - b * u.2.2)

/-- Bob's score when only the helper word competes. -/
def gaussianMacHelperScore (b s q : ℝ) (u : ℝ × ℝ × ℝ) : ℝ :=
  gLLR s (b ^ 2 * q + s) (b * u.2.2) (u.1 - u.2.1)

/-- Bob's score when both words compete, also Eve's joint likelihood score. -/
def gaussianMacJointScore (b s p q : ℝ) (u : ℝ × ℝ × ℝ) : ℝ :=
  gLLR s (p + b ^ 2 * q + s) (u.2.1 + b * u.2.2) u.1

theorem gaussian_mac_packing_normalized {p q s : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 < s) (b : ℝ) :
    (∀ y j, (∫⁻ x, ENNReal.ofReal (Real.exp (gaussianMacSenderScore b s p (y, x, j)))
      ∂gaussianReal 0 p.toNNReal) = 1) ∧
    (∀ y x, (∫⁻ j, ENNReal.ofReal (Real.exp (gaussianMacHelperScore b s q (y, x, j)))
      ∂gaussianReal 0 q.toNNReal) = 1) ∧
    (∀ y, (∫⁻ z, ENNReal.ofReal (Real.exp (gaussianMacJointScore b s p q (y, z)))
      ∂(gaussianReal 0 p.toNNReal).prod (gaussianReal 0 q.toNNReal)) = 1) := by
  refine ⟨fun y j => gaussian_input_likelihood_normalized hp hs (y - b * j), ?_, ?_⟩
  · intro y x
    unfold gaussianMacHelperScore
    let F := fun a => ENNReal.ofReal (Real.exp (gLLR s (b ^ 2 * q + s) a (y - x)))
    have hF : Measurable F := ((continuous_gLLR _ _).comp
      (continuous_id.prodMk continuous_const)).measurable.exp.ennreal_ofReal
    change (∫⁻ j, F (b * j) ∂gaussianReal 0 q.toNNReal) = 1
    rw [← lintegral_map hF (by fun_prop), scaled_gaussian_law hq b]
    exact gaussian_input_likelihood_normalized (by positivity) hs (y - x)
  · intro y
    unfold gaussianMacJointScore
    let F := fun a => ENNReal.ofReal (Real.exp (gLLR s (p + b ^ 2 * q + s) a y))
    have hF : Measurable F := ((continuous_gLLR _ _).comp
      (continuous_id.prodMk continuous_const)).measurable.exp.ennreal_ofReal
    change (∫⁻ z, F (z.1 + b * z.2) ∂(gaussianReal 0 p.toNNReal).prod (gaussianReal 0 q.toNNReal)) = 1
    rw [← lintegral_map hF (by fun_prop), gaussian_mac_input_sum hp hq b]
    exact gaussian_input_likelihood_normalized (by positivity) hs y

open Lean in
run_cmd do
  for decl in [``gaussian_input_likelihood_normalized, ``gaussian_mac_input_sum, ``gaussian_mac_packing_normalized] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational
