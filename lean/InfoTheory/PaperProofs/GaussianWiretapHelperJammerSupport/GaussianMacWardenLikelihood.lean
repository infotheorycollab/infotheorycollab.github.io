import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.GaussianMacLikelihood
import Lean.Util.CollectAxioms

/-! Eve's joint likelihood and the two marginal likelihoods used by resolvability. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

namespace InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational

open InfoTheory.Known.GaussianAchievability (gLLR continuous_gLLR pdf_mul_exp_gLLR)

/-- Sender-only likelihood after marginalizing the independent Gaussian helper. -/
def gaussianMacSenderMarginalScore (b s p q : ℝ) (y x : ℝ) : ℝ :=
  gLLR (b ^ 2 * q + s) (p + b ^ 2 * q + s) x y

/-- Helper-only likelihood after marginalizing the independent Gaussian sender. -/
def gaussianMacHelperMarginalScore (b s p q : ℝ) (y j : ℝ) : ℝ :=
  gLLR (p + s) (p + b ^ 2 * q + s) (b * j) y

private theorem gaussian_pdf_translate (x c y : ℝ) (v : ℝ≥0) :
    gaussianPDF (x + c) v y = gaussianPDF x v (y - c) := by
  simp only [gaussianPDF_def, gaussianPDFReal_def, sub_sub, add_comm c x]

private theorem gaussian_pdf_mul_exp_score {s S : ℝ} (hs : 0 < s) (hS : 0 < S) (a y : ℝ) :
    gaussianPDF 0 S.toNNReal y * ENNReal.ofReal (Real.exp (gLLR s S a y)) = gaussianPDF a s.toNNReal y := by
  simp only [gaussianPDF_def]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), pdf_mul_exp_gLLR hs hS]

/-- Averaging the joint Gaussian likelihood over the helper yields the exact
sender marginal at every Eve output and every fixed sender word. -/
theorem gaussian_mac_sender_marginal_likelihood {p q s : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 < s) (b y x : ℝ) :
    (∫⁻ j, ENNReal.ofReal (Real.exp (gaussianMacJointScore b s p q (y, x, j)))
      ∂gaussianReal 0 q.toNNReal) = ENNReal.ofReal (Real.exp (gaussianMacSenderMarginalScore b s p q y x)) := by
  let S := p + b ^ 2 * q + s
  have hS : 0 < S := by positivity
  let c := gaussianPDF 0 S.toNNReal y
  have hc : c ≠ 0 := (gaussianPDF_pos _ (Real.toNNReal_pos.mpr hS).ne' _).ne'
  let F := fun j => ENNReal.ofReal (Real.exp (gaussianMacJointScore b s p q (y, x, j)))
  have hF : Measurable F := ((continuous_gLLR s S).comp
    (by fun_prop : Continuous (fun j : ℝ => (x + b * j, y)))).measurable.exp.ennreal_ofReal
  apply (ENNReal.mul_right_inj hc gaussianPDF_ne_top).mp
  change c * (∫⁻ j, F j ∂gaussianReal 0 q.toNNReal) = _
  rw [← lintegral_const_mul _ hF]
  have hJoint (j : ℝ) : c * F j = gaussianPDF (b * j) s.toNNReal (y - x) := by
    change gaussianPDF 0 S.toNNReal y * ENNReal.ofReal (Real.exp (gLLR s S (x + b * j) y)) = _
    rw [gaussian_pdf_mul_exp_score hs hS, add_comm x (b * j), gaussian_pdf_translate]
  simp_rw [hJoint]
  rw [← lintegral_map (show Measurable (fun j : ℝ => gaussianPDF j s.toNNReal (y - x)) by fun_prop)
    (show Measurable (fun j : ℝ => b * j) by fun_prop), scaled_gaussian_law hq b,
    lintegral_gaussian_pdf_convolution (show 0 ≤ b ^ 2 * q by positivity) hs,
    show c * ENNReal.ofReal (Real.exp (gaussianMacSenderMarginalScore b s p q y x)) =
      gaussianPDF x (b ^ 2 * q + s).toNNReal y from gaussian_pdf_mul_exp_score (by positivity) hS x y]
  simpa only [zero_add] using (gaussian_pdf_translate 0 x y (b ^ 2 * q + s).toNNReal).symm

/-- Averaging the joint Gaussian likelihood over the sender yields the exact helper marginal. -/
theorem gaussian_mac_helper_marginal_likelihood {p q s : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 < s) (b y j : ℝ) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (gaussianMacJointScore b s p q (y, x, j)))
      ∂gaussianReal 0 p.toNNReal) = ENNReal.ofReal (Real.exp (gaussianMacHelperMarginalScore b s p q y j)) := by
  let S := p + b ^ 2 * q + s
  have hS : 0 < S := by positivity
  let c := gaussianPDF 0 S.toNNReal y
  have hc : c ≠ 0 := (gaussianPDF_pos _ (Real.toNNReal_pos.mpr hS).ne' _).ne'
  let F := fun x => ENNReal.ofReal (Real.exp (gaussianMacJointScore b s p q (y, x, j)))
  have hF : Measurable F := ((continuous_gLLR s S).comp
    (by fun_prop : Continuous (fun x : ℝ => (x + b * j, y)))).measurable.exp.ennreal_ofReal
  apply (ENNReal.mul_right_inj hc gaussianPDF_ne_top).mp
  change c * (∫⁻ x, F x ∂gaussianReal 0 p.toNNReal) = _
  rw [← lintegral_const_mul _ hF]
  have hJoint (x : ℝ) : c * F x = gaussianPDF x s.toNNReal (y - b * j) := by
    change gaussianPDF 0 S.toNNReal y * ENNReal.ofReal (Real.exp (gLLR s S (x + b * j) y)) = _
    rw [gaussian_pdf_mul_exp_score hs hS, gaussian_pdf_translate]
  simp_rw [hJoint]
  rw [lintegral_gaussian_pdf_convolution hp hs,
    show c * ENNReal.ofReal (Real.exp (gaussianMacHelperMarginalScore b s p q y j)) =
      gaussianPDF (b * j) (p + s).toNNReal y from gaussian_pdf_mul_exp_score (by positivity) hS (b * j) y]
  simpa only [zero_add] using (gaussian_pdf_translate 0 (b * j) y (p + s).toNNReal).symm

open Lean in
run_cmd do
  for decl in [``gaussian_mac_sender_marginal_likelihood, ``gaussian_mac_helper_marginal_likelihood] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational
