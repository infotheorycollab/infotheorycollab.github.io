import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.Parametric
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.StructureStatistics
import InfoTheory.Bridge.ChannelCoding
import Mathlib.Analysis.Convex.Deriv

namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.EgCurve
open Parametric Set Real Filter Topology
noncomputable section

def psi (d : ℝ) := 2*binaryEntropy (1/2-d) -
  (negPLogP (1/2) + negPLogP d + negPLogP d + negPLogP (1/2-2*d))

def curve (d : ℝ) := 1 + psi (min d threshold)

def odds (d : ℝ) := (d / (1/2 + d)) * ((1/2 - d)/(1/2 - 2*d))

lemma threshold_sq : 4*threshold^2+4*threshold = 1 := by
  unfold threshold
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

lemma threshold_pos : 0 < threshold := by
  unfold threshold
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]

lemma threshold_lt : threshold < 1 / 4 := by nlinarith [threshold_sq]

theorem psi_zero : psi 0 = 1 := by
  have h : negPLogP (1/2) = 1/2 := by
    unfold negPLogP log2
    rw [ite_eq_right (by norm_num), Real.log_div (by norm_num) (by norm_num),Real.log_one]
    field_simp [ne_of_gt (Real.log_pos (by norm_num : (1:ℝ)<2))]
    <;> ring
  have hz : negPLogP 0 = 0 := by simp [negPLogP]
  norm_num [psi,Known.binaryEntropy_half,h,hz]

theorem psi_end : psi threshold = 0 := by
  let a := 1/2 - threshold
  let b := 1 - a
  have ha : 0 ≤ a := by unfold a; linarith [threshold_lt]
  have hb : 0 ≤ b := by unfold b a; linarith [threshold_pos]
  have he : b*b = 1/2 := by unfold b a; nlinarith [threshold_sq]
  have hf : a*b = threshold := by unfold b a; nlinarith [threshold_sq]
  have hg : a*a = 1/2 - 2*threshold := by unfold a; nlinarith [threshold_sq]
  have h₁ := Bridge.negPLogP_mul hb hb
  have h₂ := Bridge.negPLogP_mul ha hb
  have h₃ := Bridge.negPLogP_mul ha ha
  rw [he] at h₁
  rw [hf] at h₂
  rw [hg] at h₃
  change 2*(negPLogP a + negPLogP b) - _ = 0
  rw [h₁,h₂,h₃]
  unfold b
  ring

theorem psi_cont : ContinuousOn psi (Icc 0 threshold) := by
  have hn := Structure.entropy_cont
  unfold psi binaryEntropy
  fun_prop

lemma npl_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt negPLogP ((-Real.log x - 1)/Real.log 2) x := by
  refine ((Real.hasDerivAt_negMulLog hx.ne').div_const (Real.log 2)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  exact Known.negPLogP_eq_negMulLog (le_of_lt hy)

lemma psi_deriv {x : ℝ} (hx : x ∈ Ioc 0 threshold) :
    HasDerivAt psi (2 / Real.log 2 * Real.log (odds x)) x := by
  have hx₀ := hx.1
  have hx₁ : 0 < 1/2 - x := by linarith [hx.2,threshold_lt]
  have hx₂ : 0 < 1/2 + x := by linarith
  have hx₃ : 0 < 1/2 - 2*x := by linarith [hx.2,threshold_lt]
  have h₁ := (npl_deriv hx₁).comp x ((hasDerivAt_id' x).const_sub (1/2))
  have h₂ := (npl_deriv hx₂).comp x ((hasDerivAt_id' x).const_add (1/2))
  have h₃ := (npl_deriv hx₃).comp x (((hasDerivAt_id' x).const_mul 2).const_sub (1/2))
  have he := ((h₁.add h₂).const_mul 2).sub
    ((((hasDerivAt_const x (negPLogP (1/2))).add (npl_deriv hx₀)).add (npl_deriv hx₀)).add h₃)
  convert he using 1
  · funext t
    simp only [psi,binaryEntropy,Function.comp_apply,Pi.add_apply,Pi.sub_apply]
    rw [show 1-(1/2-t) = 1/2+t by ring]
  · rw [odds,Real.log_mul (div_pos hx₀ hx₂).ne' (div_pos hx₁ hx₃).ne',
      Real.log_div hx₀.ne' hx₂.ne',Real.log_div hx₁.ne' hx₃.ne']
    ring

end
run_cmd do
  for result in [``psi,``curve,``odds,``threshold_sq,``threshold_pos,``threshold_lt,``psi_zero,
      ``psi_end,``psi_cont,``npl_deriv,``psi_deriv] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.EgCurve
