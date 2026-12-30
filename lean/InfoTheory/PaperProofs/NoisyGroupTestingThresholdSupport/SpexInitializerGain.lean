import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.InformationShape
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexSignedType

/-!
# Information gain in the ideal spatially coupled initializer

Use the displayed-negative probability as the Bernoulli parameter. At
remaining load t, a healthy receiver has negative probability r(t) when
the past is clear. In the infected case it is p. Multiplication by the
probability of that clear past yields the slope of accumulated information.
-/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Set
noncomputable section

def negativeProb (p t : ℝ) := p+(1-2*p)*Real.exp (-t)

def accumulated (p x t : ℝ) := Real.exp (t-x)*rowInformation p t

def gain (p x t : ℝ) := Real.exp (t-x)*binaryKL p (negativeProb p t)

theorem negativeProb_mem {p t : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2)) (ht : 0 ≤ t) :
    negativeProb p t ∈ Ioo (0:ℝ) 1 := by
  have h := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
    (by linarith [hp.2] : 0 ≤ 1-2*p)
  have h' := mul_nonneg (by linarith [hp.2] : 0 ≤ 1-2*p) (Real.exp_nonneg (-t))
  unfold negativeProb
  constructor <;> linarith [hp.1]

theorem accumulated_deriv {p x t : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2)) (ht : 0 ≤ t) :
    HasDerivAt (accumulated p x) (gain p x t) t := by
  let r := negativeProb p t
  have hr := negativeProb_mem hp ht
  have h1 : p < 1 := by linarith [hp.2]
  have hi : HasDerivAt (rowInformation p)
      (-(r-p)*(Real.log (1-r)-Real.log r)) t := rowInformation_hasDerivAt hp ht
  have he := (((hasDerivAt_id' t).sub_const x).exp).mul hi
  convert he using 1
  · rfl
  · change Real.exp (t-x)*binaryKL p r = Real.exp (t-x)*1*(binaryEntropy r-binaryEntropy p) +
      Real.exp (t-x)* (-(r-p)*(Real.log (1-r)-Real.log r))
    unfold binaryKL binaryEntropy
    rw [Real.log_div hp.1.ne' hr.1.ne',
      Real.log_div (sub_pos.mpr h1).ne' (sub_pos.mpr hr.2).ne']
    ring

theorem gain_continuous {p x : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2)) :
    ContinuousOn (gain p x) (Icc 0 x) := by
  intro t ht
  have hr := negativeProb_mem hp ht.1
  have h1 : p < 1 := by linarith [hp.2]
  apply ContinuousAt.continuousWithinAt
  have hu : ContinuousAt (negativeProb p) t := by unfold negativeProb; fun_prop
  have hv : ContinuousAt (fun y => 1-negativeProb p y) t := continuousAt_const.sub hu
  have ha := (continuousAt_const (y := p) |>.div hu hr.1.ne').log (div_pos hp.1 hr.1).ne'
  have hb := (continuousAt_const (y := 1-p) |>.div hv (sub_pos.mpr hr.2).ne').log
    (div_pos (sub_pos.mpr h1) (sub_pos.mpr hr.2)).ne'
  have hc : ContinuousAt (fun y : ℝ => Real.exp (y-x)) t := by fun_prop
  exact hc.mul
    (((continuousAt_const (y := p)).mul ha).add ((continuousAt_const (y := 1-p)).mul hb))

theorem accumulated_endpoints (p x : ℝ) : accumulated p x x - accumulated p x 0 =
    rowInformation p x := by
  have ht : rowInformation p 0 = 0 := by
    unfold rowInformation
    rw [neg_zero,Real.exp_zero,show p+(1-2*p)*1 = 1-p by ring]
    unfold binaryEntropy
    rw [sub_sub_cancel]
    ring
  simp [accumulated, ht]

end

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  for result in [``accumulated_deriv, ``gain_continuous, ``accumulated_endpoints] do
    let axs ← collectAxioms result
    let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
    unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
