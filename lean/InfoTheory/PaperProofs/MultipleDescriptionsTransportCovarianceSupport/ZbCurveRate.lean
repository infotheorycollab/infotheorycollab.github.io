import InfoTheory.Known.Entropy
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.ZbCurveCubic

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.ZbCurve
open Set Filter Topology Parametric

def rate (x d : ℝ) :=
  2 - binaryEntropy x + 2 * binaryEntropy (x-d) -
    (negPLogP (1-x) + negPLogP d + negPLogP d + negPLogP (x-2*d))

def arg (d : ℝ) := opt (param d)
def base (d : ℝ) := rate (arg d) d
def curve (d : ℝ) := base (min d threshold)

lemma cont_mass : Continuous negPLogP := by
  have h : Continuous (fun p : ℝ => -p * log2 p) := by
    refine (Real.continuous_mul_log.neg.div_const (Real.log 2)).congr ?_
    intro p
    simp only [Pi.neg_apply,log2]
    ring
  unfold negPLogP
  exact Continuous.if_le continuous_const h continuous_id continuous_const
    (fun p hp => by simp [hp])

lemma cont_rate {f g : ℝ → ℝ} {x : ℝ} (a : ContinuousAt f x) (b : ContinuousAt g x) :
    ContinuousAt (fun u => rate (f u) (g u)) x := by
  have h : Continuous negPLogP := cont_mass
  unfold rate binaryEntropy
  fun_prop

lemma base_cont : ContinuousOn base (Icc 0 threshold) := by
  have h : ContinuousOn opt (Icc 1 endpoint) := by
    intro x hx
    have hp : 0 < x := by linarith [hx.1]
    exact ((z_der hp).continuousAt.add (dist_der hp).continuousAt).continuousWithinAt
  have hh : ContinuousOn arg (Icc 0 threshold) := h.comp param_cont fun _ => param_mem
  have hc : Continuous negPLogP := cont_mass
  unfold base rate binaryEntropy
  fun_prop

lemma base_D {t : ℝ} (ht : t ∈ Ioo 1 endpoint) : base (D t) = rate (p t) (D t) := by
  rw [base,arg,param_D ht,p_eq ht.1]

theorem curve_D {t : ℝ} (ht : t ∈ Ioo 1 endpoint) : curve (D t) = rate (p t) (D t) := by
  rw [curve,min_eq_left (D_maps ht).2.le,base_D ht]

theorem curve_zero : curve 0 = 2 := by
  have h : param 0 = 1 := by rw [← dist_one];exact param_left (left_mem_Icc.mpr ends.1.le)
  have hh : opt 1 = 0 := by norm_num [opt_rat, opt,z,dist_one]
  rw [curve,min_eq_left ends.2.1.le,base,arg,h,hh]
  norm_num [rate,binaryEntropy,negPLogP,log2]

lemma mass_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    negPLogP (a*b) = a*negPLogP b + b*negPLogP a := by
  simp only [negPLogP, if_neg (not_le.mpr ha), if_neg (not_le.mpr hb),
    if_neg (not_le.mpr (mul_pos ha hb)), log2, Real.log_mul ha.ne' hb.ne']
  ring

lemma base_end : base threshold = 1 := by
  have h : param threshold = endpoint := by
    rw [← dist_end]; exact param_left (right_mem_Icc.mpr ends.1.le)
  rw [base,arg,h,p_end,rate,Known.binaryEntropy_half]
  let a := 1/2-threshold
  let b := 1-a
  have ha : 0 < a := by unfold a;linarith [ends.2.2]
  have hb : 0 < b := by unfold b a;linarith [ends.2.1]
  have a2 : a*a = 1/2-2*threshold := by unfold a threshold; nlinarith [sq]
  have b2 : b*b = 1-1/2 := by unfold b a threshold; nlinarith [sq]
  have ab : a*b = threshold := by unfold b a threshold; nlinarith [sq]
  change 2-1+2*(negPLogP a + negPLogP b) -
    (negPLogP (1-1/2) + negPLogP threshold + negPLogP threshold + negPLogP (1/2-2*threshold)) = 1
  rw [← a2,← b2,← ab,mass_mul ha ha,mass_mul hb hb,mass_mul ha hb]
  unfold b
  ring

theorem curve_high {d : ℝ} (hd : threshold ≤ d) : curve d = 1 := by
  rw [curve,min_eq_right hd,base_end]

open Lean in
run_cmd do
  for n in #[``base_cont, ``curve_D, ``curve_zero, ``curve_high] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.ZbCurve
end
