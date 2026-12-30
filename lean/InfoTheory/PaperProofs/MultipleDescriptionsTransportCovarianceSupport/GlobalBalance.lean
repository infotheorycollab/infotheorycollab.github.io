import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.GlobalCells
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Global
open Real Set Filter Topology


lemma spread {m w d : ℝ} (hw : 0 ≤ w) (hd : w ≤ d) (hm : m ≤ 1/2)
    (hq : d < m*(1-m)) : balanced m d ≤ balanced m w := by
  let f := fun t => -(2 * binaryEntropy m -
    (negPLogP (1-m-t) + negPLogP t + negPLogP t + negPLogP (m-t)))
  suffices f w ≤ f d by simpa only [f,balanced_eq,neg_le_neg_iff] using this
  apply increasing hd
  · have h := mass_cont
    unfold f
    fun_prop
  intro x hx
  have hp : 0 < x := hw.trans_lt hx.1
  have hv : 0 < m-x := by nlinarith [hx.2, sq_nonneg m]
  have hu : 0 < 1-m-x := by linarith
  have dx := hasDerivAt_id' x
  refine ⟨_, ((((mass_der (dx.const_sub (1-m)) hu).add (mass_der dx hp)).add
    (mass_der dx hp)).add (mass_der (dx.const_sub m) hv) |>.const_sub (2*binaryEntropy m)).neg, ?_⟩
  have kl := Real.log_le_log (by positivity : 0 < x*x)
    (show x*x ≤ (1-m-x)*(m-x) by nlinarith [hx.2])
  rw [Real.log_mul hp.ne' hp.ne', Real.log_mul hu.ne' hv.ne'] at kl
  field_simp [Real.log_pos (by norm_num : (1:ℝ)<2)]
  linarith

lemma marginal {a b w : ℝ} (hab : a ≤ b) (hb : b ≤ 1/2)
    (hw : 0 ≤ w) (hq : w < a*(1-a)) : balanced a w ≤ balanced b w := by
  let f := fun t => 2 * binaryEntropy t -
    (negPLogP (1-t-w) + negPLogP w + negPLogP w + negPLogP (t-w))
  suffices f a ≤ f b by simpa only [f,balanced_eq,neg_le_neg_iff] using this
  apply increasing hab
  · have h := mass_cont
    unfold f binaryEntropy
    fun_prop
  intro x hx
  have hq' : w < x*(1-x) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.1.le) (show 0 ≤ 1-x-a by linarith [hx.2])]
  have hv : 0 < x-w := by nlinarith [sq_nonneg x]
  have hp : 0 < x := by linarith
  have hm : x < 1 := by linarith [hx.2]
  have hu : 0 < 1-x-w := by linarith [hx.2]
  have dx := hasDerivAt_id' x
  refine ⟨_, ((bin_der dx hp hm).const_mul 2).sub
    ((((mass_der ((dx.const_sub 1).sub_const w) hu).add_const (negPLogP w)).add_const
    (negPLogP w)).add (mass_der (dx.sub_const w) hv)), ?_⟩
  have kg : (1-x-w)*(x*x) ≤ (x-w)*((1-x)*(1-x)) := by
    linarith only [mul_nonneg (show 0 ≤ 1-2*x by linarith [hx.2]) (sub_nonneg.mpr hq'.le)]
  have kl := Real.log_le_log (by positivity) kg
  have ht := (sub_pos.mpr hm).ne'
  rw [Real.log_mul hu.ne' (by positivity),Real.log_mul hp.ne' hp.ne',
    Real.log_mul hv.ne' (mul_ne_zero ht ht),Real.log_mul ht ht] at kl
  field_simp [Real.log_pos (by norm_num : (1:ℝ)<2)]
  linarith

open Lean in
run_cmd do
  for n in #[``spread, ``marginal] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Global
end
