import InfoTheory.Known.Entropy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Global
open Real Set Filter Topology


def info (u z r v : ℝ) : ℝ :=
  binaryEntropy (v+z) + binaryEntropy (v+r) -
    (negPLogP u + negPLogP z + negPLogP r + negPLogP v)

def balanced (m w : ℝ) := info (1-m-w) w w (m-w)

lemma mass_cont : Continuous negPLogP := by
  have h : Continuous (fun p : ℝ => -p * log2 p) := by
    refine (Real.continuous_mul_log.neg.div_const (Real.log 2)).congr ?_
    intro p
    simp only [Pi.neg_apply,log2]
    ring
  unfold negPLogP
  exact Continuous.if_le continuous_const h continuous_id continuous_const
    (fun p hp => by simp [hp])

lemma mass_der {f : ℝ → ℝ} {a x : ℝ} (df : HasDerivAt f a x) (h : 0 < f x) :
    HasDerivAt (fun t => negPLogP (f t)) ((-log (f x)-1)*a/log 2) x := by
  refine (((hasDerivAt_negMulLog h.ne').comp x df).div_const (log 2)).congr_of_eventuallyEq ?_
  filter_upwards [df.continuousAt.eventually (lt_mem_nhds h)] with y hy
  exact Known.negPLogP_eq_negMulLog (le_of_lt hy)

lemma bin_der {f : ℝ → ℝ} {a x : ℝ} (df : HasDerivAt f a x) (h : 0 < f x) (h' : f x < 1) :
    HasDerivAt (fun t => binaryEntropy (f t)) ((log (1-f x)-log (f x))*a/log 2) x := by
  refine (((hasDerivAt_binEntropy h.ne' h'.ne).comp x df).div_const (log 2)).congr_of_eventuallyEq ?_
  filter_upwards [df.continuousAt.eventually (Ioo_mem_nhds h h')] with y hy
  exact Known.binaryEntropy_eq_binEntropy hy.1.le hy.2.le

lemma balanced_eq (m w : ℝ) : balanced m w =
    2 * binaryEntropy m - (negPLogP (1-m-w) + negPLogP w + negPLogP w + negPLogP (m-w)) := by
  simp [balanced,info,two_mul]

lemma bal_cont : Continuous (Function.uncurry balanced) := by
  have h := mass_cont
  unfold Function.uncurry balanced info binaryEntropy
  fun_prop

lemma increasing {a b : ℝ} {f : ℝ → ℝ} (h : a ≤ b) (hc : Continuous f)
    (hd : ∀ x ∈ Ioo a b, ∃ y, HasDerivAt f y x ∧ 0 ≤ y) : f a ≤ f b := by
  have hm : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..) hc.continuousOn
    · rw [interior_Icc]
      intro x hx
      obtain ⟨_,d,_⟩ := hd x hx
      exact d.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      obtain ⟨_,d,k⟩ := hd x hx
      rwa [d.deriv]
  exact hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

open Lean in
run_cmd do
  for n in #[``info, ``balanced, ``mass_cont, ``mass_der, ``bin_der, ``balanced_eq, ``bal_cont, ``increasing] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Global
end
