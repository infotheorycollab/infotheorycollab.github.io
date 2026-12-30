import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.Secant

/-! An elementary upper bound on the redundancy in the BZ comparison. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary
open Real Set MeasureTheory

def coeff (t : ℝ) := (log t)^2/2-log t+1
def eta (p : ℝ) := p*coeff p/log 2

lemma log_cost {p : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2)) :
    cost (c p) < (log p)^2/(2*log 2) := by
  have hcp := c_maps hp
  have hh := reciprocal_cont.mono
    (show Icc 0 (c p) ⊆ Ico (0:ℝ) 1 from fun _ h => ⟨h.1,h.2.trans_lt hcp.2⟩)
  rw [cost,c_substitution hp hh]
  have he : EqOn (fun t => reciprocal (c t)*slope t)
      (fun t => 1/t*slope t) (uIcc p (1/2)) := by
    rw [uIcc_of_le hp.2.le]
    intro t ht
    simp only [reciprocal,u_c (show t ∈ Icc (0:ℝ) (1/2) from ⟨hp.1.le.trans ht.1,ht.2⟩)]
  rw [intervalIntegral.integral_congr he]
  let g (x : ℝ) := 1/x*(-log x/log 2)
  have hn (t) (ht : t ∈ Icc p (1/2)) : t ≠ 0 := (hp.1.trans_le ht.1).ne'
  have hj : ContinuousOn (fun t : ℝ => 1/t) (Icc p (1/2)) :=
    continuousOn_const.div continuousOn_id hn
  have hg : ContinuousOn g (Icc p (1/2)) :=
    hj.mul ((continuousOn_id.log hn).neg.div_const _)
  have hh' := hg.intervalIntegrable_of_Icc (μ:=volume) hp.2.le
  refine lt_of_le_of_lt (intervalIntegral.integral_mono_on hp.2.le
    ((hj.mul (slope_cont hp)).intervalIntegrable_of_Icc hp.2.le) hh' ?_) ?_
  · intro t ht
    have ht' := hp.1.trans_le ht.1
    have hl := log_nonpos (show 0 ≤ 1-t by linarith [ht.2]) (by linarith)
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (by linarith : log (1-t)-log t ≤ -log t) ln2.le) (by positivity : 0 ≤ 1/t)
  · have hd (t : ℝ) (ht : t ∈ uIcc p (1/2)) :
        HasDerivAt (fun x => -(log x)^2/(2*log 2)) (g t) t := by
      rw [uIcc_of_le hp.2.le] at ht
      convert (((hasDerivAt_log (hn t ht)).pow 2).neg.div_const (2*log 2)) using 1
      unfold g
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hh',one_div,log_inv]
    have hz : 0 < (log 2)^2/(2*log 2) := div_pos (sq_pos_of_pos ln2) (by linarith [ln2])
    rw [neg_sq,neg_div,neg_div]
    linarith

theorem bz_low {p : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2)) : 1-BZ p < eta p := by
  rw [BZ_eq hp,c]
  have hn := (near_zero (Ioo_subset_Ioc_self hp)).2
  rw [one_div,log_inv] at hn
  unfold eta coeff
  have hl := mul_lt_mul_of_pos_left (log_cost hp) hp.1; unfold c at hl
  refine lt_of_eq_of_lt (show 1-(1-h p-p*cost (1-h p)) = h p+p*cost (1-h p) by ring) ?_
  refine (add_lt_add_of_le_of_lt hn hl).trans_eq ?_
  ring

open Lean in
run_cmd do
  for n in #[``coeff, ``eta, ``log_cost, ``bz_low] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary
end
