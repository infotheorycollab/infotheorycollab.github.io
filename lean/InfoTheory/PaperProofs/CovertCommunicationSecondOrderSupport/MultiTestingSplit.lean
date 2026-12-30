import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiTestingStrip

/-! A deterministic test splits a longitudinal threshold according to a
transverse strip. A deficit of strip mass buys a strict testing improvement. -/

open InfoTheory InfoTheory.Bridge Real MeasureTheory Filter
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

def multiSplit (l h a p : ℝ) :=
  stdNormalCDF (l-a) + (stdNormalCDF (h-a) - stdNormalCDF (l-a))*p

private theorem split_deriv (t q p a : ℝ) :
    HasDerivAt (fun d => multiSplit (t-q*d) (t+(1-q)*d) a p)
      (gaussianPdf1D 1 (t-a)*(p-q)) 0 := by
  have hd (b : ℝ) :
      HasDerivAt (fun d => stdNormalCDF (t+b*d-a)) (gaussianPdf1D 1 (t-a)*b) 0 := by
    have hi : HasDerivAt (fun d => t+b*d-a) b 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).const_mul b).const_add t).sub_const a
    have h := HasDerivAt.comp (h := fun d : ℝ => t+b*d-a) (0:ℝ) (multiTesting_cdf_deriv _) hi
    simpa only [Function.comp_def,mul_zero,add_zero] using h
  have h := (hd (-q)).add (((hd (1-q)).sub (hd (-q))).mul_const p)
  rw [show gaussianPdf1D 1 (t-a)*(p-q) = gaussianPdf1D 1 (t-a)*(-q) +
    (gaussianPdf1D 1 (t-a)*(1-q)-gaussianPdf1D 1 (t-a)*(-q))*p by ring]
  simp only [neg_mul,← sub_eq_add_neg] at h
  exact h

theorem multiSplit_calibrate (t s : ℝ) {p q : ℝ} (hp : p < q) :
    ∃ l h : ℝ, l < h ∧ stdNormalCDF t < multiSplit l h 0 q ∧
      multiSplit l h s p < stdNormalCDF (t-s) := by
  obtain ⟨r,hr,hr'⟩ := exists_between hp
  have h₁ := (split_deriv t r q 0).tendsto_slope_zero_right.eventually_const_lt
    (mul_pos (gaussianPdf1D_pos (by norm_num) _) (sub_pos.mpr hr'))
  have h₂ := (split_deriv t r p s).tendsto_slope_zero_right.eventually
    (gt_mem_nhds (mul_neg_of_pos_of_neg (gaussianPdf1D_pos (by norm_num) _) (sub_neg.mpr hr)))
  have hpos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,ha,hb⟩ := (hpos.and (h₁.and h₂)).exists
  change 0 < d at hd
  refine ⟨t-r*d,t+(1-r)*d,by linarith only [hd],?_,?_⟩
  · change 0 < d⁻¹ * (multiSplit (t-r*(0+d)) (t+(1-r)*(0+d)) 0 q -
      multiSplit (t-r*0) (t+(1-r)*0) 0 q) at ha
    have h := sub_pos.mp (pos_of_mul_pos_right ha (inv_pos.mpr hd).le)
    simpa [multiSplit] using h
  · change d⁻¹ * (multiSplit (t-r*(0+d)) (t+(1-r)*(0+d)) s p -
      multiSplit (t-r*0) (t+(1-r)*0) s p) < 0 at hb
    have h := sub_neg.mp (neg_of_mul_neg_right hb (inv_pos.mpr hd).le)
    simpa [multiSplit] using h

theorem multiSplit_mono {l h a b p q : ℝ} (hl : l ≤ h) (ha : a ≤ b)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : p ≤ q) :
    multiSplit l h b p ≤ multiSplit l h a q := by
  have h1 := mul_le_mul_of_nonneg_right (multiTesting_cdf_strict.monotone
    (show l-b ≤ l-a by linarith)) (sub_nonneg.mpr hp')
  have h2 := mul_le_mul_of_nonneg_right (multiTesting_cdf_strict.monotone
    (show h-b ≤ h-a by linarith)) hp
  have h3 := mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr (multiTesting_cdf_strict.monotone
    (show l-a ≤ h-a by linarith)))
  unfold multiSplit
  linarith only [h1,h2,h3]

end
open Lean in
run_cmd do
  for decl in [``multiSplit_calibrate,
      ``multiSplit_mono] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder

