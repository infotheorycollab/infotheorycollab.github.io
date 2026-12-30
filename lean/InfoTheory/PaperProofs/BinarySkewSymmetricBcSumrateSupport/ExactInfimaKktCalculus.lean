import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaResiduals

/-! # The scalar derivatives used in the KKT interval certificates -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory

private noncomputable def likelihoodMass (p t : ℝ) : ℝ := (1 - p) * t + p * (1 - t)

private theorem likelihoodMass_pos {p t : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 < likelihoodMass p t :=
  (convex_Ioo 0 1 ht ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩ (sub_nonneg.mpr hp.2) hp.1 (by ring)).1

private theorem likelihoodMass_hasDerivAt (p t : ℝ) :
    HasDerivAt (likelihoodMass p) (1 - 2 * p) t := by
  have hFlip : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := (hasDerivAt_id t).const_sub 1
  exact (((hasDerivAt_id t).const_mul (1 - p)).add (hFlip.const_mul p)).congr_deriv (by ring)

private theorem entropySummand_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt negPLogP (-(Real.log x + 1) / Real.log 2) x := by
  have h := (Real.hasDerivAt_negMulLog hx.ne').div_const (Real.log 2)
  refine (h.congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  rw [negPLogP, ite_eq_right hy.not_ge, log2, Real.negMulLog]
  ring

private noncomputable def kktScalarSlope (p t : ℝ) : ℝ :=
  (1 - p) * log2 t - p * log2 (1 - t) - (1 - 2 * p) * log2 (likelihoodMass p t)

private theorem phi_one_hasDerivAt_ordinary (p t : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => phi_1 x (1 - x) p) (kktScalarSlope p t) t := by
  have hFlip : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := (hasDerivAt_id t).const_sub 1
  have hQ := (entropySummand_hasDerivAt (likelihoodMass_pos hp ht)).comp t (likelihoodMass_hasDerivAt p t)
  have hT := (entropySummand_hasDerivAt ht.1).const_mul (1 - p)
  have hTC := ((entropySummand_hasDerivAt (sub_pos.mpr ht.2)).comp t hFlip).const_mul p
  refine (hQ.sub (hT.add hTC)).congr_deriv ?_
  unfold kktScalarSlope log2
  ring

/-- This is the `iv_phi_p` derivative of the likelihood-coordinate kernel. -/
theorem phi_one_hasDerivAt_likelihood (p t : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    let q := (1 - p) * t + p * (1 - t)
    HasDerivAt (fun x => phi_1 x (1 - x) p)
      ((1 - p) * log2 (t / q) - p * log2 ((1 - t) / q)) t := by
  change HasDerivAt (fun x => phi_1 x (1 - x) p)
    ((1 - p) * log2 (t / likelihoodMass p t) - p * log2 ((1 - t) / likelihoodMass p t)) t
  refine (phi_one_hasDerivAt_ordinary p t hp ht).congr_deriv ?_
  have hq := (likelihoodMass_pos hp ht).ne'
  unfold kktScalarSlope log2
  rw [Real.log_div ht.1.ne' hq, Real.log_div (sub_pos.mpr ht.2).ne' hq]
  ring

private theorem log₂_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt log2 (x⁻¹ / Real.log 2) x :=
  (Real.hasDerivAt_log hx.ne').div_const _

/-- This is the exact second derivative evaluated by `iv_phi_pp` on each
interior box of the scalar support check. -/
theorem phi_one_deriv_hasDerivAt_likelihood (p t : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    let q := (1 - p) * t + p * (1 - t)
    HasDerivAt (deriv (fun x => phi_1 x (1 - x) p))
      (p * (1 - p) / (Real.log 2 * t * (1 - t) * q)) t := by
  have hFlip : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := (hasDerivAt_id t).const_sub 1
  have hP := (log₂_hasDerivAt ht.1).const_mul (1 - p)
  have hPC := ((log₂_hasDerivAt (sub_pos.mpr ht.2)).comp t hFlip).const_mul p
  have hQ := ((log₂_hasDerivAt (likelihoodMass_pos hp ht)).comp t (likelihoodMass_hasDerivAt p t)).const_mul (1 - 2 * p)
  have hMain : HasDerivAt (kktScalarSlope p)
      (p * (1 - p) / (Real.log 2 * t * (1 - t) * likelihoodMass p t)) t := by
    refine ((hP.sub hPC).sub hQ).congr_deriv ?_
    field_simp [ht.1.ne', (sub_pos.mpr ht.2).ne', (likelihoodMass_pos hp ht).ne',
      (Real.log_pos one_lt_two).ne']
    unfold likelihoodMass
    ring
  refine hMain.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
  exact (phi_one_hasDerivAt_ordinary p x hp hx).deriv

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.phi_one_hasDerivAt_likelihood,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.phi_one_deriv_hasDerivAt_likelihood] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
