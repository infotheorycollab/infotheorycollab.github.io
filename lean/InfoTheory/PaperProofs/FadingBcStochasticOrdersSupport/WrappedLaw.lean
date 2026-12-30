import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.WrappedDensity

/-! The normalized Gaussian residue has the wrapped density with respect
to the Haar probability measure of the unit circle. -/

open MeasureTheory ProbabilityTheory Set
open scoped Real NNReal ENNReal

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

local notation "γ" => gaussianReal 0 1

noncomputable def normalizedWrap (L x : ℝ) : UnitAddCircle := ↑(x/L)

theorem normalizedWrap_measurable (L : ℝ) : Measurable (normalizedWrap L) :=
  (AddCircle.continuous_mk' 1).measurable.comp (show Measurable (fun x : ℝ => x/L) by fun_prop)

private theorem wrapped_periodization (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x) = ∫⁻ x in Ioc (0:ℝ) 1, ∑' n : ℤ, f (x+n) := by
  have hm (n : ℤ) : Measurable (fun x : ℝ => f (x+n)) := hf.comp (by fun_prop)
  let D := isAddFundamentalDomain_Ioc (by norm_num : 0 < (1 : ℝ)) 0 volume
  let e := AddSubgroup.zmultiplesEquivInt (by norm_num : (1 : ℝ) ≠ 0)
  rw [lintegral_tsum (fun n => (hm n).aemeasurable), D.lintegral_eq_tsum'' f,
    ← e.symm.toEquiv.tsum_eq]
  simp only [zero_add]
  apply tsum_congr
  intro n
  apply lintegral_congr
  intro x
  change f (((e.symm n : AddSubgroup.zmultiples (1 : ℝ)) : ℝ)+x) = f (x+n)
  rw [AddSubgroup.coe_zmultiplesEquivInt_symm_apply,zsmul_one,add_comm]

private theorem scaled_pdf {L : ℝ} (hL : 0 < L) (v : ℝ≥0) (hv : (v:ℝ) = L⁻¹^2) (x : ℝ) :
    gaussianPDFReal 0 v x = L * gaussianPDFReal 0 1 (L*x) := by
  simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero,hv]
  rw [Real.sqrt_mul (show 0 ≤ 2*π by positivity),Real.sqrt_sq (by positivity),mul_inv_rev,inv_inv,mul_assoc]
  have he : -(x^2)/(2*L⁻¹^2) = -((L*x)^2)/2 := by field_simp <;> ring
  rw [he]

private theorem wrap_pointwise {L : ℝ} (hL : 0 < L) (v : ℝ≥0) (hv : (v:ℝ) = L⁻¹^2)
    (s : Set UnitAddCircle) (x : ℝ) :
    (∑' n : ℤ, ((fun t : ℝ => (t : UnitAddCircle)) ⁻¹' s).indicator (gaussianPDF 0 v) (x+n)) =
      s.indicator (fun y => ENNReal.ofReal (wrapDensity L y)) (x : UnitAddCircle) := by
  have he (n : ℤ) : ((x+n:ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
    rw [AddCircle.coe_add,show (n:ℝ) = n • (1:ℝ) from (zsmul_one n).symm,
      AddCircle.coe_zsmul,AddCircle.coe_period,smul_zero,add_zero]
  by_cases hx : (x : UnitAddCircle) ∈ s
  · rw [indicator_of_mem hx]
    have h := wrapDensity_hasSum hL x
    rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg hL.le
      (gaussianPDFReal_nonneg _ _ _)) h.summable]
    apply tsum_congr
    intro n
    rw [indicator_of_mem (show x+n ∈ (fun t : ℝ => (t : UnitAddCircle)) ⁻¹' s by
      simpa only [mem_preimage,he] using hx),gaussianPDF,scaled_pdf hL v hv]
  · simp [indicator,hx,he]

theorem normalizedWrap_law {L : ℝ} (hL : 0 < L) :
    (γ).map (normalizedWrap L) =
      AddCircle.haarAddCircle.withDensity (fun x => ENNReal.ofReal (wrapDensity L x)) := by
  let v : ℝ≥0 := 1 / NNReal.mk (L^2) (sq_nonneg _)
  have hv : (v:ℝ) = L⁻¹^2 := by simp [v,inv_pow]
  have hv₀ : v ≠ 0 := (NNReal.coe_pos.mp (hv.symm ▸ (show 0 < L⁻¹^2 by positivity))).ne'
  let q := fun x : ℝ => (x : UnitAddCircle)
  have hq : Measurable q := (AddCircle.continuous_mk' 1).measurable
  have hH : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simp
  change (γ).map (q ∘ (fun x => x/L)) = _
  rw [← Measure.map_map hq (by fun_prop),gaussianReal_map_div_const,zero_div]
  ext s hs
  rw [Measure.map_apply hq hs,gaussianReal_apply 0 hv₀,← lintegral_indicator (hq hs),
    wrapped_periodization _ ((measurable_gaussianPDF 0 v).indicator (hq hs)),
    ← hH,withDensity_apply _ hs,← lintegral_indicator hs,← UnitAddCircle.lintegral_preimage 0,
    zero_add]
  exact lintegral_congr (wrap_pointwise hL v hv s)

open Lean in
run_cmd do
  for decl in [``normalizedWrap,``normalizedWrap_measurable,``normalizedWrap_law] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
