import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.FiniteInputMixture

/-! Continuity of coherent mutual information on the whole probability
simplex, including its boundary, by a one-sided binary decomposition. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

noncomputable def finiteInputNats (μ : Measure ℂ) (M : Finset ℂ) (p : M → ℝ) : ℝ :=
  (fadingAuxiliaryInformation μ ((fadingFiniteLaw M p).map (fun x => (x,x)))).toReal

private theorem finite_input_nearby_bound (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (hi : Integrable id (μ.map (fun g => ‖g‖^2)))
    (M : Finset ℂ) {L A : ℝ} (hL : ∀ i : M, ‖(i:ℂ)‖ ≤ L)
    (ha : (∫ s, s ∂μ.map (fun g => ‖g‖^2)) ≤ A) (ha₀ : 0 ≤ A)
    {p : M → ℝ} (hp : p ∈ stdSimplex ℝ M) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ∀ᶠ q in 𝓝[stdSimplex ℝ M] p,
      |finiteInputNats μ M q - finiteInputNats μ M p| ≤
        Real.binEntropy t + t * Real.log (1+A*L^2) := by
  haveI := flashBinaryLaw_probability t ht.le ht'.le
  let C := Real.log (1+A*L^2)
  have hc : 0 ≤ C := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hcap (r : M → ℝ) (hr : r ∈ stdSimplex ℝ M) :
      fadingAuxiliaryInformation μ ((fadingFiniteLaw M r).map (fun x => (x,x))) ≤ ENNReal.ofReal C := by
    haveI := fadingFiniteLaw_probability M hr
    obtain ⟨hv,he⟩ := fadingFiniteLaw_power M hr hL
    have h₀ : 0 ≤ ∫ x, ‖x‖^2 ∂fadingFiniteLaw M r := integral_nonneg fun _ => sq_nonneg _
    exact (fading_information_log_mean hImmse μ _ hi hv ha).trans
      (ENNReal.ofReal_le_ofReal (Real.log_le_log (by positivity)
        (add_le_add_right (mul_le_mul_of_nonneg_left he ha₀) _)))
  have hb (r) (hr : r ∈ stdSimplex ℝ M) : finiteInputNats μ M r ≤ C := by
    simpa only [finiteInputNats,ENNReal.toReal_ofReal hc] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hcap r hr)
  filter_upwards [fadingFiniteLaw_nearby hp ht ht'] with q hq
  obtain ⟨r,κ,hr,hκ,hf,ht₁,h⟩ := hq
  have hflag : fadingAuxiliaryInformation μ (flashBinaryLaw t ⊗ₘ κ) ≤
      ENNReal.ofReal (Real.binEntropy t) := by
    rw [fadingAuxiliaryInformation,Measure.parallelComp_comp_compProd]
    refine (fading_binary_cross_entropy ht.le ht'.le ht ht' _).trans_eq ?_
    unfold Real.binEntropy
    rw [Real.log_inv,Real.log_inv]
    congr 1
    ring
  have he := Real.binEntropy_nonneg ht.le ht'.le
  have ht₀ := sub_nonneg.mpr ht'.le
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hflag
  have hfinp := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hcap p hp)
  have hfinr := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hcap r hr)
  have hchain := congrArg ENNReal.toReal (fading_information_chain μ (flashBinaryLaw t) κ)
  rw [h,fadingConditionalInformation,flashBinaryLaw_lintegral,hf,ht₁,
    ENNReal.toReal_add hfin (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinp,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinr⟩),
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinp)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinr),
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal ht₀,ENNReal.toReal_ofReal ht.le] at hchain
  have hfl := ENNReal.toReal_mono ENNReal.ofReal_ne_top hflag
  rw [ENNReal.toReal_ofReal he] at hfl
  have h₀ : 0 ≤ (fadingAuxiliaryInformation μ (flashBinaryLaw t ⊗ₘ κ)).toReal := ENNReal.toReal_nonneg
  have hn (u) : 0 ≤ finiteInputNats μ M u := ENNReal.toReal_nonneg
  change finiteInputNats μ M q = _ + ((1-t)*finiteInputNats μ M p + t*finiteInputNats μ M r) at hchain
  change |finiteInputNats μ M q - finiteInputNats μ M p| ≤ Real.binEntropy t + t*C
  rw [hchain]
  apply abs_le.mpr
  constructor <;> linarith only [he,hfl,h₀,mul_le_mul_of_nonneg_left (hb p hp) ht.le,
    mul_le_mul_of_nonneg_left (hb r hr) ht.le,mul_nonneg ht.le (hn p),mul_nonneg ht.le (hn r)]

theorem finiteInputNats_continuous (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (hi : Integrable id (μ.map (fun g => ‖g‖^2)))
    (M : Finset ℂ) {L : ℝ} (hL : ∀ i : M, ‖(i:ℂ)‖ ≤ L) :
    ContinuousOn (finiteInputNats μ M) (stdSimplex ℝ M) := by
  let A := ∫ s, s ∂μ.map (fun g => ‖g‖^2)
  have ha : 0 ≤ A := integral_nonneg_of_ae
    ((ae_map_iff (by fun_prop) measurableSet_Ici).mpr (.of_forall fun _ => sq_nonneg _))
  intro p hp
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let f := fun t => Real.binEntropy t + t * Real.log (1+A*L^2)
  have hf : Continuous f := by unfold f; fun_prop
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), f t < ε := by
    exact (hf.continuousWithinAt.tendsto.eventually
      (Iio_mem_nhds (show f 0 < ε by simpa [f] using hε)))
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < 1 ∧ f t < ε := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),ht]
      with t h₀ h₁ h₂
    exact ⟨h₀,h₁,h₂⟩
  obtain ⟨t,h₀,h₁,h₂⟩ := he.exists
  filter_upwards [finite_input_nearby_bound hImmse μ hi M hL (le_refl A) ha hp h₀ h₁]
    with q hq
  rw [Real.dist_eq]
  exact hq.trans_lt h₂

open Lean in
run_cmd do
  for decl in [``finiteInputNats,``finiteInputNats_continuous] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
