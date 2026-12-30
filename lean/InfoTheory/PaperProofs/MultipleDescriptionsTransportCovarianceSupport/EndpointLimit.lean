import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.Endpoint

namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Parametric
open Set Filter Topology
open Positive (K q q_pos s_pos)

theorem slope_ratio :
    Tendsto (fun t => slope t / (2*(D t-threshold))) (𝓝[<] endpoint) (𝓝 K) := by
  have hq := q_pos
  have h := (hasDerivAt_iff_tendsto_slope_left_right.mp slope_deriv).1.div
    ((hasDerivAt_iff_tendsto_slope_left_right.mp D_deriv).1.const_mul 2) (by positivity)
  have he : (2*Real.sqrt 2 / Real.log 2) / (2*(Real.sqrt 2*q^2)) = K := by
    have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
    unfold K
    field_simp
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t < endpoint at ht
  simp only [Pi.div_apply,slope_def_field, slope_end, D_end, sub_zero]
  rw [← mul_div_assoc, div_div_div_cancel_right₀ (sub_ne_zero.mpr ht.ne)]

/-- The lossless-central coefficient from the global parametrization.
The rate function is differentiated only in the open distortion interval. -/
theorem lossless_limit (S : ℝ → ℝ)
    (hs : S threshold = 1)
    (hc : ContinuousOn S (Ioc 0 threshold))
    (hmono : StrictMonoOn D (Ioo 1 endpoint))
    (himage : MapsTo D (Ioo 1 endpoint) (Ioo 0 threshold))
    (honto : SurjOn D (Ioo 1 endpoint) (Ioo 0 threshold))
    (hder : ∀ t ∈ Ioo 1 endpoint, HasDerivAt S (slope t) (D t)) :
    Tendsto (fun Δ => (S (threshold-Δ) - 1)/Δ^2) (𝓝[>] (0:ℝ)) (𝓝 K) := by
  have ht : 0 < threshold := half_pos s_pos
  have hh : ∀ x ∈ Ioo 0 threshold, ∃ t ∈ Ioo 1 endpoint, D t = x :=
    fun _ hx => honto hx
  choose! f hf hf' using hh
  have hfend : Tendsto f (𝓝[<] threshold) (𝓝[<] endpoint) := by
    intro U hU
    obtain ⟨a,ha,haU⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hU
    obtain ⟨b,hb,hb'⟩ := exists_between (max_lt endpoint_gt ha)
    have hb₁ : b ∈ Ioo 1 endpoint := ⟨(le_max_left _ _).trans_lt hb,hb'⟩
    have hb₂ := himage hb₁
    change ∀ᶠ x in 𝓝[<] threshold, f x ∈ U
    filter_upwards [Ioo_mem_nhdsLT ht,Ioo_mem_nhdsLT hb₂.2] with x hx hx'
    have hfx := hf x hx
    apply haU
    refine ⟨(le_max_right _ _).trans_lt (hb.trans ?_),hfx.2⟩
    exact (hmono.lt_iff_lt hb₁ hfx).mp (by rw [hf' x hx]; exact hx'.1)
  have hdiv : Tendsto (fun x => slope (f x)/(2*(x-threshold))) (𝓝[<] threshold) (𝓝 K) := by
    refine (slope_ratio.comp hfend).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT ht] with x hx
    simp only [Function.comp_apply,hf' x hx]
  have hl : Tendsto (fun x => (S x-1)/(x-threshold)^2) (𝓝[<] threshold) (𝓝 K) := by
    apply HasDerivAt.lhopital_zero_left_on_Ioc (f' := fun x => slope (f x))
      (g' := fun x => 2*(x-threshold)) ht _ _ _ _ _ _ _ hdiv
    · intro x hx
      have hd := hder (f x) (hf x hx)
      rw [hf' x hx] at hd
      exact hd.sub_const 1
    · intro x _
      convert (((hasDerivAt_id' x).sub_const threshold).pow 2) using 1 <;> try rfl
      norm_num
    · exact hc.sub continuousOn_const
    · fun_prop
    · intro x hx
      exact mul_ne_zero two_ne_zero (sub_ne_zero.mpr hx.2.ne)
    · simp [hs]
    · simp
  have hshift : Tendsto (fun Δ : ℝ => threshold - Δ) (𝓝[>] 0) (𝓝[<] threshold) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds (x := threshold)).sub
        (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact sub_lt_self threshold (show 0 < x from hx)
  refine (hl.comp hshift).congr' (Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply]
  ring

run_cmd do
  for result in [``slope_ratio,``lossless_limit] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Parametric
