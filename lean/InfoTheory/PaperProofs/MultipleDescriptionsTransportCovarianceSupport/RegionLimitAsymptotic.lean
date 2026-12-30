import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.RegionLimit

namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Positive
open Set Structure Global Filter Topology

/-- Invert a square-root estimate with its linear remainder, uniformly over
the entire feasible set, before taking an infimum. -/
theorem invert_bound {L C Δ r ε : ℝ} (hL : 0 < L) (hC : 0 < C) (hε : 0 < ε)
    (hΔ : 0 < Δ) (hsmall : Δ < (ε/(4*L))/(C*L)) (hr : 0 ≤ r)
    (hb : Δ ≤ (1+ε/(4*L))*Real.sqrt (r/L) + C*r) : (L-ε)*Δ^2 ≤ r := by
  let η := ε/(4*L)
  have hη : 0 < η := by unfold η; positivity
  have hη' : 4*η*L = ε := by unfold η; field_simp
  by_cases h : L*Δ^2 ≤ r
  · exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) h
  have hlt := lt_of_not_ge h
  have hc : C*r ≤ η*Δ := by
    have hm : Δ*(C*L) < η := (lt_div_iff₀ (by positivity : 0 < C*L)).mp hsmall
    linarith [mul_lt_mul_of_pos_left hlt hC, mul_lt_mul_of_pos_right hm hΔ]
  let y := Real.sqrt (r/L)
  have hy : y^2 = r/L := Real.sq_sqrt (div_nonneg hr hL.le)
  have hyl : y ≤ Δ := by
    have ht := (div_lt_iff₀ hL).mpr (show r < Δ^2 * L by linarith)
    nlinarith
  have hy' : Δ-y ≤ 2*η*Δ := by
    change Δ ≤ (1+η)*y + C*r at hb
    linarith [mul_le_mul_of_nonneg_left hyl hη.le]
  have h₂ : Δ^2 - y^2 ≤ 4*η*Δ^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hy' hΔ.le, sq_nonneg (Δ-y)]
  have he := (eq_div_iff hL.ne').mp hy
  linarith [mul_le_mul_of_nonneg_left h₂ hL.le, congrArg (fun z => z*Δ^2) hη']

theorem upper_mem {eg : Bool} {d ε : ℝ} (hu : Upper eg d) (hε : 0 < ε) :
    ∀ᶠ Δ in 𝓝[>] (0 : ℝ), (gamma eg*K+ε)*Δ^2 ∈ rates eg d Δ := by
  obtain ⟨δ,hδ,h⟩ := hu ε hε
  filter_upwards [Ioo_mem_nhdsGT hδ] with Δ hΔ
  let r := (1-binaryEntropy d+(gamma eg*K+ε)*Δ^2)/2
  exact ⟨r,r,star d-Δ,star d-Δ,h Δ hΔ,by linarith,by unfold r; ring⟩

/-- Theorem 3, both coefficients and the original rate and distortion caps. -/
theorem sigma_limit {eg : Bool} {d : ℝ} (hd : 0 < d) (hd' : d < 1/2)
    (hu : Uniform eg d) (ha : Upper eg d) :
    Tendsto (fun Δ => sigma eg d Δ / Δ^2) (𝓝[>] (0:ℝ)) (𝓝 (gamma eg*K)) := by
  have hL := mul_pos (gamma_pos eg) K_pos
  apply tendsto_order.2
  constructor
  · intro a ha'
    let ε := (gamma eg*K-a)/2
    have hε : 0 < ε := half_pos (sub_pos.mpr ha')
    obtain ⟨C,hC,h⟩ := region_bound hd hd' hu
      (by positivity : 0 < ε/(4*(gamma eg*K)))
    have hδ : 0 < ε/(4*(gamma eg*K))/(C*(gamma eg*K)) := by positivity
    filter_upwards [Ioo_mem_nhdsGT hδ, upper_mem ha hε] with Δ hΔ hmem
    have hl : (gamma eg*K-ε)*Δ^2 ≤ sigma eg d Δ := by
      refine le_csInf ⟨_,hmem⟩ ?_
      intro r hr
      exact invert_bound hL hC hε hΔ.1 hΔ.2 (h Δ r hr).1 (h Δ r hr).2
    exact lt_of_lt_of_le (show a < gamma eg*K-ε by unfold ε; linarith)
      ((le_div_iff₀ (sq_pos_of_pos hΔ.1)).mpr hl)
  · intro b hb
    let ε := (b-gamma eg*K)/2
    have hε : 0 < ε := half_pos (sub_pos.mpr hb)
    obtain ⟨C,hC,h⟩ := region_bound hd hd' hu (by norm_num : (0:ℝ)<1)
    filter_upwards [self_mem_nhdsWithin, upper_mem ha hε] with Δ hΔ hmem
    change 0 < Δ at hΔ
    have hbd : BddBelow (rates eg d Δ) := ⟨0, fun r hr => (h Δ r hr).1⟩
    exact lt_of_le_of_lt ((div_le_iff₀ (sq_pos_of_pos hΔ)).mpr (csInf_le hbd hmem))
      (by unfold ε; linarith)

/-- The positive-distortion EGC-to-ZB ratio. -/
theorem sigma_ratio {d : ℝ} (hd : 0 < d) (hd' : d < 1/2)
    (hu : ∀ eg, Uniform eg d) (ha : ∀ eg, Upper eg d) :
    Tendsto (fun Δ => sigma true d Δ / sigma false d Δ) (𝓝[>] (0:ℝ)) (𝓝 2) := by
  have h := (sigma_limit hd hd' (hu true) (ha true)).div
    (sigma_limit hd hd' (hu false) (ha false)) (mul_pos (gamma_pos _) K_pos).ne'
  rw [show gamma true*K/(gamma false*K) = 2 by
    simp [gamma, K_pos.ne']] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δ hΔ
  change 0 < Δ at hΔ
  exact div_div_div_cancel_right₀ (pow_ne_zero 2 hΔ.ne') _ _

run_cmd do
  for result in [``invert_bound, ``upper_mem, ``sigma_limit, ``sigma_ratio] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Positive
