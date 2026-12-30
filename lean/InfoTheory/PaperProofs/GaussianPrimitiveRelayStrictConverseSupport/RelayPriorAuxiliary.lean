import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayAuxiliaryPinning
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayPriorInformation
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayPriorTransport

/-! Auxiliary Gaussian pinning for a relay experiment with an arbitrary finite input prior. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

/-- Attainable normalized relay correlations under the specified prior on input labels. -/
noncomputable def relayPriorCorrelations [NeZero M] (S : ℝ) (π : Measure (Fin M)) : Set ℝ :=
  let ρ := (priorLaw n π).map (fun p => (p.1, c.J S p))
  let κ := c.relaySliceKernel S
  {r | ∃ (η : Kernel ((Fin M × Fin K) × V n) (V n)) (_ : IsMarkovKernel η),
    (∀ᵐ f ∂ρ, (κ f).bind (fun v => η (f, v)) = gam n 1) ∧
    r = (1 / (n : ℝ)) * ∫ z, dot z.1.2 z.2 ∂((ρ ⊗ₘ κ) ⊗ₘ η)}

/-- Conditional transport supplies a positive attainable correlation under any prior. -/
theorem exists_relayPriorCorrelation [NeZero M] [NeZero K] (hCT : ConditionalGaussianT2)
    (hn : 0 < n) (S : ℝ) (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    ∃ r ∈ c.relayPriorCorrelations S π,
      Real.exp (-(condEnt (priorLaw n π) (c.J S) Prod.fst / (n : ℝ))) ≤ r := by
  obtain ⟨η, hη, hLaw, hCorr⟩ := c.relaySlice_gaussian_coupling_prior hCT hn S π
  exact ⟨_, ⟨η, hη, hLaw, rfl⟩, hCorr⟩

/-- The upper correlation bound of one holds under any finite input prior. -/
theorem relayPriorCorrelations_le_one [NeZero M] [NeZero K] (hn : 0 < n) (S : ℝ)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] {r : ℝ} (hr : r ∈ c.relayPriorCorrelations S π) : r ≤ 1 := by
  obtain ⟨η, hη, hLaw, rfl⟩ := hr
  let _ : IsMarkovKernel η := hη
  exact (c.relayAuxiliaryResidual_moments_prior π hn S 0 0 0 1 (by norm_num) η hLaw).1

/-- The auxiliary receiver bounds the actual destination information for every attainable
correlation under the specified prior. -/
theorem prior_rateMI_le_auxiliary_power [NeZero M] [NeZero K] (π : Measure (Fin M)) [IsProbabilityMeasure π]
    (p : RelayParams) (hn : 0 < n) {r : ℝ} (hr : r ∈ c.relayPriorCorrelations p.S12 π) :
    c.priorRateMI π p.S12 p.S13 ≤ (1 / 2 : ℝ) * Real.log
      ((1 + p.S12) * (p.V0 - 2 * p.alpha * p.rho * r) / (1 - p.rho ^ 2)) := by
  have hu := auxiliaryResidualPower_pos p (c.relayPriorCorrelations_le_one hn p.S12 π hr)
  obtain ⟨η, hη, hLaw, hrDef⟩ := hr
  let _ : IsMarkovKernel η := hη
  let μ := priorLaw n π
  let ρ := μ.map (fun p' => (p'.1, c.J p.S12 p'))
  let b := Real.sqrt (1 - p.rho ^ 2)
  let u := p.V0 - 2 * p.alpha * p.rho * r
  have tPos : 0 < 1 - p.rho ^ 2 := by nlinarith [p.rho_pos, p.rho_lt_one]
  have hb : 0 < b := Real.sqrt_pos.mpr tPos
  have hbSq : b ^ 2 = 1 - p.rho ^ 2 := Real.sq_sqrt tPos.le
  have hab : p.rho ^ 2 + b ^ 2 = 1 := by rw [hbSq]; ring
  have hPower := (c.relayAuxiliaryResidual_moments_prior π hn p.S12 p.S13 p.alpha p.rho b hab η hLaw).2
  have hInfo := c.relayAuxiliaryConditionalInformation_le_of_stateLaw hn ρ p.S12 p.S13 p.alpha p.rho b hb η u hu
    ⟨hPower.1, by simpa only [u, RelayParams.V0, hrDef] using hPower.2⟩
  have hRate := c.rateMI_le_auxiliary_conditional_of_jointLaws μ p p.rho b hab η hLaw
    (c.relaySlice_jointLaw_prior p.S12 π) (c.relayState_destinationNoise_jointLaw_prior p.S12 π)
    (c.prior_relay_mi_le_awgn π hn p.h12.le)
  calc
    _ ≤ (1 / 2 : ℝ) * Real.log (1 + p.S12) + (1 / 2 : ℝ) * Real.log (u / b ^ 2) :=
      hRate.trans (add_le_add le_rfl hInfo)
    _ = _ := by
      rw [← mul_add, ← Real.log_mul p.one_add_S12_pos.ne' (div_pos hu (pow_pos hb 2)).ne',
        ← mul_div_assoc, hbSq]

/-- The auxiliary receiver bound holds at the supremum, regardless of whether the
supremum is attained. -/
theorem prior_auxiliary_bound_at_sup [NeZero M] [NeZero K] (π : Measure (Fin M)) [IsProbabilityMeasure π]
    (hCT : ConditionalGaussianT2) (p : RelayParams) (hn : 0 < n) {ε : ℝ}
    (hNear : p.b - ε ≤ c.priorRateMI π p.S12 p.S13) :
    let r := sSup (c.relayPriorCorrelations p.S12 π)
    0 < p.V0 - 2 * p.alpha * p.rho * r ∧
    p.b - ε ≤ (1 / 2 : ℝ) * Real.log
      ((1 + p.S12) * (p.V0 - 2 * p.alpha * p.rho * r) / (1 - p.rho ^ 2)) := by
  let R := c.relayPriorCorrelations p.S12 π
  let s := sSup R
  let q := 1 + p.S12
  let t := 1 - p.rho ^ 2
  let A := 2 * p.alpha * p.rho
  let L := Real.exp (2 * (p.b - ε))
  have hq : 0 < q := p.one_add_S12_pos
  have ht : 0 < t := by dsimp [t]; nlinarith [p.rho_pos, p.rho_lt_one]
  have hA : 0 < A := mul_pos (mul_pos (by norm_num) p.alpha_pos) p.rho_pos
  have hOne (r : ℝ) (hr : r ∈ R) : r ≤ 1 := c.relayPriorCorrelations_le_one hn p.S12 π hr
  obtain ⟨r0, hr0, _⟩ := c.exists_relayPriorCorrelation hCT hn p.S12 π
  have hNonempty : R.Nonempty := ⟨r0, hr0⟩
  have hSOne : s ≤ 1 := csSup_le hNonempty hOne
  have hSVar : 0 < p.V0 - A * s := auxiliaryResidualPower_pos p hSOne
  have hAll (r : ℝ) (hr : r ∈ R) : r ≤ (p.V0 - L * t / q) / A := by
    have hVar : 0 < p.V0 - A * r := auxiliaryResidualPower_pos p (hOne r hr)
    have hRate := hNear.trans (c.prior_rateMI_le_auxiliary_power π p hn hr)
    change p.b - ε ≤ (1 / 2 : ℝ) * Real.log (q * (p.V0 - A * r) / t) at hRate
    have hLog : 2 * (p.b - ε) ≤ Real.log (q * (p.V0 - A * r) / t) := by linarith
    have hExp := Real.exp_le_exp.mpr hLog
    rw [Real.exp_log (div_pos (mul_pos hq hVar) ht)] at hExp
    change L ≤ q * (p.V0 - A * r) / t at hExp
    have hLower : L * t / q ≤ p.V0 - A * r := by
      rw [div_le_iff₀ hq]
      linarith only [(le_div_iff₀ ht).mp hExp]
    rw [le_div_iff₀ hA]
    linarith only [hLower]
  have hS : s ≤ (p.V0 - L * t / q) / A := csSup_le hNonempty hAll
  have hLower : L * t / q ≤ p.V0 - A * s := by
    have hMul := (le_div_iff₀ hA).mp hS
    linarith only [hMul]
  have hExp : L ≤ q * (p.V0 - A * s) / t := by
    rw [le_div_iff₀ ht]
    linarith only [(div_le_iff₀ hq).mp hLower]
  have hLog := Real.log_le_log (Real.exp_pos (2 * (p.b - ε))) hExp
  rw [Real.log_exp] at hLog
  exact ⟨hSVar, by change p.b - ε ≤ (1 / 2 : ℝ) * Real.log (q * (p.V0 - A * s) / t); linarith only [hLog]⟩

/-- All pinning conclusions for an arbitrary distribution on the finite input labels. -/
theorem pinning_on_prior [NeZero M] [NeZero K] (π : Measure (Fin M)) [IsProbabilityMeasure π]
    (hCT : ConditionalGaussianT2) (p : RelayParams) (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε)
    (hK : (K : ℝ) ≤ Real.exp ((n : ℝ) * p.c0)) (hNear : p.b - ε ≤ c.priorRateMI π p.S12 p.S13) :
    let d := Real.exp (-2 * (condEnt (priorLaw n π) (c.J p.S12) Prod.fst / (n : ℝ)))
    let k := (sSup (c.relayPriorCorrelations p.S12 π)) ^ 2
    (-(∫ ω, Real.log (c.relaySliceDensity p.S12 ω.1 (c.J p.S12 ω) (c.Z p.S12 ω)) ∂(priorLaw n π)) / (n : ℝ) =
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * d)) ∧
    p.dMin ε ≤ d ∧ d ≤ k ∧ k ≤ min 1 (p.kMax ε) ∧
    ((1 / 2 : ℝ) * Real.log (1 + p.S13) - ε - (1 / 2 : ℝ) * Real.log (p.kMax ε / p.a) ≤
      (1 / (n : ℝ)) * cmi (priorLaw n π) Prod.fst (c.Y p.S13) (c.J p.S12)) ∧
    (1 / (n : ℝ)) * cmi (priorLaw n π) Prod.fst (c.Z p.S12) (c.J p.S12) ≤ p.U0 + ε := by
  let μ := priorLaw n π
  let W : Fin M × V n × V n → Fin M := Prod.fst
  let J := c.J p.S12
  let Z := c.Z p.S12
  let Y := c.Y p.S13
  let e := condEnt μ J W / (n : ℝ)
  let d := Real.exp (-2 * e)
  let R := c.relayPriorCorrelations p.S12 π
  let s := sSup R
  let k := s ^ 2
  let scale := 1 / (n : ℝ)
  have hW : Measurable W := measurable_fst
  have hJ : Measurable J := c.measurable_J p.S12
  have hZ : Measurable Z := c.measurable_Z p.S12
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hOne (r : ℝ) (hr : r ∈ R) : r ≤ 1 := c.relayPriorCorrelations_le_one hn p.S12 π hr
  have hBdd : BddAbove R := ⟨1, hOne⟩
  obtain ⟨r, hr, hCorr⟩ := c.exists_relayPriorCorrelation hCT hn p.S12 π
  have hCorrSup : Real.exp (-e) ≤ s := hCorr.trans (le_csSup hBdd hr)
  have hs : 0 ≤ s := (Real.exp_pos _).le.trans hCorrSup
  have hk1 : k ≤ 1 := by simpa [k] using (pow_le_pow_left₀ hs (csSup_le ⟨r, hr⟩ hOne) 2)
  have hdk : d ≤ k := by
    calc
      _ = Real.exp (-e) ^ 2 := by dsimp [d]; rw [pow_two, ← Real.exp_add]; congr 1; ring
      _ ≤ k := pow_le_pow_left₀ (Real.exp_pos _).le hCorrSup 2
  obtain ⟨hPositive, hBWO⟩ := c.prior_auxiliary_bound_at_sup π hCT p hn hNear
  have hsqrt : Real.sqrt k = s := Real.sqrt_sq hs
  have hPositive' : 0 < p.V0 - 2 * p.alpha * p.rho * Real.sqrt k := by rw [hsqrt]; exact hPositive
  have hBWO' : p.b - ε ≤ (1 / 2 : ℝ) * Real.log
      ((1 + p.S12) * (p.V0 - 2 * p.alpha * p.rho * Real.sqrt k) / (1 - p.rho ^ 2)) := by
    rw [hsqrt]
    exact hBWO
  have hYChain : c.priorRateMI π p.S12 p.S13 = scale * mi μ W J + scale * cmi μ W Y J := by
    unfold priorRateMI
    rw [mi_chain_rule W Y J, mul_add]
  have hZObs : condEnt μ W (fun ω => (Z ω, J ω)) = condEnt μ W Z :=
    le_antisymm (condEnt_le_comp (g := Prod.fst) hW (hZ.prodMk hJ) measurable_fst)
      (condEnt_le_comp (g := fun z => (z, c.f z)) hW hZ (measurable_id.prodMk c.hf))
  have hZChain : scale * mi μ W Z = scale * mi μ W J + scale * cmi μ W Z J := by
    rw [← mul_add, ← mi_chain_rule W Z J]
    unfold mi
    rw [hZObs]
  have hLogK : Real.log (K : ℝ) ≤ (n : ℝ) * p.c0 := by
    simpa only [Real.log_exp] using Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos K)) hK
  have hLogScale := div_le_div_of_nonneg_right hLogK hn'.le
  rw [mul_div_cancel_left₀ _ hn'.ne'] at hLogScale
  have hRateUpper : c.priorRateMI π p.S12 p.S13 ≤ (1 / 2 : ℝ) * Real.log (1 + p.S13) + p.c0 - e := by
    have h := c.prior_rateMI_le_relay_entropy π hn p.S12 p.h13.le
    rw [sub_div] at h
    change c.priorRateMI π p.S12 p.S13 ≤ (1 / 2 : ℝ) * Real.log (1 + p.S13) +
      (Real.log (K : ℝ) / (n : ℝ) - e) at h
    linarith only [h, hLogScale]
  have hJmax : condEnt μ J (fun _ => ()) ≤ Real.log (K : ℝ) := by
    simpa only [Fintype.card_fin] using condEnt_le_log_card (μ := μ) hJ measurable_const
  have hJInfo : scale * mi μ W J ≤ p.c0 - e := by
    rw [mi_finite_symmetric hW hJ, mi]
    change (1 / (n : ℝ)) * (condEnt μ J (fun _ => ()) - condEnt μ J W) ≤ _
    rw [one_div, inv_mul_eq_div, sub_div]
    exact sub_le_sub_right ((div_le_div_of_nonneg_right hJmax hn'.le).trans hLogScale) _
  have hXY := c.prior_destination_cmi_le_awgn π hn p.S12 p.h13.le
  have hXZ := c.prior_relay_mi_le_awgn π hn p.h12.le
  have hCore := lemma_3_core p hε hNear (d := d) (k := k) (hJX := e) rfl hdk hk1 hBWO' hPositive'
    rfl hYChain hZChain hRateUpper hJInfo hXY hXZ
  have hEnt : -(∫ ω, Real.log (c.relaySliceDensity p.S12 ω.1 (J ω) (Z ω)) ∂μ) / (n : ℝ) =
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * d) := by
    rw [c.relaySliceEntropy_eq_prior p.S12 π,
      Real.log_mul (show 2 * Real.pi * Real.exp 1 ≠ 0 by positivity) (Real.exp_pos _).ne']
    dsimp [d, e]
    rw [Real.log_exp]
    field_simp [hn'.ne']
    ring
  exact ⟨hEnt, hCore.1.1, hCore.1.2.1, hCore.1.2.2, hCore.2.1, hCore.2.2⟩

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
