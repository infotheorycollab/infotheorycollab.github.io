import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.UniformEntropyTargetCertificate
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.UniformBesselRemainder

/-! Draft: one rational quadrature scheme approximates the target uniformly on bounded rational nodes. -/
open Filter Real
open scoped Topology
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem entropy_target_uniform_rational_precision_with_tail {Y : ℚ} (hY : 0 ≤ Y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T N M : ℕ, 1 ≤ T ∧ 0 < N ∧
      2*((T : ℚ)*Y) ≤ ((M : ℚ)+1)^2 ∧ 1/(T : ℝ) < ε/3 ∧
      ∀ y : ℚ, 0 ≤ y → y ≤ Y →
        |entropyTarget (y : ℝ) -
          (entropyTargetRationalQuadrature (T : ℚ) y N M : ℝ)| < ε := by
  have hTlim := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hTsmall : ∀ᶠ T : ℕ in atTop, 1/(T : ℝ) < ε/3 :=
    hTlim.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε/3))
  have hTpos : ∀ᶠ T : ℕ in atTop, 1 ≤ T := eventually_ge_atTop 1
  obtain ⟨T,hT,hTpos⟩ := (hTsmall.and hTpos).exists
  have hTreal : (1 : ℝ) ≤ T := by exact_mod_cast hTpos
  have hTq : (1 : ℚ) ≤ T := by exact_mod_cast hTpos
  have hZ : 0 ≤ (T : ℚ)*Y := mul_nonneg (by positivity) hY
  let d : ℝ := ε/(3*(1+(T : ℝ)))
  have hd : 0 < d := by dsimp [d]; positivity
  have hdeq : d*(3*(1+(T : ℝ))) = ε := by
    dsimp [d]; exact div_mul_cancel₀ _ (by positivity)
  have hdsmall : ((T : ℝ)-1)*d < ε/3 := by nlinarith
  obtain ⟨M₀,hM₀⟩ := uniform_bessel_rational_remainder hZ hd
  obtain ⟨hgeom,hrem⟩ := hM₀ M₀ le_rfl ((T : ℚ)*Y) hZ le_rfl
  let K : ℝ := ((Y : ℝ)+2)*((T : ℝ)-1)^2
  have hNlim : Tendsto (fun N : ℕ => K/(N : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul K
  have hNsmall : ∀ᶠ N : ℕ in atTop, K/(N : ℝ) < ε/3 :=
    hNlim.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε/3))
  have hNpos : ∀ᶠ N : ℕ in atTop, 0 < N := eventually_gt_atTop 0
  obtain ⟨N,hN,hNpos⟩ := (hNsmall.and hNpos).exists
  refine ⟨T,N,M₀,hTpos,hNpos,hgeom,hT,?_⟩
  intro y hy hyY
  have h := entropyTarget_rational_certificate_uniform (T := (T : ℚ)) hTq hy hyY hNpos hgeom
  have hprod := mul_le_mul_of_nonneg_left hrem.le (by linarith : (0 : ℝ) ≤ (T : ℝ)-1)
  dsimp [K] at hN
  push_cast at h
  nlinarith

run_cmd do
  for declaration in #[``entropy_target_uniform_rational_precision_with_tail] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
