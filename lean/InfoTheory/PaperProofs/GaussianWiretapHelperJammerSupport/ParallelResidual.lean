import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.Params
import Lean.Util.CollectAxioms

/-! The linear-estimator Gaussian divergence expression for a good parallel coordinate. -/

noncomputable section

namespace InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational

/-- Regressing a better Gaussian observation on a worse one yields exactly the difference
of the scalar Gaussian channel rates when the reference uses the true input variance. -/
theorem parallel_residual_rate {p B T : ℝ}
    (hp : 0 ≤ p) (hB : 0 < B) (hBT : B < T) :
    let r := B / T
    let k := (p + B) / (p + T)
    let s := B * (1 - r)
    let v := s + (1 - k) ^ 2 * p + (r - k) ^ 2 * T
    0 < s ∧ s ≤ v ∧ (1 / 2) * Real.log (v / s) = C (p / B) - C (p / T) := by
  intro r k s v
  have hT : 0 < T := hB.trans hBT
  have hpT : 0 < p + T := add_pos_of_nonneg_of_pos hp hT
  have hr : r < 1 := (div_lt_one hT).2 hBT
  have hs : 0 < s := mul_pos hB (sub_pos.mpr hr)
  have hsv : s ≤ v := by
    dsimp [v]
    linarith only [mul_nonneg (sq_nonneg (1 - k)) hp,
      mul_nonneg (sq_nonneg (r - k)) hT.le]
  have hvariance : v = (p + B) * (T - B) / (p + T) := by
    dsimp [v, s, k, r]
    field_simp [hT.ne', hpT.ne']
    ring
  have hratio : v / s = (1 + p / B) / (1 + p / T) := by
    rw [hvariance]
    dsimp [s, r]
    have hgap : T - B ≠ 0 := (sub_pos.mpr hBT).ne'
    field_simp [hT.ne', hpT.ne', hB.ne', hgap] <;> ring
  have hB' : 0 < 1 + p / B := by positivity
  have hT' : 0 < 1 + p / T := by positivity
  refine ⟨hs, hsv, ?_⟩
  rw [hratio, Real.log_div hB'.ne' hT'.ne']
  unfold C
  ring

open Lean in
run_cmd do
  let decl := ``parallel_residual_rate
  let extra := (← Lean.collectAxioms decl).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational
