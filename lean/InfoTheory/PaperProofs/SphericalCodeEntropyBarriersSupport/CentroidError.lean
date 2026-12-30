import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.CitedInputs
import Mathlib.MeasureTheory.Function.L2Space
import Lean.Util.CollectAxioms

/-! Conditional means minimize the squared error of a finite quantization cell. -/

namespace InfoTheory.PaperProofs.SphericalCodeEntropyBarriers

open MeasureTheory Set
open scoped BigOperators InnerProductSpace

private theorem integral_norm_sub_sq {n : ℕ} {μ : Measure (Euc n)}
    [IsFiniteMeasure μ] (hInt : Integrable (fun x => x) μ)
    (hSq : Integrable (fun x : Euc n => ‖x‖^2) μ) (c : Euc n) :
    (∫ x : Euc n, ‖x-c‖^2 ∂μ) =
      (∫ x : Euc n, ‖x‖^2 ∂μ) - 2*⟪c,∫ x, x ∂μ⟫_ℝ + μ.real univ * ‖c‖^2 := by
  simp_rw [norm_sub_sq_real]
  have hCross : Integrable (fun x : Euc n => 2 * ⟪x,c⟫_ℝ) μ :=
    (hInt.inner_const c).const_mul 2
  have hDiff : Integrable (fun x : Euc n => ‖x‖ ^ 2 - 2 * ⟪x,c⟫_ℝ) μ := hSq.sub hCross
  rw [integral_add hDiff (integrable_const (‖c‖ ^ 2)), integral_sub hSq hCross,
    integral_const_mul, integral_const, smul_eq_mul]
  have he : (∫ x, ⟪x,c⟫_ℝ ∂μ) = (∫ x, ⟪c,x⟫_ℝ ∂μ) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => by rw [real_inner_comm])
  rw [he,integral_inner hInt]

/-- A cell mean reduces squared error by the cell mass times the
squared displacement of the representative from that mean. -/
theorem centroid_squared_error {n : ℕ} {μ : Measure (Euc n)}
    [IsFiniteMeasure μ] (hInt : Integrable (fun x => x) μ)
    (hSq : Integrable (fun x : Euc n => ‖x‖^2) μ)
    {p : Euc n} (hp : (∫ x, x ∂μ) = μ.real univ • p) (c : Euc n) :
    (∫ x : Euc n, ‖x-p‖^2 ∂μ) + μ.real univ * ‖p-c‖^2 =
      ∫ x : Euc n, ‖x-c‖^2 ∂μ := by
  rw [integral_norm_sub_sq hInt hSq p,integral_norm_sub_sq hInt hSq c,hp,
    real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,norm_sub_sq_real,
    real_inner_comm p c]
  ring

/-- Centering at the conditional mean is at least as accurate in
squared distance as any fixed representative of the cell. -/
theorem centroid_squared_error_minimal {n : ℕ} {μ : Measure (Euc n)}
    [IsFiniteMeasure μ] (hInt : Integrable (fun x => x) μ)
    (hSq : Integrable (fun x : Euc n => ‖x‖^2) μ)
    {p : Euc n} (hp : (∫ x, x ∂μ) = μ.real univ • p) (c : Euc n) :
    (∫ x : Euc n, ‖x-p‖^2 ∂μ) ≤ ∫ x : Euc n, ‖x-c‖^2 ∂μ := by
  rw [← centroid_squared_error hInt hSq hp c]
  exact le_add_of_nonneg_right (by positivity)

open Lean in
run_cmd do
  for name in #[``centroid_squared_error, ``centroid_squared_error_minimal] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.SphericalCodeEntropyBarriers
