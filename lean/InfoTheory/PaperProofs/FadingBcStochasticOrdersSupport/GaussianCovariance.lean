import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianRegression
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianDeterminant

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
local notation "Vec" => Fin 2 → ℝ
local notation "Plane" => Matrix (Fin 2) (Fin 2) ℝ

noncomputable def twicePlaneCov (P : Measure Ω) (X : Ω → Vec) : Plane :=
  Matrix.of fun i j => 2 * cov[fun ω => X ω i, fun ω => X ω j; P]

theorem twicePlaneCov_psd [IsProbabilityMeasure P] {X : Ω → Vec}
    (hX : HasGaussianLaw X P) : (twicePlaneCov P X).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, twicePlaneCov, Matrix.of_apply]
    rw [covariance_comm]
  intro x
  let Y (i : Fin 2) (ω : Ω) := x i * X ω i
  have hm (i : Fin 2) : MemLp (Y i) 2 P :=
    (hX.map_fun (ContinuousLinearMap.proj i)).memLp_two.const_mul _
  have ha := (memLp_finsetSum' Finset.univ (fun i _ => hm i)).aemeasurable
  have h := variance_nonneg (∑ i, Y i) P
  rw [← covariance_self ha, covariance_sum_sum hm hm] at h
  have h' := mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) h
  simp only [Y, covariance_const_mul_left, covariance_const_mul_right, Fin.sum_univ_two] at h'
  simp only [dotProduct, Matrix.mulVec, twicePlaneCov, Matrix.of_apply, Pi.star_apply,
    star_trivial, Fin.sum_univ_two]
  linarith

theorem twicePlaneCov_trace [IsProbabilityMeasure P] {X : Ω → Vec}
    (hX : HasGaussianLaw X P) :
    (twicePlaneCov P X).trace ≤ 2 * ∫ ω, (X ω 0)^2 + (X ω 1)^2 ∂P := by
  have hm (i : Fin 2) : MemLp (fun ω => X ω i) 2 P :=
    (hX.map_fun (ContinuousLinearMap.proj i)).memLp_two
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, twicePlaneCov, Matrix.of_apply]
  rw [covariance_self (hm 0).aemeasurable, covariance_self (hm 1).aemeasurable,
    variance_eq_sub (hm 0), variance_eq_sub (hm 1),
    integral_add (hm 0).integrable_sq (hm 1).integrable_sq]
  simp only [Pi.pow_def]
  nlinarith [sq_nonneg (∫ ω, X ω 0 ∂P), sq_nonneg (∫ ω, X ω 1 ∂P)]

theorem twicePlaneCov_indep_add [IsProbabilityMeasure P] {X Y : Ω → Vec}
    (hX : HasGaussianLaw X P) (hY : HasGaussianLaw Y P) (h : IndepFun X Y P) :
    twicePlaneCov P (X + Y) = twicePlaneCov P X + twicePlaneCov P Y := by
  let x (i : Fin 2) (ω : Ω) := X ω i
  let y (i : Fin 2) (ω : Ω) := Y ω i
  have hx (i : Fin 2) : MemLp (x i) 2 P := (hX.map_fun (ContinuousLinearMap.proj i)).memLp_two
  have hy (i : Fin 2) : MemLp (y i) 2 P := (hY.map_fun (ContinuousLinearMap.proj i)).memLp_two
  have hz (i j : Fin 2) : cov[x i, y j; P] = 0 :=
    (h.comp (measurable_pi_apply i) (measurable_pi_apply j)).covariance_eq_zero (hx i) (hy j)
  ext i j
  change 2 * cov[x i + y i, x j + y j; P] = 2 * cov[x i, x j; P] + 2 * cov[y i, y j; P]
  rw [covariance_add_left (hx i) (hy i) ((hx j).add (hy j)),
    covariance_add_right (hx i) (hx j) (hy j), covariance_add_right (hy i) (hx j) (hy j),
    covariance_comm (y i) (x j), hz i j, hz j i]
  ring

theorem gaussian_innovation_covariances {ι : Type*} [Fintype ι]
    {U : Ω → ι → ℝ} {X : Ω → Vec} (h : HasGaussianLaw (fun ω => (U ω, X ω)) P) :
    ∃ L : (ι → ℝ) →L[ℝ] (Fin 2 → ℝ), ∃ R : Ω → Vec,
      X = (L ∘ U) + R ∧ HasGaussianLaw R P ∧ IndepFun U R P ∧
      (twicePlaneCov P X).PosSemidef ∧ (twicePlaneCov P R).PosSemidef ∧
      (twicePlaneCov P X - twicePlaneCov P R).PosSemidef ∧
      (twicePlaneCov P X).trace ≤ 2 * ∫ ω, (X ω 0)^2 + (X ω 1)^2 ∂P := by
  haveI := h.isProbabilityMeasure
  obtain ⟨L,hR,hi⟩ := gaussian_linear_innovation h
  have hX : HasGaussianLaw X P := h.map_fun (ContinuousLinearMap.snd ℝ _ _)
  have hU : HasGaussianLaw U P := h.map_fun (ContinuousLinearMap.fst ℝ _ _)
  let R := fun ω => X ω - L (U ω)
  have e : X = (L ∘ U) + R := by ext ω i; simp [R]
  refine ⟨L,R,e,hR,hi,twicePlaneCov_psd hX,twicePlaneCov_psd hR,?_,twicePlaneCov_trace hX⟩
  have he : IndepFun (L ∘ U) R P := hi.comp L.measurable measurable_id
  rw [e, twicePlaneCov_indep_add (hU.map L) hR he, add_sub_cancel_right]
  exact twicePlaneCov_psd (hU.map L)

/-- With unit complex noise power split equally across the two real coordinates,
even a singular signal produces a nonsingular output. -/
theorem gaussian_output_covariance [IsProbabilityMeasure P] {X Z : Ω → Vec}
    (hX : HasGaussianLaw X P) (hZ : HasGaussianLaw Z P) (hi : IndepFun X Z P)
    (hz : twicePlaneCov P Z = 1) {s : ℝ} (hs : 0 ≤ s) :
    twicePlaneCov P (Real.sqrt s • X + Z) = 1 + s • twicePlaneCov P X ∧
    0 < (twicePlaneCov P (Real.sqrt s • X + Z)).det := by
  let D : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := Real.sqrt s • ContinuousLinearMap.id ℝ _
  have hD : HasGaussianLaw (Real.sqrt s • X) P := hX.map_fun D
  have hd : IndepFun (Real.sqrt s • X) Z P := hi.comp D.measurable measurable_id
  have hc : twicePlaneCov P (Real.sqrt s • X) = s • twicePlaneCov P X := by
    ext i j
    simp only [twicePlaneCov, Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply,
      smul_eq_mul, covariance_const_mul_left, covariance_const_mul_right]
    rw [← mul_assoc (Real.sqrt s) (Real.sqrt s), Real.mul_self_sqrt hs]
    ring
  rw [twicePlaneCov_indep_add hD hZ hd, hz, hc, add_comm]
  refine ⟨rfl, ?_⟩
  have ha := twicePlaneCov_psd hX
  rw [plane_det_factors _ ha.1]
  have hn := sub_nonneg.mpr (plane_anisotropy_le _ ha)
  have ht := ha.trace_nonneg
  positivity

open Lean in
run_cmd do
  for decl in [``twicePlaneCov, ``twicePlaneCov_psd, ``twicePlaneCov_trace,
      ``gaussian_output_covariance, ``twicePlaneCov_indep_add, ``gaussian_innovation_covariances] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.FadingBcStochasticOrders
