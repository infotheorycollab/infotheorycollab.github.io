import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Displacement
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.WeakBridge
import Mathlib.Analysis.InnerProductSpace.GramMatrix
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real Filter Topology
open InnerProductSpace Bridge
open scoped ENNReal RealInnerProductSpace
variable {b : ℕ} {T : ℝ} {u : Fin b → ℝ}

theorem segment_inner {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    ⟪segment a,segment c⟫ = min a c := by
  have h := norm_sub_sq_real (segment a) (segment c)
  rw [segment_distance,segment_sq,segment_sq,abs_of_nonneg ha,abs_of_nonneg hc] at h
  rcases le_total a c with e|e
  · rw [min_eq_left e]
    rw [abs_of_nonpos (sub_nonpos.mpr e)] at h
    linarith
  rw [min_eq_right e]
  rw [abs_of_nonneg (sub_nonneg.mpr e)] at h
  linarith

theorem grid_psd (hT : 0 < T) (hu : ∀ i, u i ∈ Set.Icc 0 T) :
    (covMatrix T u).PosSemidef := by
  let f i := segment (u i) - (u i/T) • segment T
  have he : covMatrix T u = Matrix.gram ℝ f := by
    ext i j
    simp only [covMatrix,Matrix.of_apply,Matrix.gram_apply,f,inner_sub_left,inner_sub_right,
      real_inner_smul_left,real_inner_smul_right,segment_inner (hu i).1 (hu j).1,
      segment_inner (hu i).1 hT.le,segment_inner hT.le (hu j).1,segment_inner hT.le hT.le,
      min_eq_left (hu i).2,min_eq_right (hu j).2,min_self]
    field_simp
    ring
  rw [he]
  exact Matrix.posSemidef_gram _ _

noncomputable abbrev bridge (T : ℝ) (u : Fin b → ℝ) :=
  multivariateGaussian 0 (covMatrix T u)

theorem bridge_int (T : ℝ) (u : Fin b → ℝ) (i : Fin b) :
    Integrable (fun z => |z i|) (bridge T u) := by
  have hi : Integrable (fun z : EuclideanSpace ℝ (Fin b) => z) (bridge T u) :=
    IsGaussian.integrable_fun_id
  apply hi.norm.mono' (by fun_prop)
  filter_upwards with z
  simpa using PiLp.norm_apply_le z i

theorem bridge_second (hT : 0 < T) (hu : ∀ i, u i ∈ Set.Icc 0 T) (i : Fin b) :
    (∫ z, (z i)^2 ∂bridge T u) = u i-u i*u i/T := by
  have hv := variance_eval_multivariateGaussian (μ := 0) (grid_psd hT hu) i
  have he : (∫ z, z i ∂bridge T u) = 0 := by
    unfold bridge
    rw [← EuclideanSpace.coe_proj, ContinuousLinearMap.integral_comp_id_comm]
    · simp
    exact IsGaussian.integrable_id
  unfold bridge at *
  rw [variance_eq_integral (by fun_prop),he] at hv
  simpa [covMatrix] using hv

theorem bridge_abs (hT : 0 < T) (hu : ∀ i, u i ∈ Set.Icc 0 T) (i : Fin b) :
    (∫ z, |z i| ∂bridge T u) ≤ √T := by
  have hi : Integrable (fun z => (z i)^2) (bridge T u) := by
    have hh := IsGaussian.memLp_id (bridge T u) ((2:ℕ) : ℝ≥0∞) (by simp)
    apply hh.integrable_norm_pow'.mono' (by fun_prop)
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using PiLp.norm_apply_le z i) _
  have he : ∀ z : EuclideanSpace ℝ (Fin b), 2*√T*|z i| ≤ (z i)^2 + T := by
    intro z
    nlinarith [sq_nonneg (|z i|-√T),sq_abs (z i),sq_sqrt hT.le]
  have h := integral_mono ((bridge_int T u i).const_mul (2*√T))
    (hi.add (integrable_const T)) he
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add hi (integrable_const T),bridge_second hT hu,
    integral_const,probReal_univ,one_smul] at h
  apply (mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr hT)).mp
  nlinarith [sq_sqrt hT.le,(hu i).2,div_nonneg (mul_self_nonneg (u i)) hT.le]

run_cmd do
  for result in #[``segment_inner, ``grid_psd, ``bridge_int, ``bridge_second, ``bridge_abs] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
