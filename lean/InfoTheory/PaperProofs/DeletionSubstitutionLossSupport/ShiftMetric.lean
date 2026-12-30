import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Displacement
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.ProfileKnots
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Hilbert
import Mathlib.MeasureTheory.Measure.SeparableMeasure
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real Filter Topology
open InnerProductSpace Empirical
variable {b m : ℕ} {δ s : ℝ}

noncomputable abbrev Bundle (b : ℕ) := PiLp 2 (fun _ : Fin b => Line)

noncomputable def shifts (δ s : ℝ) (P : Space b m) (z : EuclideanSpace ℝ (Fin b)) : Bundle b :=
  WithLp.toLp 2 fun i => (2*√(δ*intensity s (P i))) • segment (z i)

theorem shifts_continuous (δ s : ℝ) (P : Space b m) : Continuous (shifts δ s P) := by
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi fun i => (continuous_const (y := 2*√(δ*intensity s (P i)))).smul (segment_continuous.comp (show Continuous (fun z : EuclideanSpace ℝ (Fin b) => z i) by fun_prop))

theorem shifts_sq (hδ : 0 ≤ δ) (hs : 0 < s) (P : Space b m) (z : EuclideanSpace ℝ (Fin b)) :
    ‖shifts δ s P z‖^2 = ∑ i, 4*δ*intensity s (P i)*|z i| := by
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i _
  simp only [shifts,WithLp.ofLp_toLp,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    sq_sqrt (mul_nonneg hδ (intensity_range hs _).1),segment_sq]
  ring

theorem shifts_metric (hδ : 0 ≤ δ) (hs : 0 < s) (P : Space b m)
    (z v : EuclideanSpace ℝ (Fin b)) :
    ‖shifts δ s P z - shifts δ s P v‖^2 =
      ∑ i, 4*δ*intensity s (P i)*|z i-v i| := by
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i _
  simp only [shifts,PiLp.sub_apply,WithLp.ofLp_toLp,← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,
    sq_abs,sq_sqrt (mul_nonneg hδ (intensity_range hs _).1),segment_distance]
  ring

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem shifts_integrable (hδ : 0 ≤ δ) (hs : 0 < s) (P : Space b m)
    {Z : Ω → EuclideanSpace ℝ (Fin b)} (hz : ∀ i, Integrable (fun a => |Z a i|) μ) :
    Integrable (fun a => ‖shifts δ s P (Z a)‖^2) μ := by
  simp_rw [shifts_sq hδ hs]
  exact integrable_finsetSum _ (fun i _ => (hz i).const_mul _)

theorem metric_change (hδ : 0 ≤ δ) (hs : 0 < s) (P Q : Space b m)
    (z v : EuclideanSpace ℝ (Fin b)) :
    ‖shifts δ s P z - shifts δ s P v‖^2 ≤
      ‖shifts δ s Q z - shifts δ s Q v‖^2 +
        (∑ i, 4*δ*|intensity s (P i)-intensity s (Q i)| * |z i|) +
        (∑ i, 4*δ*|intensity s (P i)-intensity s (Q i)| * |v i|) := by
  rw [shifts_metric hδ hs,shifts_metric hδ hs,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul (le_abs_self (intensity s (P i)-intensity s (Q i)))
      (abs_sub _ _) (abs_nonneg (z i-v i)) (abs_nonneg _)) (show 0 ≤ 4*δ by positivity)
  linarith

run_cmd do
  for result in #[``shifts_continuous, ``shifts_sq, ``shifts_metric, ``shifts_integrable, ``metric_change] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
