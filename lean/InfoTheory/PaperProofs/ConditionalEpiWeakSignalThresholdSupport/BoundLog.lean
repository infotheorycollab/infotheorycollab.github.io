import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Variational
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

namespace Ent
variable {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

def cut (n : ℕ) (r : ℝ) :=
  if r = 0 then -(n:ℝ) else max (-(n:ℝ)) (min (n:ℝ) (log r))

theorem cut_meas (n : ℕ) : Measurable (cut n) := by
  unfold cut
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
    measurable_const (measurable_const.max (measurable_const.min measurable_id.log))

theorem cut_bound (n : ℕ) (r : ℝ) : |cut n r| ≤ n := by
  unfold cut
  split
  · simp
  exact abs_le.mpr ⟨le_max_left _ _,max_le (by simp) (min_le_left _ _)⟩

theorem cut_exp (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : exp (cut n r) ≤ r + exp (-(n:ℝ)) := by
  unfold cut
  split
  · exact le_add_of_nonneg_left hr
  rename_i h
  rw [← Real.exp_log (show 0 < r + exp (-(n:ℝ)) by positivity),Real.exp_le_exp]
  apply max_le
  · rw [← Real.exp_le_exp,Real.exp_log (by positivity)]
    exact le_add_of_nonneg_left hr
  exact (min_le_right _ _).trans (Real.log_le_log (lt_of_le_of_ne hr (Ne.symm h))
    (le_add_of_nonneg_right (exp_pos _).le))

theorem cut_dominated (n : ℕ) {r : ℝ} (hr : r ≠ 0) : |cut n r| ≤ |log r| := by
  rw [cut,if_neg hr]
  have hn : (0:ℝ) ≤ n := by positivity
  exact abs_le.mpr ⟨le_max_of_le_right (le_min
    ((neg_nonpos.mpr (abs_nonneg _)).trans hn) (neg_abs_le _)),
    max_le ((neg_nonpos.mpr hn).trans (abs_nonneg _))
      ((min_le_right _ _).trans (le_abs_self _))⟩

theorem cut_eventually {r : ℝ} (hr : r ≠ 0) :
    ∀ᶠ n : ℕ in atTop, cut n r = log r := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |log r|)] with n hn
  rw [cut,if_neg hr,min_eq_right ((le_abs_self _).trans hn),
    max_eq_right (abs_le.mp hn).1]

def test (P Q : Measure Ω) (n : ℕ) (x : Ω) := cut n (P.rnDeriv Q x).toReal

theorem test_meas (P Q : Measure Ω) (n : ℕ) : Measurable (test P Q n) :=
  (cut_meas n).comp (Measure.measurable_rnDeriv _ _).ennreal_toReal

theorem recover (ha : P ≪ Q) (hi : Integrable (llr P Q) P) :
    Tendsto (fun n => ∫ x, test P Q n x ∂P) atTop (𝓝 (∫ x, llr P Q x ∂P)) := by
  have hp : ∀ᵐ x ∂P, (P.rnDeriv Q x).toReal ≠ 0 := by
    filter_upwards [exp_llr_of_ac P Q ha] with x hx
    exact hx.symm.trans_ne (Real.exp_pos _).ne'
  refine tendsto_integral_of_dominated_convergence (fun x => ‖llr P Q x‖)
    (fun n => (test_meas P Q n).aestronglyMeasurable) hi.norm ?_ ?_
  · intro n
    filter_upwards [hp] with x hx
    exact cut_dominated n hx
  filter_upwards [hp] with x hx
  exact tendsto_const_nhds.congr' ((cut_eventually hx).mono (fun _ h => h.symm))

end Ent

open Lean in
run_cmd do
  for n in #[``Ent.cut_meas, ``Ent.cut_bound, ``Ent.cut_exp, ``Ent.cut_dominated, ``Ent.cut_eventually, ``Ent.test_meas, ``Ent.recover] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
