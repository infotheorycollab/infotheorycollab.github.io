import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Cone
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Real MeasureTheory Metric intervalIntegral

variable {t : ℝ}

theorem body_step (m : ℕ) (ht : 0 ≤ t) (hu : t < 1) :
    ((m:ℝ)+3) * body (m+2) t + t * slice (m+2) t = (m+2) * body m t := by
  have hc : Continuous (fun y => y * slice (m+2) y) := continuous_id'.mul (slice_cont (m+2))
  let g := fun x => ((m:ℝ)+3)*slice (m+2) x - (m+2)*slice m x
  have hg : Continuous g := by unfold g slice; fun_prop
  have hd : ∀ x ∈ Set.Ioo t 1, HasDerivAt (fun y => y * slice (m+2) y) (g x) x := by
    intro x hx
    have hp : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
    have h := (hasDerivAt_id' x).mul
      ((((hasDerivAt_id' x).pow 2).const_sub (1:ℝ)).sqrt hp.ne' |>.pow (m+2))
    have hs := sqrt_pos_of_pos hp
    unfold g slice
    convert h using 1
    push_cast
    simp only [Pi.pow_apply, pow_one, one_mul]
    rw [pow_succ (√(1-x^2)) m, pow_add (√(1-x^2)) m 2, sq_sqrt hp.le]
    field_simp
    <;> ring
  have he := integral_eq_sub_of_hasDerivAt_of_le hu.le hc.continuousOn hd
    (hg.intervalIntegrable _ _)
  unfold g at he
  rw [intervalIntegral.integral_sub (by unfold slice; exact Continuous.intervalIntegrable (by fun_prop) _ _)
    (by unfold slice; exact Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, show slice (m+2) 1 = 0 by simp [slice]] at he
  unfold body
  linarith

theorem cone_formula (m : ℕ) (ht : 0 < t) (hu : t < 1) :
    volume.real (cone (m+2) t) / v (m+3) = body m t / Z (m+2) := by
  rw [cone_volume _ ht hu, v_ratio (m+2), wallis_step (m+1), Z,
    show m+2-1=m+1 by omega]
  push_cast
  have hp := v_pos (m+2)
  have hq := wallis_pos (m+1)
  have hs := body_step m ht.le hu
  rw [show (m:ℝ)+2+1=m+3 by ring, show (m:ℝ)+1+1=m+2 by ring,
    show (m:ℝ)+1+2=m+3 by ring]
  field_simp
  <;> linarith

open Lean in
run_cmd do
  for result in [``body_step, ``cone_formula] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
