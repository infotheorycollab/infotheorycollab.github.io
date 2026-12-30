import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryComplexPgfEquation
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.Defs
import Mathlib.Probability.Distributions.Poisson.Basic
import Lean.Util.CollectAxioms

/-! The actual Poisson arrival PMF, its generating function, and the
moment facts used by the stationary queue law. -/

open Complex MeasureTheory ProbabilityTheory
open scoped NNReal Nat

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable def alohaPoissonArrivals (lam : ℝ≥0) : PMF ℕ :=
  (poissonMeasure lam).toPMF

theorem aloha_poisson_arrival_atom (lam : ℝ≥0) (n : ℕ) :
    (alohaPoissonArrivals lam n).toReal =
      Real.exp (-(lam : ℝ)) * (lam : ℝ)^n / n.factorial :=
  poissonMeasure_real_singleton lam n

theorem aloha_poisson_arrival_toMeasure (lam : ℝ≥0) :
    (alohaPoissonArrivals lam).toMeasure = poissonMeasure lam :=
  Measure.toPMF_toMeasure _

theorem aloha_poisson_arrival_pgf (lam : ℝ≥0) (z : ℂ) :
    complexArrivalPgf (alohaPoissonArrivals lam) z = poissonPGF (lam : ℝ) z := by
  unfold complexArrivalPgf complexPgf poissonPGF
  simp only [id_eq,one_mul]
  simp_rw [aloha_poisson_arrival_atom]
  calc
    _ = ∑' n : ℕ, ((Real.exp (-(lam : ℝ)) : ℝ) : ℂ) * (((lam : ℝ) : ℂ)*z)^n / n.factorial := by
      apply tsum_congr
      intro n
      push_cast
      rw [mul_pow]
      ring
    _ = ((Real.exp (-(lam : ℝ)) : ℝ) : ℂ) * ∑' n : ℕ, (((lam : ℝ) : ℂ)*z)^n / n.factorial := by
      simp_rw [mul_div_assoc]
      exact tsum_mul_left
    _ = _ := by
      rw [(NormedSpace.expSeries_div_hasSum_exp (((lam : ℝ) : ℂ)*z)).tsum_eq,
        ← exp_eq_exp_ℂ,Complex.ofReal_exp,← Complex.exp_add]
      push_cast
      congr 1
      ring

open Lean Elab Command in
run_cmd do
  for n in [``aloha_poisson_arrival_atom, ``aloha_poisson_arrival_toMeasure, ``aloha_poisson_arrival_pgf] do
    let axioms := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless axioms.isEmpty do
      throwError "{n} depends on disallowed axioms {axioms}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
