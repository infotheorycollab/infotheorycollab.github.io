import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ExactMomentIdentities
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Lean.Util.CollectAxioms

/-! Probability generating functions are holomorphic on their open unit
disks and extend continuously to the closed disks. -/

open Complex Metric Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- A complex probability series with a bounded coefficient multiplier. -/
def complexPgf {α : Type*} (p : PMF α) (n : α → ℕ) (w : α → ℂ) (z : ℂ) : ℂ :=
  ∑' a, ((p a).toReal : ℂ) * w a * z ^ n a

private theorem pgf_term_bound {α : Type*} (p : PMF α) (n : α → ℕ) (w : α → ℂ)
    (hw : ∀ a, ‖w a‖ ≤ 1) (a : α) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖((p a).toReal : ℂ) * w a * z ^ n a‖ ≤ (p a).toReal := by
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ENNReal.toReal_nonneg]
  exact (mul_le_of_le_one_right (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))
    (pow_le_one₀ (norm_nonneg _) hz)).trans (mul_le_of_le_one_right ENNReal.toReal_nonneg (hw a))

/-- Uniform convergence up to the unit circle follows from total probability
one, without a finite moment assumption. -/
theorem complex_pgf_continuousOn {α : Type*} (p : PMF α) (n : α → ℕ) (w : α → ℂ)
    (hw : ∀ a, ‖w a‖ ≤ 1) : ContinuousOn (complexPgf p n w) (closedBall 0 1) := by
  unfold complexPgf
  refine continuousOn_tsum (u := fun a => (p a).toReal) (fun a => ?_)
    (ENNReal.summable_toReal p.tsum_coe_ne_top) ?_
  · exact (continuous_const.mul ((continuous_id : Continuous (id : ℂ → ℂ)).pow (n a))).continuousOn
  · intro a z hz
    exact pgf_term_bound p n w hw a (by simpa only [mem_closedBall, dist_zero_right] using hz)

/-- The PGF is holomorphic on the open unit disk. -/
theorem complex_pgf_differentiableOn {α : Type*} (p : PMF α) (n : α → ℕ) (w : α → ℂ)
    (hw : ∀ a, ‖w a‖ ≤ 1) : DifferentiableOn ℂ (complexPgf p n w) (ball 0 1) := by
  unfold complexPgf
  refine differentiableOn_tsum_of_summable_norm (u := fun a => (p a).toReal)
    (ENNReal.summable_toReal p.tsum_coe_ne_top) ?_ isOpen_ball ?_
  · intro a
    exact DifferentiableOn.mul (differentiableOn_const (((p a).toReal : ℂ)*w a))
      ((differentiableOn_id : DifferentiableOn ℂ (id : ℂ → ℂ) (ball 0 1)).pow (n a))
  · intro a z hz
    exact pgf_term_bound p n w hw a (by simpa only [mem_ball, dist_zero_right] using
      (show dist z 0 < 1 from hz).le)

/-- A queue PGF evaluated at a fixed complex second coordinate in the
closed unit disk is holomorphic in the first coordinate. -/
theorem complex_queue_pgfs {π : PMF (ℕ × ℕ)} {y : ℂ} (hy : ‖y‖ ≤ 1) :
    let G := fun x : ℂ => ∑' q : ℕ × ℕ, ((π q).toReal : ℂ) * x ^ q.1 * y ^ q.2
    ContinuousOn G (closedBall 0 1) ∧ DifferentiableOn ℂ G (ball 0 1) := by
  have hc (q : ℕ × ℕ) : ‖y ^ q.2‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hy
  have heq : (fun x : ℂ => ∑' q : ℕ × ℕ, ((π q).toReal : ℂ) * x ^ q.1 * y ^ q.2) =
      complexPgf π Prod.fst (fun q => y ^ q.2) := by
    funext x
    unfold complexPgf
    exact tsum_congr fun q => mul_right_comm _ _ _
  dsimp only
  rw [heq]
  exact ⟨complex_pgf_continuousOn π Prod.fst _ hc, complex_pgf_differentiableOn π Prod.fst _ hc⟩

open Lean Elab Command in
run_cmd do
  for n in [``complex_pgf_continuousOn, ``complex_pgf_differentiableOn, ``complex_queue_pgfs] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
