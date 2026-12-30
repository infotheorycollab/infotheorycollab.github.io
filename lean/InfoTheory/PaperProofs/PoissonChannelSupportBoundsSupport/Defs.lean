/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.Problems.PoissonChannelDiscreteCapacity
import InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeakSupport.CellMass
import InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeakSupport.FrozenInterface
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# Common Definitions for Poisson Channel Support Bounds

Shared notation and core objects for the formalization of
`paper/poisson-channel-support-bounds/main.tex`:
* `poissonPmf u y = exp(-u) u^y / y!` (identical to `poissonTrans 0 u y` and `poissonTrans lam₀ x y`
  for `u = x + lam₀`),
* nat-unit mutual information `dtpcMI`, capacity `dtpcCap`,
* square-root coordinate `rootCoord u = 2√u`, unit root cells `unitCell j`,
* symmetrized KL kernel `symKL h k = (h - k) log (h / k)`,
* central binomial weights `centralBinomWeight y = 4^y (y!)^2 / (2y)!`,
* modified digamma output weights `digammaWeight y`,
* constants `c₀ = (2e)^(-1/2)`, `cStar = (2πe)^(-1/2)`, `h₀ = (1/2) log (2πe)`.
-/

open scoped BigOperators Topology
open Filter Real Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

/-- Poisson PMF `p_u(y) = e^{-u} u^y / y!`. -/
noncomputable def poissonPmf (u : ℝ) (y : ℕ) : ℝ :=
  Real.exp (-u) * u ^ y / (y.factorial : ℝ)

lemma poissonPmf_eq_poissonTrans (lam₀ x : ℝ) (y : ℕ) :
    poissonPmf (x + lam₀) y = poissonTrans lam₀ x y := by
  simp [poissonPmf, poissonTrans, fact_eq_factorial]

lemma poissonPmf_eq_poissonTrans_zero (u : ℝ) (y : ℕ) :
    poissonPmf u y = poissonTrans 0 u y := by
  simpa using poissonPmf_eq_poissonTrans 0 u y

lemma poissonPmf_nonneg {u : ℝ} (hu : 0 ≤ u) (y : ℕ) : 0 ≤ poissonPmf u y := by
  rw [poissonPmf]; positivity

lemma poissonPmf_pos {u : ℝ} (hu : 0 < u) (y : ℕ) : 0 < poissonPmf u y := by
  rw [poissonPmf]; positivity

lemma poissonPmf_zero_zero : poissonPmf 0 0 = 1 := by
  simp [poissonPmf]

lemma poissonPmf_zero_succ (y : ℕ) : poissonPmf 0 (y + 1) = 0 := by
  simp [poissonPmf]

lemma poissonPmf_hasSum_one {u : ℝ} (hu : 0 ≤ u) : HasSum (poissonPmf u) 1 := by
  have h : poissonPmf u = poissonTrans 0 u := funext (poissonPmf_eq_poissonTrans_zero u)
  rw [h]
  exact poisson_hasSum_one hu

lemma poissonPmf_hasSum_mean {u : ℝ} (hu : 0 ≤ u) :
    HasSum (fun y : ℕ => poissonPmf u y * (y : ℝ)) u := by
  simpa only [poissonPmf_eq_poissonTrans_zero] using poisson_hasSum_mean hu

lemma poissonPmf_hasSum_second {u : ℝ} (hu : 0 ≤ u) :
    HasSum (fun y : ℕ => poissonPmf u y * (y : ℝ) ^ 2) (u ^ 2 + u) := by
  simpa only [poissonPmf_eq_poissonTrans_zero] using poisson_hasSum_second hu

/-- CountableLaw wrapper for `poissonPmf u` (`u ≥ 0`). -/
noncomputable def poissonCountableLaw (u : ℝ) (hu : 0 ≤ u) : CountableLaw :=
  poissonLaw u hu

/-- Output PMF induced by a finite discrete input `(pts, w)` with dark current `lam₀`. -/
noncomputable def outputPmf (lam₀ : ℝ) {k : ℕ} (pts : Fin k → ℝ) (w : ProbDist (Fin k))
    (y : ℕ) : ℝ :=
  ∑ i : Fin k, w.pmf i * poissonPmf (pts i + lam₀) y

/-- Mutual information in nats for a finite discrete input on the DTPC with dark current `lam₀`. -/
noncomputable def dtpcMINats (lam₀ : ℝ) {k : ℕ} (pts : Fin k → ℝ) (w : ProbDist (Fin k)) : ℝ :=
  Real.log 2 * dtpcDiscreteMI lam₀ k pts w

/-- Capacity in nats `C_DTPC(λ₀, A, μ)`. -/
noncomputable def dtpcCapNats (lam₀ A mu : ℝ) : ℝ :=
  Real.log 2 * dtpcCapacity lam₀ A mu

/-- Square-root coordinate `r(u) = 2√u`. -/
noncomputable def rootCoord (u : ℝ) : ℝ := 2 * Real.sqrt u

/-- Unit root cell `J_j = {u ≥ 0 | j ≤ 2√u < j + 1}`. -/
def unitCell (j : ℕ) : Set ℝ :=
  { u : ℝ | 0 ≤ u ∧ (j : ℝ) ≤ rootCoord u ∧ rootCoord u < (j : ℝ) + 1 }

/-- Standard Gaussian density `φ(t) = (2π)^{-1/2} exp(-t^2/2)`. -/
noncomputable def gaussPdf (t : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2)

/-- Standard Gaussian differential entropy `h₀ = (1/2) log (2π e)`. -/
noncomputable def h₀ : ℝ := Real.log (2 * Real.pi * Real.exp 1) / 2

/-- Constant `c₀ = (2e)^{-1/2}`. -/
noncomputable def c₀ : ℝ := (Real.sqrt (2 * Real.exp 1))⁻¹

/-- Constant `c_* = (2π e)^{-1/2}`. -/
noncomputable def cStar : ℝ := (Real.sqrt (2 * Real.pi * Real.exp 1))⁻¹

/-- Symmetrized KL integrand `J(h, k) = (h - k) log (h / k)`. -/
noncomputable def symKL (h k : ℝ) : ℝ := (h - k) * Real.log (h / k)

lemma symKL_nonneg {h k : ℝ} (hh : 0 < h) (hk : 0 < k) : 0 ≤ symKL h k := by
  unfold symKL
  rcases le_total k h with hkh | hhk
  · exact mul_nonneg (sub_nonneg.mpr hkh) (Real.log_nonneg ((one_le_div hk).mpr hkh))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hhk)
      (Real.log_nonpos (div_pos hh hk).le ((div_le_one hk).mpr hhk))

/-- Central binomial weight `w_y = 4^y (y!)^2 / (2y)!`. -/
noncomputable def centralBinomWeight (y : ℕ) : ℝ :=
  (4 : ℝ) ^ y * ((y.factorial : ℝ) ^ 2) / ((2 * y).factorial : ℝ)

lemma centralBinomWeight_zero : centralBinomWeight 0 = 1 := by
  simp [centralBinomWeight]

lemma centralBinomWeight_pos (y : ℕ) : 0 < centralBinomWeight y := by
  unfold centralBinomWeight
  positivity

lemma centralBinomWeight_succ (y : ℕ) :
    centralBinomWeight (y + 1) = centralBinomWeight y * (2 * (y : ℝ) + 2) / (2 * (y : ℝ) + 1) := by
  unfold centralBinomWeight
  have h1 : (2 * (y + 1)).factorial = (2 * y + 2) * ((2 * y + 1) * (2 * y).factorial) := by
    rw [show 2 * (y + 1) = (2 * y + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  rw [h1, Nat.factorial_succ, pow_succ]
  push_cast
  have hfac1 : ((2 * y).factorial : ℝ) ≠ 0 := by positivity
  have hfac2 : (2 * (y : ℝ) + 1) ≠ 0 := by positivity
  have hfac3 : (2 * (y : ℝ) + 2) ≠ 0 := by positivity
  field_simp
  ring

lemma one_le_centralBinomWeight (y : ℕ) : 1 ≤ centralBinomWeight y := by
  induction y with
  | zero => simp [centralBinomWeight_zero]
  | succ y ih =>
    rw [centralBinomWeight_succ]
    have hpos : (0 : ℝ) < 2 * (y : ℝ) + 1 := by positivity
    rw [le_div_iff₀ hpos]
    nlinarith

/-- Real digamma function `ψ(x) = Re(Complex.digamma x)`. -/
noncomputable def realDigamma (x : ℝ) : ℝ :=
  (Complex.digamma (x : ℂ)).re

/-- Modified digamma output weight `q(0) = e^{-1}`, `q(y) = exp(y ψ(y) - y) / y!` for `y ≥ 1`. -/
noncomputable def digammaWeight : ℕ → ℝ
  | 0 => Real.exp (-1)
  | y + 1 => Real.exp (((y + 1 : ℕ) : ℝ) * realDigamma ((y + 1 : ℕ) : ℝ) - ((y + 1 : ℕ) : ℝ)) /
      ((y + 1).factorial : ℝ)

lemma digammaWeight_pos (y : ℕ) : 0 < digammaWeight y := by
  cases y with
  | zero => simp [digammaWeight, Real.exp_pos]
  | succ y => unfold digammaWeight; positivity

/-- Relative entropy `D(p_u ‖ q)` for a positive output sequence `q : ℕ → ℝ`. -/
noncomputable def poissonKL (u : ℝ) (q : ℕ → ℝ) : ℝ :=
  countableRelativeEntropy (poissonPmf u) q

/-- Relating `dtpcMINats` (for any `lam₀ ≥ 0`) to `countableMI` on shifted intensities `pts i + lam₀`. -/
lemma dtpcMINats_eq_countableMI {lam₀ : ℝ} (hlam : 0 ≤ lam₀) {k : ℕ}
    (pts : Fin k → ℝ) (hpts : ∀ i, 0 ≤ pts i) (w : ProbDist (Fin k)) :
    dtpcMINats lam₀ pts w =
      countableMI w (poissonRows (fun i => pts i + lam₀) (fun i => add_nonneg (hpts i) hlam)) := by
  have hshift : dtpcDiscreteMI lam₀ k pts w = dtpcDiscreteMI 0 k (fun i => pts i + lam₀) w := by
    unfold dtpcDiscreteMI
    simp [poissonTrans]
  unfold dtpcMINats
  rw [hshift, ← countableMI_eq_frozen (fun i => pts i + lam₀) (fun i => add_nonneg (hpts i) hlam) w]

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
