import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.PoissonAffineSeriesDerivative
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.PoissonDSTRenewalData
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkColumnFloor

/-! Canonical analytic depth and mark solutions to the Poisson equations. -/

noncomputable section

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- Depth generating functions determined by their affine Poisson equation
and the empty-tree value. -/
def canonicalPoissonDepth {s : ℕ} (M : PosMarkov s) : Fin s → ℝ → ℝ :=
  poissonAffineSeries M (fun _ => 1) (fun _ => 1)

/-- Mark generating functions determined by their affine Poisson equation
and the empty-tree value. -/
def canonicalPoissonMark {s : ℕ} (M : PosMarkov s) (i j : Fin s) : ℝ → ℝ :=
  poissonAffineSeries M (fun k => M.P k j) (fun _ => 0) i

/-- The canonical depth series is analytic on the whole real line. -/
theorem canonicalPoissonDepth_analytic {s : ℕ} (M : PosMarkov s)
    (i : Fin s) : AnalyticOnNhd ℝ (canonicalPoissonDepth M i) Set.univ :=
  poissonAffineSeries_analytic M (fun _ => 1) (fun _ => 1)
    (A := 1) zero_le_one (fun _ => by norm_num) (fun _ => by norm_num) i

/-- Each canonical mark coordinate is analytic on the whole real line. -/
theorem canonicalPoissonMark_analytic {s : ℕ} (M : PosMarkov s)
    (i j : Fin s) : AnalyticOnNhd ℝ (canonicalPoissonMark M i j) Set.univ :=
  poissonAffineSeries_analytic M (fun k => M.P k j) (fun _ => 0) (A := 1) zero_le_one
    (fun k => by simpa only [abs_of_nonneg (M.pos k j).le] using (M.P_lt_one k j).le)
    (fun _ => by norm_num) i

/-- The canonical depth series satisfies the affine Poisson equation. -/
theorem canonicalPoissonDepth_equation {s : ℕ} (M : PosMarkov s)
    (i : Fin s) (x : ℝ) :
    deriv (canonicalPoissonDepth M i) x + canonicalPoissonDepth M i x =
      1 + x + ∑ j, canonicalPoissonDepth M j (M.P i j * x) := by
  simpa only [canonicalPoissonDepth, one_mul] using
    poissonAffineSeries_equation M (fun _ => 1) (fun _ => 1)
      (A := 1) zero_le_one (fun _ => by norm_num) (fun _ => by norm_num) i x

/-- The canonical mark series satisfies the affine Poisson equation. -/
theorem canonicalPoissonMark_equation {s : ℕ} (M : PosMarkov s)
    (i j : Fin s) (x : ℝ) :
    deriv (canonicalPoissonMark M i j) x + canonicalPoissonMark M i j x =
      M.P i j + ∑ k, canonicalPoissonMark M k j (M.P i k * x) := by
  simpa only [canonicalPoissonMark, zero_mul, add_zero] using
    poissonAffineSeries_equation M (fun k => M.P k j) (fun _ => 0) (A := 1) zero_le_one
      (fun k => by simpa only [abs_of_nonneg (M.pos k j).le] using (M.P_lt_one k j).le)
      (fun _ => by norm_num) i x

/-- The analytic Poisson equations for every strictly positive finite-state
transition matrix yield normalized renewal data. -/
def canonicalPoissonDSTData {s : ℕ} (M : PosMarkov s) : PoissonDSTData M :=
  poissonDSTData_of_affine_equations M (canonicalPoissonDepth M) (canonicalPoissonMark M)
    (fun i => (canonicalPoissonDepth_analytic M i).contDiff)
    (fun i j => (canonicalPoissonMark_analytic M i j).contDiff)
    (fun i => poissonAffineSeries_zero M _ _ i)
    (fun i _ => poissonAffineSeries_zero M _ _ i)
    (canonicalPoissonDepth_equation M)
    (canonicalPoissonMark_equation M)

/-- For the binary example, the canonical mark mean satisfies the exact
floor needed by the first-harmonic phase argument. -/
theorem canonicalBinary_markMean_ge (hJ : JansonRenewalInput) :
    binaryParam ≤ nonlatticeRenewalLimit binaryCounterexample
      (rewardG binaryCounterexample (canonicalPoissonDSTData binaryCounterexample).uG 0) :=
  binaryCounterexample_markMean_floor (canonicalPoissonDSTData binaryCounterexample) hJ
    (fun i => canonicalPoissonMark binaryCounterexample i 0)
    (fun i => (canonicalPoissonMark_analytic binaryCounterexample i 0).contDiff)
    (fun i => poissonAffineSeries_zero binaryCounterexample _ _ i)
    (fun i x => canonicalPoissonMark_equation binaryCounterexample i 0 x)
    (fun _ _ => rfl)

end InfoTheory.PaperProofs.MarkovLz78Oscillations
