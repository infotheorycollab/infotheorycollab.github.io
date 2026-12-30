import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTTaylor
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.RenewalFourier
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.BinaryDiscrepancy

/-!
# Column bounds for the limiting mark proportions

A columnwise lower bound on Poissonized marks survives the renewal limit
along every lattice phase, and hence survives averaging over the period.
-/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- A mark-coordinate floor valid for every Poisson count passes to the
limiting mark profile at every phase of the lattice. -/
theorem renewalProfileT_lattice_ge_of_poisson_floor {s : ℕ}
    (M : PosMarkov s) (D : PoissonDSTData M) (hJ : JansonRenewalInput)
    {d : ℝ} (hd : M.IsLattice d) (j : Fin s) (m : ℝ)
    (hfloor : ∀ i x, m ≤ D.uG i j x) (i : Fin s) (x : ℝ) :
    m ≤ renewalProfileT M D i x j := by
  have hlim : Tendsto (fun y => D.uG i j y - renewalProfileT M D i y j) atTop (𝓝 0) := by
    have h := ((hJ M _ (D.rewardG_decay j)).2 d hd).2 i
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    rw [renewalProfileT_lattice M D hd]
    have hs := D.uG_eq_renewal i j y
    rw [baselineG_eq_zero_of_one_le M i j hy, sub_zero] at hs
    rw [hs]
  have hphase (n : ℕ) : renewalProfileT M D i (x + (n : ℝ) * d) j =
      renewalProfileT M D i x j := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hrew : x + ((n + 1 : ℕ) : ℝ) * d = (x + (n : ℝ) * d) + d := by
        push_cast
        ring
      rw [hrew, renewalProfileT_lattice M D hd, latticeRenewalLimit_periodic,
        ← renewalProfileT_lattice M D hd, ih]
  have harg : Tendsto (fun n : ℕ => x + (n : ℝ) * d) atTop atTop :=
    tendsto_atTop_add_const_left atTop x (Tendsto.atTop_mul_const hd.1 tendsto_natCast_atTop_atTop)
  have hseq : Tendsto (fun n : ℕ => D.uG i j (x + (n : ℝ) * d)) atTop
      (𝓝 (renewalProfileT M D i x j)) := by
    have h := ((hlim.comp harg).add_const (renewalProfileT M D i x j))
    simp only [zero_add] at h
    refine h.congr fun n => ?_
    change D.uG i j (x + (n : ℝ) * d) - renewalProfileT M D i (x + (n : ℝ) * d) j +
      renewalProfileT M D i x j = D.uG i j (x + (n : ℝ) * d)
    rw [hphase, sub_add_cancel]
  exact ge_of_tendsto' hseq (fun _ => hfloor i _)

/-- The common renewal mark mean satisfies the lower bound for its
transition column whenever the normalized Poisson mark obeys its equation. -/
theorem renewalMarkMean_lattice_ge_column_lower_bound {s : ℕ}
    (M : PosMarkov s) (D : PoissonDSTData M) (hJ : JansonRenewalInput)
    {d : ℝ} (hd : M.IsLattice d) (G : Fin s → ℝ → ℝ) (j : Fin s) (m : ℝ)
    (hG : ∀ i, ContDiff ℝ ⊤ (G i)) (hzero : ∀ i, G i 0 = 0)
    (hrec : ∀ i z, deriv (G i) z + G i z =
      M.P i j + ∑ k, G k (M.P i k * z))
    (hrepr : ∀ i x, D.uG i j x = G i (Real.exp x) / Real.exp x)
    (hm : ∀ i, m ≤ M.P i j) :
    m ≤ nonlatticeRenewalLimit M (rewardG M D.uG j) := by
  have hfloor (i : Fin s) (x : ℝ) : m ≤ D.uG i j x := by
    rw [hrepr]
    simpa using dstMark_log_scaled_increment_ge M G j m hG hzero hrec hm
      i x (u := 0) (v := 1) le_rfl zero_lt_one
  let i : Fin s := ⟨0, M.s_pos⟩
  have hcont : Continuous (fun x => renewalProfileT M D i x j) :=
    (continuous_apply j).comp ((renewal_profiles_from_janson M D hJ).2.1.cont i)
  rw [← renewalProfileT_mean_lattice M D hd i j]
  apply (le_div_iff₀ hd.1).mpr
  have hconst : IntervalIntegrable (fun _ : ℝ => m) volume 0 d :=
    continuous_const.intervalIntegrable 0 d
  have hmean := intervalIntegral.integral_mono hd.1.le hconst (hcont.intervalIntegrable 0 d)
    (fun x => renewalProfileT_lattice_ge_of_poisson_floor M D hJ hd j m hfloor i x)
  simpa [mul_comm] using hmean

/-- The binary example's first-coordinate mean clears the \(v\)-floor in
its phase-sum argument under the Poisson mark equation. -/
theorem binaryCounterexample_markMean_floor (D : PoissonDSTData binaryCounterexample)
    (hJ : JansonRenewalInput) (G : Fin 2 → ℝ → ℝ)
    (hG : ∀ i, ContDiff ℝ ⊤ (G i)) (hzero : ∀ i, G i 0 = 0)
    (hrec : ∀ i z, deriv (G i) z + G i z =
      binaryCounterexample.P i 0 + ∑ k, G k (binaryCounterexample.P i k * z))
    (hrepr : ∀ i x, D.uG i 0 x = G i (Real.exp x) / Real.exp x) :
    binaryParam ≤ nonlatticeRenewalLimit binaryCounterexample
      (rewardG binaryCounterexample D.uG 0) := by
  apply renewalMarkMean_lattice_ge_column_lower_bound binaryCounterexample D hJ
    binaryCounterexample_isLattice G 0 binaryParam hG hzero hrec hrepr
  intro i
  fin_cases i
  · exact le_rfl
  · change binaryParam ≤ 1 - binaryParam ^ 3
    linarith [binaryParam_sep.1]

end InfoTheory.PaperProofs.MarkovLz78Oscillations
