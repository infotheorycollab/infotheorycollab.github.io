import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.HalfLineStructure

/-! The conditions on half-line measures in the Gaussian KKT system. -/

open scoped ENNReal Topology
open Filter MeasureTheory Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- The Gaussian KKT gap of an inward-coordinate measure. -/
noncomputable def halfLineGaussianGap (μ : Measure ℝ) (x : ℝ) : ℝ :=
  -gaussEntropyH0 - ∫ t : ℝ, gaussPdf (t - x) * Real.log (∫ u, gaussPdf (t - u) ∂μ)

/-- The measure and Gaussian KKT conditions in Theorem 4(1). -/
structure HalfLineGaussianKKT (μ : Measure ℝ) : Prop where
  nonnegative_support : μ (Iio 0) = 0
  nonzero : μ univ ≠ 0
  bounded_unit_mass : ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, 0 ≤ t →
    μ (Icc t (t + 1)) ≤ ENNReal.ofReal M
  nonpositive_gap : ∀ x : ℝ, 0 ≤ x → halfLineGaussianGap μ x ≤ 0
  zero_on_support : ∀ x ∈ μ.support, halfLineGaussianGap μ x = 0

/-- The discrete cell bound implies a uniform bound on every closed unit interval. -/
lemma halfLine_bounded_unit_mass_of_cells {μ : Measure ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hcell : ∀ j : ℕ, μ (Ico (j : ℝ) ((j : ℝ) + 1)) ≤ ENNReal.ofReal M)
    (t : ℝ) (ht : 0 ≤ t) : μ (Icc t (t + 1)) ≤ ENNReal.ofReal (M + M) := by
  let j := Nat.floor t
  have hjlo : (j : ℝ) ≤ t := Nat.floor_le ht
  have hjhi : t < (j : ℝ) + 1 := Nat.lt_floor_add_one t
  have hcover : Icc t (t + 1) ⊆ Ico (j : ℝ) ((j : ℝ) + 1) ∪
      Ico ((j : ℝ) + 1) ((j : ℝ) + 1 + 1) := by
    intro y hy
    by_cases hyj : y < (j : ℝ) + 1
    · exact Or.inl ⟨hjlo.trans hy.1, hyj⟩
    · exact Or.inr ⟨le_of_not_gt hyj, by linarith [hy.2]⟩
  calc
    μ (Icc t (t + 1)) ≤ μ (Ico (j : ℝ) ((j : ℝ) + 1)) +
        μ (Ico ((j : ℝ) + 1) ((j : ℝ) + 1 + 1)) :=
      (measure_mono hcover).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal M + ENNReal.ofReal M := by
      exact add_le_add (hcell j) (by simpa only [Nat.cast_succ] using hcell (j + 1))
    _ = ENNReal.ofReal (M + M) := (ENNReal.ofReal_add hM hM).symm

private lemma halfLine_gaussian_tilt {μ : Measure ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hsupp : μ (Iio 0) = 0)
    (hcell : ∀ j : ℕ, μ (Ico (j : ℝ) ((j : ℝ) + 1)) ≤ ENNReal.ofReal M) :
    let tilted := μ.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (-(x ^ 2) / 2)))
    IsFiniteMeasure tilted ∧ ∀ k : ℝ, 0 < k → Integrable (fun x : ℝ => Real.exp (k * |x|)) tilted := by
  dsimp only
  obtain ⟨_, _, hA⟩ := integral_exp_neg_sq_le_of_cell_bound hM
    (show (0 : ℝ) < 1 / 2 by norm_num) hsupp hcell
  obtain ⟨_, _, hB⟩ := integral_exp_neg_sq_le_of_cell_bound hM
    (show (0 : ℝ) < 1 / 4 by norm_num) hsupp hcell
  constructor
  · refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint : Integrable (fun x : ℝ => Real.exp (-(x ^ 2) / 2)) μ := by
      convert (hA 0).1 using 1
      ext x
      congr 1
      ring
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => (Real.exp_pos _).le)).mp hint.2
  · intro k hk
    rw [integrable_withDensity_iff_integrable_smul₀'
      (by fun_prop : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-(x ^ 2) / 2)))).aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have heq (x : ℝ) : (ENNReal.ofReal (Real.exp (-(x ^ 2) / 2))).toReal • Real.exp (k * |x|) =
        Real.exp (-(x ^ 2) / 2) * Real.exp (k * |x|) := by
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
    simp_rw [heq]
    refine ((hB 0).1.const_mul (Real.exp (k ^ 2))).mono'
      (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
      ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [zero_sub, neg_sq, ← sq_abs x]
    nlinarith [sq_nonneg (|x| / 2 - k)]

/-- Measures satisfying the printed conditions give the half-line objects used
by the analytic uniqueness theorem. -/
noncomputable def HalfLineGaussianKKT.toSolution {μ : Measure ℝ} (h : HalfLineGaussianKKT μ) :
    HalfLineKKTSol := by
  let M := Classical.choose h.bounded_unit_mass
  have hM : 0 < M := (Classical.choose_spec h.bounded_unit_mass).1
  have hunit := (Classical.choose_spec h.bounded_unit_mass).2
  have hcell (j : ℕ) : μ (Ico (j : ℝ) ((j : ℝ) + 1)) ≤ ENNReal.ofReal M :=
    (measure_mono Ico_subset_Icc_self).trans (hunit j (Nat.cast_nonneg j))
  have hconv := gaussConv_continuous_and_pos hM h.nonnegative_support h.nonzero hcell
  have htilt := halfLine_gaussian_tilt hM.le h.nonnegative_support hcell
  have hsupp : ∀ᵐ x ∂μ, x ∈ μ.support := Measure.support_mem_ae
  exact {
    μ := μ
    supp_nonneg := h.nonnegative_support
    nonzero := h.nonzero
    cell_bound := ⟨M, hM, hcell⟩
    q := fun t => ∫ u, gaussPdf (t - u) ∂μ
    q_eq := fun _ => rfl
    q_pos := hconv.2
    q_cont := hconv.1
    kkt_le := h.nonpositive_gap
    kkt_ae_eq := hsupp.mono h.zero_on_support
    tilted_finite := htilt.1
    tilted_exp_moments := htilt.2
  }

theorem HalfLineKKTSol.gap_eq_halfLineGaussianGap (sol : HalfLineKKTSol) :
    sol.gap = halfLineGaussianGap sol.μ := by
  funext x
  simp only [HalfLineKKTSol.gap, halfLineGaussianGap, sol.q_eq]

theorem HalfLineKKTSol.satisfies_halfLineGaussianKKT (sol : HalfLineKKTSol) :
    HalfLineGaussianKKT sol.μ := by
  refine ⟨sol.supp_nonneg, sol.nonzero, ?_, ?_, ?_⟩
  · obtain ⟨M, hM, hcell⟩ := sol.cell_bound
    exact ⟨M + M, by positivity, halfLine_bounded_unit_mass_of_cells hM.le hcell⟩
  · rw [← sol.gap_eq_halfLineGaussianGap]
    exact sol.kkt_le
  · rw [← sol.gap_eq_halfLineGaussianGap]
    exact fun _ hx => sol.gap_eq_zero_on_support hx

/-- Uniqueness holds for all measures satisfying the printed Gaussian KKT
system with bounded unit-interval masses. -/
theorem halfLineGaussianKKT_unique {μ ν : Measure ℝ}
    (hμ : HalfLineGaussianKKT μ) (hν : HalfLineGaussianKKT ν) : μ = ν :=
  halfline_kkt_uniqueness_unconditional hμ.toSolution hν.toSolution

/-- The half-line Gaussian KKT system has one measure, with the support and
boundary properties in Theorem 4(1). Shamai's optimizer existence is used at
zero dark current to construct the measure. -/
theorem theorem4_halfline_gaussian_kkt
    (hOpt : ∀ A : ℝ, 0 < A → Nonempty (ShamaiOptimizer 0 A)) :
    ∃ μ : Measure ℝ, HalfLineGaussianKKT μ ∧
      (∀ ν : Measure ℝ, HalfLineGaussianKKT ν → ν = μ) ∧
      (∀ K : Set ℝ, IsCompact K → (K ∩ μ.support).Finite) ∧
      ¬ BddAbove μ.support ∧ deriv (halfLineGaussianGap μ) 0 < 0 ∧
      (1 / 2 : ℝ) < halfLineGaussianGap μ (-1) ∧ μ.real {0} ∈ Ioo 0 1 := by
  let A (n : ℕ) := ((n : ℝ) + 1) ^ 2
  have hA (n : ℕ) : 0 < A n := by dsimp [A]; positivity
  let opt (n : ℕ) : ShamaiOptimizer 0 (A n) := Classical.choice (hOpt (A n) (hA n))
  have hS : Tendsto (fun n => A n / Real.sqrt (A n + 0)) atTop atTop := by
    have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    refine hn.congr ?_
    intro n
    dsimp [A]
    rw [add_zero, Real.sqrt_sq (by positivity)]
    rw [pow_two, mul_div_cancel_right₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)]
  obtain ⟨sol, _, hF0, hFneg, _, _⟩ := theorem4_edge_limit_complete.1
    (lam₀ := fun _ => 0) (fun _ => le_rfl) hA hS opt
  obtain ⟨hfinite, hunbounded, hderiv, hmass⟩ := sol.edge_structure hF0 hFneg
  refine ⟨sol.μ, sol.satisfies_halfLineGaussianKKT,
    fun ν hν => halfLineGaussianKKT_unique hν sol.satisfies_halfLineGaussianKKT,
    hfinite, hunbounded, ?_, ?_, hmass⟩
  · rw [← sol.gap_eq_halfLineGaussianGap]
    exact hderiv
  · rw [← sol.gap_eq_halfLineGaussianGap]
    exact hFneg

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
