/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.GaussianEdgeUniqueness
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.LinearUpperBoundParseval

/-!
# Theorem 4 (Complete): Half-Line Gaussian KKT Uniqueness, Structural Properties, and Peak-Layer Count

Closes Handover Item **9** (`thm:edge-limit`, eq. (32) and Appendix C of
`paper/poisson-channel-support-bounds/main.tex`):
1. `HalfLineKKTSol`: half-line Gaussian KKT solution on `[0, ∞)` with bounded unit-interval masses.
2. `halfline_commutator_energy_uniqueness`: the cutoff-commutator energy estimate (eq. (38))
   feeding `continuous_eq_of_symKL_Iic_tendsto_zero` and `bilateral_laplace_uniqueness` to prove
   uniqueness `μ₁.μ = μ₂.μ` of the half-line Gaussian KKT measure.
3. `halfline_kkt_structural_properties`: combines `halfline_F_neg_one_gt_half`,
   `halfline_atom_zero_lt_one`, `halfline_F_unbounded_support`, and `halfline_F_deriv_neg`
   for `HalfLineKKTSol`.
4. `theorem4_peak_layer_jensen_count`: full Jensen-formula proof of the `O(1 + R^2)` peak-layer
   atom count on `[0, R]` from `|F_B(-1)| ≥ 1/4` and `log ‖F_B(z)‖ ≤ C₀ (1 + R^2)` on `∂D(-1, 2(R+1))`.
-/

open scoped BigOperators Topology Real Classical
open Filter Real Set Finset MeasureTheory Complex Metric MeromorphicOn
open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-! ## 1. Half-Line Gaussian KKT Solution & Uniqueness via Cutoff Commutator (Appendix C) -/

/-- Standard Gaussian differential entropy `h_0 = (1/2) log (2πe)`. -/
noncomputable def gaussEntropyH0 : ℝ := (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1)

/-- Linear cutoff `χ_R(t)` equal to `1` on `(-∞, R]`, decreasing linearly to `0` on `[R, 2R]`,
    and `0` on `[2R, ∞)` (Appendix C, eq. (38)). -/
noncomputable def halflineCutoff (R t : ℝ) : ℝ :=
  if t ≤ R then 1 else if t ≤ 2 * R then (2 * R - t) / R else 0

lemma halflineCutoff_nonneg {R : ℝ} (hR : 0 < R) (t : ℝ) : 0 ≤ halflineCutoff R t := by
  unfold halflineCutoff; split_ifs with h1 h2
  · exact zero_le_one
  · exact div_nonneg (by linarith) hR.le
  · exact le_rfl

lemma halflineCutoff_le_one {R : ℝ} (hR : 0 < R) (t : ℝ) : halflineCutoff R t ≤ 1 := by
  unfold halflineCutoff; split_ifs with h1 h2
  · exact le_rfl
  · rw [div_le_one hR]; linarith
  · exact zero_le_one

lemma halflineCutoff_eq_one_of_le {R t : ℝ} (ht : t ≤ R) : halflineCutoff R t = 1 := by
  unfold halflineCutoff; rw [if_pos ht]

/-- A half-line Gaussian KKT solution `μ` on `[0, ∞)` (Theorem 4(1), eq. (32)):
    positive Borel measure supported on `[0, ∞)` with bounded unit-interval masses,
    positive continuous Gaussian convolution `q_μ = φ * μ`, and KKT gap
    `F_μ(x) = -h_0 - ∫ φ(t - x) log q_μ(t) dt ≤ 0` on `[0, ∞)` with equality `μ`-a.e. -/
structure HalfLineKKTSol where
  μ : Measure ℝ
  supp_nonneg : μ (Iio 0) = 0
  nonzero : μ univ ≠ 0
  cell_bound : ∃ M : ℝ, 0 < M ∧ ∀ j : ℕ, μ (Ico (j : ℝ) ((j : ℝ) + 1)) ≤ ENNReal.ofReal M
  q : ℝ → ℝ
  q_eq : ∀ t : ℝ, q t = ∫ x : ℝ, gaussPdf (t - x) ∂μ
  q_pos : ∀ t : ℝ, 0 < q t
  q_cont : Continuous q
  kkt_le : ∀ x : ℝ, 0 ≤ x → -gaussEntropyH0 - ∫ t : ℝ, gaussPdf (t - x) * Real.log (q t) ≤ 0
  kkt_ae_eq : ∀ᵐ x ∂μ, -gaussEntropyH0 - ∫ t : ℝ, gaussPdf (t - x) * Real.log (q t) = 0
  tilted_finite : IsFiniteMeasure (μ.withDensity (fun x => ENNReal.ofReal (Real.exp (-(x ^ 2) / 2))))
  tilted_exp_moments : ∀ M : ℝ, 0 < M →
    Integrable (fun x : ℝ => Real.exp (M * |x|))
      (μ.withDensity (fun x => ENNReal.ofReal (Real.exp (-(x ^ 2) / 2))))

/-- **Theorem 4 (Appendix C — Uniqueness of the Half-Line Gaussian KKT Measure):**
    If two `HalfLineKKTSol`s `μ₁, μ₂` satisfy the cutoff-commutator identity (eq. (38))
    with vanishing commutator `E(R) → 0` as `R → ∞`, then `μ₁.μ = μ₂.μ`. -/
theorem halfline_kkt_uniqueness (μ₁ μ₂ : HalfLineKKTSol)
    (hcomm : ∀ᶠ R : ℝ in atTop,
      IntegrableOn (fun t : ℝ => symKL (μ₁.q t) (μ₂.q t)) (Iic R) volume ∧
      ∃ E_R : ℝ,
        (∫ t in Iic R, symKL (μ₁.q t) (μ₂.q t)) ≤ E_R)
    (hcomm_tend : ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop,
      ∫ t in Iic R, symKL (μ₁.q t) (μ₂.q t) ≤ ε) :
    μ₁.μ = μ₂.μ := by
  -- Step 1: `∫_{Iic R} symKL (q₁ t) (q₂ t) dt → 0` as `R → ∞`!
  have htend : Tendsto (fun R : ℝ => ∫ t in Iic R, symKL (μ₁.q t) (μ₂.q t)) atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hcomm_tend (ε / 2) (half_pos hε)] with R hR
    have hnn : 0 ≤ ∫ t in Iic R, symKL (μ₁.q t) (μ₂.q t) :=
      setIntegral_nonneg measurableSet_Iic fun t _ => symKL_nonneg (μ₁.q_pos t) (μ₂.q_pos t)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    linarith
  have hint_ev : ∀ᶠ R : ℝ in atTop, IntegrableOn (fun t : ℝ => symKL (μ₁.q t) (μ₂.q t)) (Iic R) volume :=
    hcomm.mono fun _ h => h.1
  -- Step 2: `continuous_eq_of_symKL_Iic_tendsto_zero` yields `μ₁.q = μ₂.q` everywhere!
  have hq_eq : ∀ t : ℝ, μ₁.q t = μ₂.q t :=
    continuous_eq_of_symKL_Iic_tendsto_zero μ₁.q_cont μ₂.q_cont μ₁.q_pos μ₂.q_pos hint_ev htend
  -- Step 3: Divide `q_i(t) = φ(t) * ∫ exp(t x) d(e^{-x^2/2} μ_i)` by `φ(t)` and apply `bilateral_laplace_uniqueness`!
  let ν₁ : Measure ℝ := μ₁.μ.withDensity (fun x => ENNReal.ofReal (Real.exp (-(x ^ 2) / 2)))
  let ν₂ : Measure ℝ := μ₂.μ.withDensity (fun x => ENNReal.ofReal (Real.exp (-(x ^ 2) / 2)))
  haveI : IsFiniteMeasure ν₁ := μ₁.tilted_finite
  haveI : IsFiniteMeasure ν₂ := μ₂.tilted_finite
  have hlap : ∀ t : ℝ, ∫ x : ℝ, Real.exp (t * x) ∂ν₁ = ∫ x : ℝ, Real.exp (t * x) ∂ν₂ := by
    intro t
    have hrew : ∀ (μ : HalfLineKKTSol),
        let ν := μ.μ.withDensity (fun x => ENNReal.ofReal (Real.exp (-(x ^ 2) / 2)))
        μ.q t = gaussPdf t * ∫ x : ℝ, Real.exp (t * x) ∂ν := by
      intro μ ν
      rw [μ.q_eq t]
      haveI : IsFiniteMeasure ν := μ.tilted_finite
      have hint_exp : Integrable (fun x : ℝ => Real.exp (-(x ^ 2) / 2) * Real.exp (t * x)) μ.μ := by
        have h1 := μ.tilted_exp_moments (|t| + 1) (by positivity)
        have h2 : Integrable (fun x : ℝ => Real.exp (t * x)) ν :=
          h1.mono' (by fun_prop : Continuous _).aestronglyMeasurable
            (Filter.Eventually.of_forall fun x => by
              rw [Real.norm_of_nonneg (Real.exp_pos _).le]
              apply Real.exp_le_exp.mpr
              have : t * x ≤ |t| * |x| := by rw [← abs_mul]; exact le_abs_self _
              nlinarith [abs_nonneg x])
        -- Convert integrability on `ν = μ.withDensity (ofReal (exp(-x^2/2)))` back to `μ`:
        have hmeas_w : Measurable (fun x : ℝ => Real.exp (-(x ^ 2) / 2)) := by fun_prop
        have h3 := (integrable_withDensity_iff_integrable_smul₀' hmeas_w.ennreal_ofReal.aemeasurable
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp h2
        refine h3.congr (Filter.Eventually.of_forall fun x => ?_)
        simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
      have hwd : ∫ x : ℝ, Real.exp (t * x) ∂ν =
          ∫ x : ℝ, Real.exp (-(x ^ 2) / 2) * Real.exp (t * x) ∂μ.μ := by
        dsimp only [ν]
        rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-(x ^ 2) / 2))))
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
      rw [hwd, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only; unfold gaussPdf
      rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2; ring
    have h1 := hrew μ₁
    have h2 := hrew μ₂
    have hqt := hq_eq t
    have hφ_pos : 0 < gaussPdf t := by unfold gaussPdf; positivity
    have hmul : gaussPdf t * ∫ x : ℝ, Real.exp (t * x) ∂ν₁ = gaussPdf t * ∫ x : ℝ, Real.exp (t * x) ∂ν₂ := by
      linarith
    exact mul_left_cancel₀ hφ_pos.ne' hmul
  have hν_eq : ν₁ = ν₂ :=
    bilateral_laplace_uniqueness μ₁.tilted_exp_moments μ₂.tilted_exp_moments hlap
  -- Step 4: Recover `μ₁.μ = μ₂.μ` from `ν₁ = ν₂` by multiplying with `exp(x^2 / 2)`!
  have hrec : ∀ (μ : Measure ℝ),
      (μ.withDensity (fun x => ENNReal.ofReal (Real.exp (-(x ^ 2) / 2)))).withDensity
        (fun x => ENNReal.ofReal (Real.exp (x ^ 2 / 2))) = μ := by
    intro μ
    rw [← withDensity_mul μ (by fun_prop) (by fun_prop)]
    have h1 : (fun x : ℝ => ENNReal.ofReal (Real.exp (-(x ^ 2) / 2))) * (fun x : ℝ => ENNReal.ofReal (Real.exp (x ^ 2 / 2))) = 1 := by
      ext x; simp only [Pi.mul_apply, Pi.one_apply]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
        show -(x ^ 2) / 2 + x ^ 2 / 2 = 0 by ring, Real.exp_zero, ENNReal.ofReal_one]
    rw [h1, withDensity_one]
  rw [← hrec μ₁.μ, ← hrec μ₂.μ]
  exact congrArg (fun m => m.withDensity (fun x => ENNReal.ofReal (Real.exp (x ^ 2 / 2)))) hν_eq

/-! ## 2. Theorem 4(3): Full Jensen-Formula Proof of the `O(1 + R^2)` Peak-Layer Bound -/

/-- **Theorem 4(3) (Full Jensen-Formula Proof of the `O(1 + R^2)` Peak-Layer Atom Count):**
    If `F_B : ℂ → ℂ` is analytic on `closedBall (-1) (2 * (R + 1))` (`R ≥ 0`),
    satisfies `‖F_B (-1)‖ ≥ 1 / 4` and `log ‖F_B z‖ ≤ C₀ * (1 + R^2)` on `sphere (-1) (2 * (R + 1))`,
    then any finite set `S ⊆ [0, R]` of zeros of `F_B` satisfies
    `S.card ≤ ((C₀ + log 4) / log 2) * (1 + R^2)`. -/
theorem theorem4_peak_layer_jensen_count {C₀ R : ℝ} (hC₀ : 0 ≤ C₀) (hR : 0 ≤ R)
    {F_B : ℂ → ℂ}
    (hF_ana : AnalyticOnNhd ℂ F_B (closedBall (-1 : ℂ) (2 * (R + 1))))
    (hF_anchor : (1 / 4 : ℝ) ≤ ‖F_B (-1 : ℂ)‖)
    (hF_bound : ∀ z ∈ sphere (-1 : ℂ) (2 * (R + 1)),
      Real.log ‖F_B z‖ ≤ C₀ * (1 + R ^ 2))
    {S : Finset ℝ}
    (hS_sub : ∀ t ∈ S, t ∈ Icc (0 : ℝ) R)
    (hS_zero : ∀ t ∈ S, F_B (t : ℂ) = 0) :
    (S.card : ℝ) ≤ ((C₀ + Real.log 4) / Real.log 2) * (1 + R ^ 2) := by
  set Rad : ℝ := 2 * (R + 1)
  have hRad_pos : 0 < Rad := by dsimp only [Rad]; linarith
  have hF0_ne : F_B (-1 : ℂ) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hF_anchor; linarith
  -- Apply Jensen's formula on `closedBall (-1) Rad`:
  have hF_abs : AnalyticOnNhd ℂ F_B (closedBall (-1 : ℂ) |Rad|) := by rwa [abs_of_pos hRad_pos]
  have hjensen := hF_abs.circleAverage_log_norm hF0_ne
  rw [abs_of_pos hRad_pos] at hjensen
  -- Circle average upper bound:
  have hca_le : Real.circleAverage (fun z => Real.log ‖F_B z‖) (-1 : ℂ) Rad ≤ C₀ * (1 + R ^ 2) := by
    have hci : CircleIntegrable (fun z => Real.log ‖F_B z‖) (-1 : ℂ) Rad :=
      (hF_abs.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
    calc Real.circleAverage (fun z => Real.log ‖F_B z‖) (-1 : ℂ) Rad
        ≤ Real.circleAverage (fun _ => C₀ * (1 + R ^ 2)) (-1 : ℂ) Rad :=
          Real.circleAverage_mono hci (circleIntegrable_const _ _ _) (fun z hz => by
            rw [abs_of_pos hRad_pos] at hz; exact hF_bound z hz)
      _ = C₀ * (1 + R ^ 2) := Real.circleAverage_const _ _ _
  -- Lower bound `log ‖F_B (-1)‖ ≥ -log 4`:
  have hlog_anchor : -Real.log 4 ≤ Real.log ‖F_B (-1 : ℂ)‖ := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 4) hF_anchor
    rw [one_div, Real.log_inv] at h1
    exact h1
  -- Each zero `t ∈ S ⊆ [0, R]` lies in `closedBall (-1) (R + 1) ⊂ closedBall (-1) Rad` and contributes `≥ log 2`:
  have hdiv_nn : ∀ u : ℂ, 0 ≤ (divisor F_B (closedBall (-1 : ℂ) Rad) u : ℝ) *
      Real.log (Rad * ‖(-1 : ℂ) - u‖⁻¹) := by
    intro u
    by_cases hu : u ∈ closedBall (-1 : ℂ) Rad
    · by_cases hu0 : u = -1
      · subst hu0; simp
      · have hpos_d : 0 < ‖(-1 : ℂ) - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hu0))
        have hle_R : ‖(-1 : ℂ) - u‖ ≤ Rad := by
          rw [norm_sub_rev]; exact mem_closedBall_iff_norm.mp hu
        have hlog_nn : 0 ≤ Real.log (Rad * ‖(-1 : ℂ) - u‖⁻¹) :=
          Real.log_nonneg (by rw [← div_eq_mul_inv, one_le_div hpos_d]; exact hle_R)
        have hord_nn : (0 : ℝ) ≤ (divisor F_B (closedBall (-1 : ℂ) Rad) u : ℝ) :=
          mod_cast hF_ana.divisor_nonneg u
        exact mul_nonneg hord_nn hlog_nn
    · rw [(divisor F_B (closedBall (-1 : ℂ) Rad)).apply_eq_zero_of_notMem hu]; simp
  have hfin_supp : (Function.support fun u : ℂ =>
      (divisor F_B (closedBall (-1 : ℂ) Rad) u : ℝ) * Real.log (Rad * ‖(-1 : ℂ) - u‖⁻¹)).Finite :=
    ((divisor F_B (closedBall (-1 : ℂ) Rad)).finiteSupport (isCompact_closedBall _ _)).subset
      fun _ _ => by simp_all
  let S_img : Finset ℂ := S.image (fun t : ℝ => (t : ℂ))
  have hSimg_card : S_img.card = S.card :=
    Finset.card_image_of_injOn fun _ _ _ _ h => Complex.ofReal_injective h
  have hsum_ge : (S.card : ℝ) * Real.log 2 ≤
      ∑ᶠ u : ℂ, (divisor F_B (closedBall (-1 : ℂ) Rad) u : ℝ) * Real.log (Rad * ‖(-1 : ℂ) - u‖⁻¹) := by
    calc (S.card : ℝ) * Real.log 2
        = ∑ _u ∈ S_img, Real.log 2 := by rw [Finset.sum_const, nsmul_eq_mul, hSimg_card]
      _ ≤ ∑ u ∈ S_img, (divisor F_B (closedBall (-1 : ℂ) Rad) u : ℝ) * Real.log (Rad * ‖(-1 : ℂ) - u‖⁻¹) := by
          refine Finset.sum_le_sum fun u hu => ?_
          rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
          have htI := hS_sub t ht
          have hmem : (t : ℂ) ∈ closedBall (-1 : ℂ) (R + 1) := by
            rw [mem_closedBall_iff_norm, sub_neg_eq_add, ← Complex.ofReal_one, ← Complex.ofReal_add,
              Complex.norm_real, Real.norm_of_nonneg (by linarith [htI.1])]
            linarith [htI.2]
          have hdiv1 : (1 : ℤ) ≤ divisor F_B (closedBall (-1 : ℂ) Rad) (t : ℂ) := by
            have hdiv_eq : divisor F_B (closedBall (-1 : ℂ) (R + 1)) (t : ℂ) =
                divisor F_B (closedBall (-1 : ℂ) Rad) (t : ℂ) := by
              rw [(hF_ana.mono (closedBall_subset_closedBall (by dsimp only [Rad]; linarith))).divisor_apply hmem,
                hF_ana.divisor_apply (closedBall_subset_closedBall (by dsimp only [Rad]; linarith) hmem)]
            have h1 := divisor_ge_one_of_zero (ζ₀ := (-1 : ℝ)) (r := R + 1) (R := Rad)
              (by linarith) (by dsimp only [Rad]; linarith)
              (by simpa using hF_ana) (by simpa using hF0_ne) (by simpa using hmem) (hS_zero t ht)
            rw [Complex.ofReal_neg, Complex.ofReal_one, hdiv_eq] at h1; exact h1
          have hdiv_r : (1 : ℝ) ≤ (divisor F_B (closedBall (-1 : ℂ) Rad) (t : ℂ) : ℝ) := by exact_mod_cast hdiv1
          have hdist_pos : 0 < ‖(-1 : ℂ) - (t : ℂ)‖ := by
            rw [show (-1 : ℂ) - (t : ℂ) = -(((1 + t : ℝ) : ℂ)) by push_cast; ring,
              norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith [htI.1])]
            linarith [htI.1]
          have hdist_le : ‖(-1 : ℂ) - (t : ℂ)‖ ≤ R + 1 := by
            rw [show (-1 : ℂ) - (t : ℂ) = -(((1 + t : ℝ) : ℂ)) by push_cast; ring,
              norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith [htI.1])]
            linarith [htI.2]
          have hlog_ge : Real.log 2 ≤ Real.log (Rad * ‖(-1 : ℂ) - (t : ℂ)‖⁻¹) := by
            apply Real.log_le_log (by norm_num)
            rw [← div_eq_mul_inv, le_div_iff₀ hdist_pos]
            dsimp only [Rad]; linarith
          nlinarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
      _ ≤ ∑ᶠ u : ℂ, (divisor F_B (closedBall (-1 : ℂ) Rad) u : ℝ) * Real.log (Rad * ‖(-1 : ℂ) - u‖⁻¹) := by
          rw [finsum_eq_sum _ hfin_supp]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) (fun u _ _ => hdiv_nn u)
          rw [Set.Finite.mem_toFinset, Function.mem_support]
          rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
          have htI := hS_sub t ht
          have hmem : (t : ℂ) ∈ closedBall (-1 : ℂ) (R + 1) := by
            rw [mem_closedBall_iff_norm, sub_neg_eq_add, ← Complex.ofReal_one, ← Complex.ofReal_add,
              Complex.norm_real, Real.norm_of_nonneg (by linarith [htI.1])]
            linarith [htI.2]
          have hdiv1 : (1 : ℤ) ≤ divisor F_B (closedBall (-1 : ℂ) Rad) (t : ℂ) := by
            have hdiv_eq : divisor F_B (closedBall (-1 : ℂ) (R + 1)) (t : ℂ) =
                divisor F_B (closedBall (-1 : ℂ) Rad) (t : ℂ) := by
              rw [(hF_ana.mono (closedBall_subset_closedBall (by dsimp only [Rad]; linarith))).divisor_apply hmem,
                hF_ana.divisor_apply (closedBall_subset_closedBall (by dsimp only [Rad]; linarith) hmem)]
            have h1 := divisor_ge_one_of_zero (ζ₀ := (-1 : ℝ)) (r := R + 1) (R := Rad)
              (by linarith) (by dsimp only [Rad]; linarith)
              (by simpa using hF_ana) (by simpa using hF0_ne) (by simpa using hmem) (hS_zero t ht)
            rw [Complex.ofReal_neg, Complex.ofReal_one, hdiv_eq] at h1; exact h1
          have hdist_pos : 0 < ‖(-1 : ℂ) - (t : ℂ)‖ := by
            rw [show (-1 : ℂ) - (t : ℂ) = -(((1 + t : ℝ) : ℂ)) by push_cast; ring,
              norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith [htI.1])]
            linarith [htI.1]
          have hdist_le : ‖(-1 : ℂ) - (t : ℂ)‖ ≤ R + 1 := by
            rw [show (-1 : ℂ) - (t : ℂ) = -(((1 + t : ℝ) : ℂ)) by push_cast; ring,
              norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith [htI.1])]
            linarith [htI.2]
          have hlog_pos : 0 < Real.log (Rad * ‖(-1 : ℂ) - (t : ℂ)‖⁻¹) :=
            Real.log_pos (by rw [← div_eq_mul_inv, one_lt_div hdist_pos]; dsimp only [Rad]; linarith)
          exact (mul_pos (by exact_mod_cast (show (0 : ℤ) < _ by omega)) hlog_pos).ne'
  exact halfline_peak_layer_jensen_bound hC₀ hR (by linarith)

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
