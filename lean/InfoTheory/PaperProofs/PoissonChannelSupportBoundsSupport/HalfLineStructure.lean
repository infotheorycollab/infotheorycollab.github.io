import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.HalfLineExistence
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Probability.Moments.MGFAnalytic

/-! Structural properties of the half-line Gaussian KKT measure used in Theorem 4. -/

open scoped BigOperators ENNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- The real Gaussian divergence gap in the half-line KKT system. -/
noncomputable def HalfLineKKTSol.gap (sol : HalfLineKKTSol) (x : ℝ) : ℝ :=
  -gaussEntropyH0 - ∫ t : ℝ, gaussPdf (t - x) * Real.log (sol.q t)

lemma HalfLineKKTSol.support_subset_nonnegative (sol : HalfLineKKTSol) :
    sol.μ.support ⊆ Ici 0 := by
  apply Measure.support_subset_of_isClosed isClosed_Ici
  simpa only [mem_ae_iff, compl_Ici] using sol.supp_nonneg

private lemma HalfLineKKTSol.mass_Icc_finite (sol : HalfLineKKTSol) (D : ℝ) :
    sol.μ (Icc 0 D) < ⊤ := by
  obtain ⟨M, _, hcell⟩ := sol.cell_bound
  let N := Nat.floor D + 1
  have hcover : Icc (0 : ℝ) D ⊆ ⋃ j ∈ Finset.range N, Ico (j : ℝ) ((j : ℝ) + 1) := by
    intro x hx
    simp only [mem_iUnion, Finset.mem_range]
    exact ⟨Nat.floor x, Nat.lt_succ_of_le (Nat.floor_mono hx.2), Nat.floor_le hx.1,
      Nat.lt_floor_add_one x⟩
  calc
    sol.μ (Icc 0 D) ≤ ∑ j ∈ Finset.range N, sol.μ (Ico (j : ℝ) ((j : ℝ) + 1)) :=
      (measure_mono hcover).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _j ∈ Finset.range N, ENNReal.ofReal M := Finset.sum_le_sum fun j _ => hcell j
    _ < ⊤ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top

/-- A bounded support would make the divergence gap eventually positive. -/
theorem HalfLineKKTSol.support_unbounded (sol : HalfLineKKTSol) :
    ¬ BddAbove sol.μ.support := by
  rintro ⟨D, hD⟩
  let R := max D 0
  have hsupport : ∀ᵐ u ∂sol.μ, u ∈ sol.μ.support := Measure.support_mem_ae
  have hae : ∀ᵐ u ∂sol.μ, u ∈ Icc 0 R :=
    hsupport.mono fun u hu =>
      ⟨sol.support_subset_nonnegative hu, (hD hu).trans (le_max_left _ _)⟩
  have huniv : sol.μ univ = sol.μ (Icc 0 R) := by
    apply le_antisymm _ (measure_mono (subset_univ _))
    have hzero : sol.μ (Icc 0 R)ᶜ = 0 := mem_ae_iff.mp hae
    calc sol.μ univ = sol.μ (Icc 0 R ∪ (Icc 0 R)ᶜ) := by rw [union_compl_self]
         _ ≤ sol.μ (Icc 0 R) + sol.μ (Icc 0 R)ᶜ := measure_union_le _ _
         _ = sol.μ (Icc 0 R) := by rw [hzero, add_zero]
  have ht : sol.μ univ < ⊤ := by rw [huniv]; exact sol.mass_Icc_finite R
  letI : IsFiniteMeasure sol.μ := ⟨ht⟩
  let mass := (sol.μ univ).toReal
  have hmass : 0 < mass := ENNReal.toReal_pos sol.nonzero ht.ne
  have hR : 0 ≤ R := le_max_right _ _
  let C := Real.log mass + R ^ 2 / 2
  have hlog_bound (t : ℝ) : Real.log (sol.q t) ≤ C - t ^ 2 / 4 := by
    have hq : sol.q t ≤ mass * Real.exp (R ^ 2 / 2 - t ^ 2 / 4) := by
      rw [sol.q_eq]
      have hkernel : ∀ᵐ u ∂sol.μ, gaussPdf (t - u) ≤ Real.exp (R ^ 2 / 2 - t ^ 2 / 4) := by
        filter_upwards [hae] with u hu
        have hu_sq : u ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hu.1 hu.2 2
        exact (gaussPdf_le_exp _).trans
          (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (t - 2 * u)]))
      have hintegrable : Integrable (fun u : ℝ => gaussPdf (t - u)) sol.μ := by
        apply (integrable_const (Real.exp (R ^ 2 / 2 - t ^ 2 / 4))).mono'
          ((continuous_gaussPdf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        filter_upwards [hkernel] with u hu
        change ‖gaussPdf (t - u)‖ ≤ _
        rw [Real.norm_eq_abs, abs_of_pos (gaussPdf_pos _)]
        exact hu
      have hmono := integral_mono_ae hintegrable
        (integrable_const (Real.exp (R ^ 2 / 2 - t ^ 2 / 4))) hkernel
      simpa [integral_const, smul_eq_mul, Measure.real_def, mass] using hmono
    simpa [Real.log_mul hmass.ne' (Real.exp_pos _).ne', Real.log_exp, C, sub_eq_add_neg, add_assoc]
      using Real.log_le_log (sol.q_pos t) hq
  obtain ⟨K, hK, hquad⟩ := halfline_log_q_quad_bound sol
  let x : ℝ := 4 * (|gaussEntropyH0| + |C| + 1)
  have hx : 0 ≤ x := by positivity
  have hint := integrable_gaussPdf_mul_quad x K hK.le sol.q_cont.measurable.log hquad
  let bound (t : ℝ) := (1 / 2 : ℝ) *
    (-(t ^ 2) / 2 - (1 / 2 : ℝ) * Real.log (2 * Real.pi)) +
    (C + (1 / 4 : ℝ) * Real.log (2 * Real.pi))
  have hbound (t : ℝ) : bound t = C - t ^ 2 / 4 := by dsimp [bound]; ring
  have hpoly : Integrable (fun t : ℝ => gaussPdf (t - x) *
      (-(t ^ 2) / 2 - (1 / 2 : ℝ) * Real.log (2 * Real.pi))) volume := by
    apply integrable_gaussPdf_mul_quad x (1 + |(1 / 2 : ℝ) * Real.log (2 * Real.pi)|)
      (by positivity) (by fun_prop)
    intro t
    calc
      |-(t ^ 2) / 2 - (1 / 2 : ℝ) * Real.log (2 * Real.pi)| ≤
          |-(t ^ 2) / 2| + |(1 / 2 : ℝ) * Real.log (2 * Real.pi)| := abs_sub _ _
      _ ≤ (1 + |(1 / 2 : ℝ) * Real.log (2 * Real.pi)|) * (1 + t ^ 2) := by
        rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg t), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        nlinarith [mul_nonneg (abs_nonneg ((1 / 2 : ℝ) * Real.log (2 * Real.pi))) (sq_nonneg t)]
  have hconst := (integrable_gaussPdf_shift x).mul_const (C + (1 / 4 : ℝ) * Real.log (2 * Real.pi))
  have hsum (t : ℝ) : gaussPdf (t - x) * bound t =
      (1 / 2 : ℝ) * (gaussPdf (t - x) * (-(t ^ 2) / 2 -
        (1 / 2 : ℝ) * Real.log (2 * Real.pi))) +
      gaussPdf (t - x) * (C + (1 / 4 : ℝ) * Real.log (2 * Real.pi)) := by
    dsimp [bound]; ring
  have hint_bound := ((hpoly.const_mul (1 / 2 : ℝ)).add hconst).congr
    (Eventually.of_forall fun t => (hsum t).symm)
  have hint_le := integral_mono hint hint_bound
    (fun t => mul_le_mul_of_nonneg_left ((hlog_bound t).trans_eq (hbound t).symm)
      (gaussPdf_pos _).le)
  have hnorm : ∫ t : ℝ, gaussPdf (t - x) = 1 := by
    have hshift := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun t : ℝ => gaussPdf (t - x)) x
    simpa only [add_sub_cancel_right, integral_gaussPdf_eq_one] using hshift.symm
  simp_rw [hsum] at hint_le
  rw [integral_add (hpoly.const_mul _) hconst, integral_const_mul, integral_mul_const,
    integral_gaussPdf_mul_neg_half_sq, hnorm, one_mul] at hint_le
  have hgap := sol.kkt_le x hx
  have hx_ge : 4 ≤ x := by dsimp [x]; linarith [abs_nonneg gaussEntropyH0, abs_nonneg C]
  have hentropy : gaussEntropyH0 = (1 / 2 : ℝ) * (Real.log (2 * Real.pi) + 1) := by
    unfold gaussEntropyH0
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hx_ge), le_abs_self C, le_abs_self gaussEntropyH0,
    show x / 4 = |gaussEntropyH0| + |C| + 1 by dsimp [x]; ring]

private lemma gaussPdf_shift_factor (x t : ℝ) :
    gaussPdf (t - x) = Real.exp (-(x ^ 2) / 2) * (gaussPdf t * Real.exp (x * t)) := by
  have hexp : Real.exp (-((t - x) ^ 2) / 2) =
      Real.exp (-(x ^ 2) / 2) * Real.exp (-(t ^ 2) / 2) * Real.exp (x * t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  unfold gaussPdf
  rw [hexp]
  ring

private noncomputable def gaussLogMeasure (q : ℝ → ℝ) (sgn : ℝ) : Measure ℝ :=
  volume.withDensity (fun t => ENNReal.ofReal (gaussPdf t * max (sgn * Real.log (q t)) 0))

private lemma integrable_gauss_log_exp {q : ℝ → ℝ} {K : ℝ}
    (hq : Continuous q) (hK : 0 ≤ K) (hquad : ∀ t, |Real.log (q t)| ≤ K * (1 + t ^ 2))
    (sgn x : ℝ) :
    Integrable (fun t : ℝ => gaussPdf t * max (sgn * Real.log (q t)) 0 *
      Real.exp (x * t)) volume := by
  have hdom : Integrable (fun t : ℝ => Real.exp (x ^ 2) * (|sgn| * K) *
      (1 + t ^ 2) * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) volume := by
    have h0 := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 4 by norm_num)
    have h2 := integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 / 4 by norm_num)
      (show (-1 : ℝ) < 2 by norm_num)
    refine ((h0.add h2).const_mul (Real.exp (x ^ 2) * (|sgn| * K))).congr
      (Eventually.of_forall fun t => ?_)
    simp only [Pi.add_apply, Real.rpow_two]
    ring
  have hmeas : Measurable (fun t : ℝ => gaussPdf t * max (sgn * Real.log (q t)) 0 *
      Real.exp (x * t)) :=
    (continuous_gaussPdf.measurable.mul ((measurable_const.mul hq.measurable.log).max
      measurable_const)).mul (measurable_const.mul measurable_id).exp
  refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
    (mul_nonneg (gaussPdf_pos _).le (le_max_right _ _)) (Real.exp_pos _).le)]
  have hmax : max (sgn * Real.log (q t)) 0 ≤ |sgn| * K * (1 + t ^ 2) := by
    apply max_le _ (by positivity)
    rw [mul_assoc]
    have habs := le_abs_self (sgn * Real.log (q t))
    rw [abs_mul] at habs
    exact habs.trans (mul_le_mul_of_nonneg_left (hquad t) (abs_nonneg _))
  have hkernel : gaussPdf t * Real.exp (x * t) ≤
      Real.exp (x ^ 2) * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
    calc
      _ ≤ Real.exp (-(1 / 2 : ℝ) * t ^ 2) * Real.exp (x * t) :=
        mul_le_mul_of_nonneg_right (gaussPdf_le_exp _) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (t - 2 * x)])
  calc
    gaussPdf t * max (sgn * Real.log (q t)) 0 * Real.exp (x * t) =
        (gaussPdf t * Real.exp (x * t)) * max (sgn * Real.log (q t)) 0 := by ring
    _ ≤ (Real.exp (x ^ 2) * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) *
          (|sgn| * K * (1 + t ^ 2)) :=
      mul_le_mul hkernel hmax (le_max_right _ _) (by positivity)
    _ = _ := by ring

private lemma gaussLogMeasure_weight_measurable (q : ℝ → ℝ) (hq : Continuous q) (sgn : ℝ) :
    Measurable (fun t : ℝ => ENNReal.ofReal (gaussPdf t * max (sgn * Real.log (q t)) 0)) :=
  (continuous_gaussPdf.measurable.mul ((measurable_const.mul hq.measurable.log).max
    measurable_const)).ennreal_ofReal

private lemma gaussLogMeasure_expSet {q : ℝ → ℝ} {K : ℝ} (hq : Continuous q)
    (hK : 0 ≤ K) (hquad : ∀ t, |Real.log (q t)| ≤ K * (1 + t ^ 2)) (sgn : ℝ) :
    integrableExpSet id (gaussLogMeasure q sgn) = univ := by
  apply eq_univ_of_forall
  intro x
  have h := integrable_gauss_log_exp hq hK hquad sgn x
  change Integrable (fun t : ℝ => Real.exp (x * t)) (gaussLogMeasure q sgn)
  apply (integrable_withDensity_iff_integrable_smul₀'
    (gaussLogMeasure_weight_measurable q hq sgn).aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
  refine h.congr (Eventually.of_forall fun t => ?_)
  simp only [ENNReal.toReal_ofReal (mul_nonneg (gaussPdf_pos t).le (le_max_right _ _)), smul_eq_mul]

private lemma gaussLogMeasure_mgf (q : ℝ → ℝ) (hq : Continuous q) (sgn x : ℝ) :
    mgf id (gaussLogMeasure q sgn) x =
      ∫ t : ℝ, gaussPdf t * max (sgn * Real.log (q t)) 0 * Real.exp (x * t) := by
  unfold mgf gaussLogMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (gaussLogMeasure_weight_measurable q hq sgn)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [id_eq, ENNReal.toReal_ofReal (mul_nonneg (gaussPdf_pos t).le (le_max_right _ _)),
    smul_eq_mul]

private lemma HalfLineKKTSol.gap_eq_mgf (sol : HalfLineKKTSol) (x : ℝ) :
    sol.gap x = -gaussEntropyH0 -
      Real.exp (-(x ^ 2) / 2) * (mgf id (gaussLogMeasure sol.q 1) x -
        mgf id (gaussLogMeasure sol.q (-1)) x) := by
  obtain ⟨K, hK, hquad⟩ := halfline_log_q_quad_bound sol
  have hpos := integrable_gauss_log_exp sol.q_cont hK.le hquad 1 x
  have hneg := integrable_gauss_log_exp sol.q_cont hK.le hquad (-1) x
  unfold HalfLineKKTSol.gap
  rw [gaussLogMeasure_mgf _ sol.q_cont, gaussLogMeasure_mgf _ sol.q_cont,
    ← integral_sub hpos hneg, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [gaussPdf_shift_factor]
  have hsign (y : ℝ) : max y 0 - max (-y) 0 = y := by
    rcases le_total 0 y with hy | hy
    · rw [max_eq_left hy, max_eq_right (neg_nonpos.mpr hy), sub_zero]
    · rw [max_eq_right hy, max_eq_left (neg_nonneg.mpr hy), zero_sub, neg_neg]
  simp only [one_mul, neg_one_mul]
  rw [show gaussPdf t * max (Real.log (sol.q t)) 0 * Real.exp (x * t) -
      gaussPdf t * max (-Real.log (sol.q t)) 0 * Real.exp (x * t) =
      gaussPdf t * Real.exp (x * t) *
        (max (Real.log (sol.q t)) 0 - max (-Real.log (sol.q t)) 0) by ring, hsign]
  ring

/-- Gaussian smoothing makes the KKT gap real-analytic at every real point. -/
theorem HalfLineKKTSol.analyticAt_gap (sol : HalfLineKKTSol) (x : ℝ) :
    AnalyticAt ℝ sol.gap x := by
  obtain ⟨K, hK, hquad⟩ := halfline_log_q_quad_bound sol
  have hmgf (sgn : ℝ) : AnalyticAt ℝ (mgf id (gaussLogMeasure sol.q sgn)) x := by
    apply analyticAt_mgf
    rw [gaussLogMeasure_expSet sol.q_cont hK.le hquad, interior_univ]
    exact mem_univ _
  have hpoly : AnalyticAt ℝ (fun t : ℝ => -(t ^ 2) / 2) x := by fun_prop
  have hconst : AnalyticAt ℝ (fun _ : ℝ => -gaussEntropyH0) x := analyticAt_const
  have hexp : AnalyticAt ℝ (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) x :=
    analyticAt_rexp.comp hpoly
  have halg := hconst.sub
    (hexp.mul ((hmgf 1).sub (hmgf (-1))))
  exact (funext sol.gap_eq_mgf).symm ▸ halg

/-- The continuous gap attains equality at each point of the measure support. -/
theorem HalfLineKKTSol.gap_eq_zero_on_support (sol : HalfLineKKTSol) :
    Set.EqOn sol.gap (fun _ => 0) sol.μ.support := by
  have hcont : Continuous sol.gap :=
    continuous_iff_continuousAt.mpr fun x => (sol.analyticAt_gap x).continuousAt
  have hae : {x : ℝ | sol.gap x = 0} ∈ ae sol.μ := sol.kkt_ae_eq
  exact Measure.support_subset_of_isClosed (isClosed_eq hcont continuous_const) hae

/-- A nonzero Gaussian gap has isolated contacts, including at the left endpoint. -/
theorem HalfLineKKTSol.support_isolated (sol : HalfLineKKTSol) (hnonzero : sol.gap (-1) ≠ 0)
    (x : ℝ) : ∀ᶠ y in 𝓝[≠] x, y ∉ sol.μ.support := by
  have hana : AnalyticOnNhd ℝ sol.gap univ := fun z _ => sol.analyticAt_gap z
  by_contra h
  have hfreq : ∃ᶠ y in 𝓝[≠] x, y ∈ sol.μ.support := by
    simpa only [not_eventually, not_not] using h
  have hzero := hana.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (mem_univ x) (hfreq.mono fun _ hy => sol.gap_eq_zero_on_support hy)
  exact hnonzero (hzero (mem_univ (-1 : ℝ)))

/-- In particular, a compact interval contains only finitely many support points. -/
theorem HalfLineKKTSol.support_inter_compact_finite (sol : HalfLineKKTSol)
    (hnonzero : sol.gap (-1) ≠ 0) {K : Set ℝ} (hK : IsCompact K) :
    (K ∩ sol.μ.support).Finite := by
  have hdiscrete : IsDiscrete sol.μ.support := by
    refine isDiscrete_iff_nhdsNE.mpr fun x _ => ?_
    have hset : sol.μ.supportᶜ ∈ 𝓝[≠] x := sol.support_isolated hnonzero x
    rw [← disjoint_iff, disjoint_principal_right]
    exact hset
  exact (hK.inter_right Measure.isClosed_support).finite (hdiscrete.mono inter_subset_right)

private lemma HalfLineKKTSol.gauss_integrable (sol : HalfLineKKTSol) (t : ℝ) :
    Integrable (fun u => gaussPdf (t - u)) sol.μ := by
  obtain ⟨M, hM, hcell⟩ := sol.cell_bound
  obtain ⟨K, _, hK⟩ := integral_exp_neg_sq_le_of_cell_bound hM.le
    (show (0 : ℝ) < 1 / 2 by norm_num) sol.supp_nonneg hcell
  exact (hK t).1.mono'
    (continuous_gaussPdf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (gaussPdf_pos _).le]
      exact gaussPdf_le_exp _)

private lemma HalfLineKKTSol.mass_compl_singleton_pos (sol : HalfLineKKTSol) (x : ℝ) :
    0 < sol.μ ({x}ᶜ : Set ℝ) := by
  by_contra h
  have hzero : sol.μ ({x}ᶜ : Set ℝ) = 0 := le_antisymm (le_of_not_gt h) bot_le
  have hs : sol.μ.support ⊆ {x} :=
    Measure.support_subset_of_isClosed isClosed_singleton (mem_ae_iff.mpr hzero)
  exact sol.support_unbounded ⟨x, fun y hy => le_of_eq (Set.mem_singleton_iff.mp (hs hy))⟩

private lemma log_gaussPdf_formula (t : ℝ) : Real.log (gaussPdf t) =
    -(t ^ 2) / 2 - (1 / 2 : ℝ) * Real.log (2 * Real.pi) := by
  unfold gaussPdf
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv,
    Real.log_sqrt (by positivity), Real.log_exp]
  ring

private lemma log_gaussPdf_quad_bound (a : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ t, |Real.log (gaussPdf (t - a))| ≤ D * (1 + t ^ 2) := by
  refine ⟨2 + a ^ 2 + |(1 / 2 : ℝ) * Real.log (2 * Real.pi)|, by positivity, fun t => ?_⟩
  rw [log_gaussPdf_formula]
  calc
    |-((t - a) ^ 2) / 2 - (1 / 2 : ℝ) * Real.log (2 * Real.pi)| ≤
        |-((t - a) ^ 2) / 2| + |(1 / 2 : ℝ) * Real.log (2 * Real.pi)| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg (t - a)), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hsq : (t - a) ^ 2 ≤ 2 * t ^ 2 + 2 * a ^ 2 := by nlinarith [sq_nonneg (t + a)]
      nlinarith [sq_nonneg t, sq_nonneg a, mul_nonneg (sq_nonneg t) (sq_nonneg a),
        mul_nonneg (sq_nonneg t) (abs_nonneg ((1 / 2 : ℝ) * Real.log (2 * Real.pi)))]

/-- The endpoint atom is lighter than one in the normalized KKT measure. -/
theorem HalfLineKKTSol.endpoint_mass_lt_one (sol : HalfLineKKTSol) (hF0 : sol.gap 0 = 0) :
    sol.μ.real {0} < 1 := by
  let m := sol.μ.real ({0} : Set ℝ)
  change m < 1
  by_cases hm : 0 < m
  · have hq (t : ℝ) : m * gaussPdf t < sol.q t := by
      rw [sol.q_eq]
      have hint := sol.gauss_integrable t
      have htail : 0 < ∫ u in ({0}ᶜ : Set ℝ), gaussPdf (t - u) ∂sol.μ := by
        apply (setIntegral_pos_iff_support_of_nonneg_ae
          (Eventually.of_forall fun u => (gaussPdf_pos (t - u)).le) hint.integrableOn).mpr
        have hs : Function.support (fun u : ℝ => gaussPdf (t - u)) = univ :=
          Set.eq_univ_of_forall fun u => (gaussPdf_pos (t - u)).ne'
        simpa only [hs, univ_inter] using sol.mass_compl_singleton_pos 0
      rw [← integral_add_compl (measurableSet_singleton (0 : ℝ)) hint, integral_singleton,
        smul_eq_mul, sub_zero]
      linarith
    obtain ⟨K, hK, hquad⟩ := halfline_log_q_quad_bound sol
    have hint_q : Integrable (fun t : ℝ => gaussPdf t * Real.log (sol.q t)) volume := by
      simpa only [sub_zero] using
        integrable_gaussPdf_mul_quad 0 K hK.le sol.q_cont.measurable.log hquad
    obtain ⟨D, hD, hgbd⟩ := log_gaussPdf_quad_bound 0
    have hint_phi : Integrable (fun t : ℝ => gaussPdf t * Real.log (gaussPdf t)) volume := by
      have hbound (t : ℝ) : |Real.log (gaussPdf t)| ≤ D * (1 + t ^ 2) := by
        simpa only [sub_zero] using hgbd t
      simpa only [sub_zero] using
        integrable_gaussPdf_mul_quad 0 D hD.le continuous_gaussPdf.measurable.log hbound
    have hrew (t : ℝ) : gaussPdf t * Real.log (gaussPdf t / sol.q t) =
        gaussPdf t * Real.log (gaussPdf t) - gaussPdf t * Real.log (sol.q t) := by
      rw [Real.log_div (gaussPdf_pos _).ne' (sol.q_pos _).ne', mul_sub]
    have hphi : ∫ t : ℝ, gaussPdf t * Real.log (gaussPdf t) = -gaussEntropyH0 := by
      simp_rw [log_gaussPdf_formula]
      simpa only [sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero, zero_div, zero_sub] using
        integral_gaussPdf_mul_neg_half_sq 0
    apply halfline_atom_zero_lt_one hm hq sol.q_cont.continuousAt
      ((hint_phi.sub hint_q).congr (Eventually.of_forall fun t => (hrew t).symm))
    simp_rw [hrew]
    rw [integral_sub hint_phi hint_q, hphi]
    simpa only [HalfLineKKTSol.gap, sub_zero] using hF0
  · exact (le_of_not_gt hm).trans_lt zero_lt_one

private lemma tiltedGaussian_eq (a t u : ℝ) :
    gaussPdf (t - u) / gaussPdf (t - a) =
      Real.exp ((t - a) * (u - a) - (u - a) ^ 2 / 2) := by
  have hdiff : t - u = (t - a) - (u - a) := by ring
  rw [hdiff, gaussPdf_shift_factor (u - a) (t - a)]
  rw [show Real.exp (-((u - a) ^ 2) / 2) *
      (gaussPdf (t - a) * Real.exp ((u - a) * (t - a))) =
      (Real.exp (-((u - a) ^ 2) / 2) * Real.exp ((u - a) * (t - a))) *
        gaussPdf (t - a) by ring,
    mul_div_cancel_right₀ _ (gaussPdf_pos _).ne', ← Real.exp_add]
  congr 1
  ring

private lemma HalfLineKKTSol.tilted_log_strictMono (sol : HalfLineKKTSol) {a : ℝ}
    (ha : ∀ᵐ u ∂sol.μ, a ≤ u) :
    StrictMono (fun t : ℝ => Real.log (sol.q t / gaussPdf (t - a))) := by
  let kernel (t u : ℝ) := Real.exp ((t - a) * (u - a) - (u - a) ^ 2 / 2)
  have hint (t : ℝ) : Integrable (kernel t) sol.μ :=
    ((sol.gauss_integrable t).div_const _).congr
      (Eventually.of_forall fun u => tiltedGaussian_eq a t u)
  have heq (t : ℝ) : sol.q t / gaussPdf (t - a) = ∫ u, kernel t u ∂sol.μ := by
    rw [sol.q_eq, ← integral_div]
    exact integral_congr_ae (Eventually.of_forall fun u => tiltedGaussian_eq a t u)
  have hmass : 0 < sol.μ (Ioi a) := by
    by_contra h
    have hz : sol.μ (Ioi a) = 0 := le_antisymm (le_of_not_gt h) bot_le
    have hs : sol.μ.support ⊆ Iic a := by
      apply Measure.support_subset_of_isClosed isClosed_Iic
      simpa only [mem_ae_iff, compl_Iic] using hz
    exact sol.support_unbounded ⟨a, hs⟩
  intro x y hxy
  apply Real.log_lt_log (div_pos (sol.q_pos _) (gaussPdf_pos _))
  rw [heq x, heq y]
  let diff (u : ℝ) := kernel y u - kernel x u
  have hdiff : Integrable diff sol.μ := (hint y).sub (hint x)
  have hnn : 0 ≤ᵐ[sol.μ] diff := by
    filter_upwards [ha] with u hu
    apply sub_nonneg.mpr (Real.exp_le_exp.mpr ?_)
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy.le) (sub_nonneg.mpr hu)]
  have hsub : Ioi a ⊆ Function.support diff := by
    intro u hu
    apply ne_of_gt (sub_pos.mpr (Real.exp_lt_exp.mpr ?_))
    nlinarith [mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hu)]
  have hstrict := (integral_pos_iff_support_of_nonneg_ae hnn hdiff).mpr
    (hmass.trans_le (measure_mono hsub))
  exact sub_pos.mp (by simpa only [diff, integral_sub (hint y) (hint x)] using hstrict)

private lemma HalfLineKKTSol.integrable_shifted_log_ratio (sol : HalfLineKKTSol) (a x : ℝ) :
    Integrable (fun t : ℝ => gaussPdf (t - x) *
      Real.log (sol.q t / gaussPdf (t - a))) volume := by
  obtain ⟨C, hC, hquad⟩ := halfline_log_q_quad_bound sol
  obtain ⟨D, hD, hgbd⟩ := log_gaussPdf_quad_bound a
  have hg_cont : Continuous (fun t : ℝ => gaussPdf (t - a)) :=
    continuous_gaussPdf.comp (continuous_id.sub continuous_const)
  refine ((integrable_gaussPdf_mul_quad x C hC.le sol.q_cont.measurable.log hquad).sub
    (integrable_gaussPdf_mul_quad x D hD.le hg_cont.measurable.log hgbd)).congr ?_
  exact Eventually.of_forall fun t => by
    simp only [Pi.sub_apply]
    rw [Real.log_div (sol.q_pos t).ne' (gaussPdf_pos _).ne', mul_sub]

private lemma HalfLineKKTSol.gap_eq_relative (sol : HalfLineKKTSol) (a x : ℝ) :
    sol.gap x = (x - a) ^ 2 / 2 -
      ∫ z : ℝ, gaussPdf z * Real.log (sol.q (z + x) / gaussPdf (z + x - a)) := by
  obtain ⟨D, hD, hgbd⟩ := log_gaussPdf_quad_bound a
  have hg_cont : Continuous (fun t : ℝ => gaussPdf (t - a)) :=
    continuous_gaussPdf.comp (continuous_id.sub continuous_const)
  have hg_int := integrable_gaussPdf_mul_quad x D hD.le hg_cont.measurable.log hgbd
  have hratio := sol.integrable_shifted_log_ratio a x
  have hsplit (t : ℝ) : gaussPdf (t - x) * Real.log (sol.q t) =
      gaussPdf (t - x) * Real.log (sol.q t / gaussPdf (t - a)) +
      gaussPdf (t - x) * Real.log (gaussPdf (t - a)) := by
    rw [Real.log_div (sol.q_pos t).ne' (gaussPdf_pos _).ne']
    ring
  have hlog : ∫ t : ℝ, gaussPdf (t - x) * Real.log (gaussPdf (t - a)) =
      -(x - a) ^ 2 / 2 - gaussEntropyH0 := by
    rw [← MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun t : ℝ => gaussPdf (t - x) * Real.log (gaussPdf (t - a))) a]
    have heq (z : ℝ) :
        gaussPdf (z + a - x) * Real.log (gaussPdf (z + a - a)) =
          gaussPdf (z - (x - a)) * (-(z ^ 2) / 2 - (1 / 2 : ℝ) * Real.log (2 * Real.pi)) := by
      rw [add_sub_cancel_right, log_gaussPdf_formula, show z + a - x = z - (x - a) by ring]
    simp_rw [heq]
    exact integral_gaussPdf_mul_neg_half_sq (x - a)
  have htrans : ∫ t : ℝ, gaussPdf (t - x) * Real.log (sol.q t / gaussPdf (t - a)) =
      ∫ z : ℝ, gaussPdf z * Real.log (sol.q (z + x) / gaussPdf (z + x - a)) := by
    rw [← MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun t : ℝ => gaussPdf (t - x) * Real.log (sol.q t / gaussPdf (t - a))) x]
    simp only [add_sub_cancel_right]
  unfold HalfLineKKTSol.gap
  simp_rw [hsplit]
  rw [integral_add hratio hg_int, hlog, htrans]
  ring

/-- If the support started strictly to the right of zero, the KKT gap would be
positive between zero and the first contact. -/
theorem HalfLineKKTSol.zero_mem_support (sol : HalfLineKKTSol) :
    0 ∈ sol.μ.support := by
  have hne : sol.μ.support.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact sol.support_unbounded (by rw [h]; exact bddAbove_empty)
  have hb : BddBelow sol.μ.support := ⟨0, sol.support_subset_nonnegative⟩
  let a := sInf sol.μ.support
  have hleast : IsLeast sol.μ.support a := Measure.isClosed_support.isLeast_csInf hne hb
  have ha : 0 ≤ a := sol.support_subset_nonnegative hleast.1
  have hzero := sol.gap_eq_zero_on_support hleast.1
  have hsupport : ∀ᵐ u ∂sol.μ, u ∈ sol.μ.support := Measure.support_mem_ae
  have hae : ∀ᵐ u ∂sol.μ, a ≤ u := hsupport.mono fun _ hu => hleast.2 hu
  have hmono := (sol.tilted_log_strictMono hae).monotone
  have hle : a ≤ 0 := by
    by_contra h
    have ha_pos : 0 < a := lt_of_not_ge h
    let x := a / 2
    have hax : x < a := by dsimp [x]; linarith
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have hint (c : ℝ) : Integrable (fun z : ℝ => gaussPdf z *
        Real.log (sol.q (z + c) / gaussPdf (z + c - a))) volume := by
      have h := (sol.integrable_shifted_log_ratio a c).comp_add_right c
      simpa only [add_sub_cancel_right] using h
    have hI := integral_mono (hint x) (hint a) (fun z =>
      mul_le_mul_of_nonneg_left (hmono (add_le_add_right hax.le z)) (gaussPdf_pos _).le)
    have hF := sol.kkt_le x hx
    change sol.gap x ≤ 0 at hF
    rw [sol.gap_eq_relative a x] at hF
    change sol.gap a = 0 at hzero
    rw [sol.gap_eq_relative a a, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_div] at hzero
    have hpos : 0 < (x - a) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hax.ne)
    linarith
  have heq : a = 0 := le_antisymm hle ha
  exact heq ▸ hleast.1

/-- The left support point is an atom because the Gaussian contacts are isolated. -/
theorem HalfLineKKTSol.endpoint_mass_pos (sol : HalfLineKKTSol) (hnonzero : sol.gap (-1) ≠ 0) :
    0 < sol.μ.real {0} := by
  have hdisc : IsDiscrete sol.μ.support := by
    refine isDiscrete_iff_nhdsNE.mpr fun x _ => ?_
    have hset : sol.μ.supportᶜ ∈ 𝓝[≠] x := sol.support_isolated hnonzero x
    rw [← disjoint_iff, disjoint_principal_right]
    exact hset
  obtain ⟨U, hU_open, hU⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hdisc 0 sol.zero_mem_support
  have hx0 : (0 : ℝ) ∈ U ∩ sol.μ.support := hU.symm ▸ Set.mem_singleton (0 : ℝ)
  have hx : (0 : ℝ) ∈ U := hx0.1
  have hμU : 0 < sol.μ U :=
    (Measure.mem_support_iff_forall 0).mp sol.zero_mem_support U (hU_open.mem_nhds hx)
  have hμ0 : 0 < sol.μ {0} := by
    rw [← hU, measure_inter_conull Measure.measure_compl_support]
    exact hμU
  have ht : sol.μ ({0} : Set ℝ) < ⊤ := by
    apply lt_of_le_of_lt (measure_mono ?_) (sol.mass_Icc_finite 0)
    simpa only [Icc_self] using (Set.Subset.rfl : ({0} : Set ℝ) ⊆ {0})
  exact ENNReal.toReal_pos hμ0.ne' ht.ne

private lemma gauss_smoothed_log_derivative_zero {q : ℝ → ℝ} {K : ℝ}
    (hq : Continuous q) (hK : 0 ≤ K) (hquad : ∀ t, |Real.log (q t)| ≤ K * (1 + t ^ 2)) :
    Integrable (fun t : ℝ => t * gaussPdf t * Real.log (q t)) volume ∧
    HasDerivAt (fun x : ℝ => ∫ t : ℝ, gaussPdf (t - x) * Real.log (q t))
      (∫ t : ℝ, t * gaussPdf t * Real.log (q t)) 0 := by
  let W (sgn : ℝ) := gaussLogMeasure q sgn
  have hmem (sgn : ℝ) : (0 : ℝ) ∈ interior (integrableExpSet id (W sgn)) := by
    dsimp [W]
    rw [gaussLogMeasure_expSet hq hK hquad, interior_univ]
    exact mem_univ _
  have hder (sgn : ℝ) : HasDerivAt (mgf id (W sgn))
      (∫ t : ℝ, t ∂W sgn) 0 := by
    simpa only [id_eq, zero_mul, Real.exp_zero, mul_one] using hasDerivAt_mgf (hmem sgn)
  have hmeas (sgn : ℝ) := gaussLogMeasure_weight_measurable q hq sgn
  have hmom_int (sgn : ℝ) :
      Integrable (fun t : ℝ => t * gaussPdf t * max (sgn * Real.log (q t)) 0) volume := by
    have hi : Integrable (fun t : ℝ => t) (W sgn) := by
      simpa only [id_eq, pow_one, zero_mul, Real.exp_zero, mul_one] using
        integrable_pow_mul_exp_of_mem_interior_integrableExpSet (hmem sgn) 1
    have htrans := (integrable_withDensity_iff_integrable_smul₀' (hmeas sgn).aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hi
    refine htrans.congr (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (mul_nonneg (gaussPdf_pos t).le (le_max_right _ _)), smul_eq_mul]
    ring
  have hmom_eq (sgn : ℝ) : ∫ t : ℝ, t ∂W sgn =
      ∫ t : ℝ, t * gaussPdf t * max (sgn * Real.log (q t)) 0 := by
    unfold W gaussLogMeasure
    rw [integral_withDensity_eq_integral_toReal_smul (hmeas sgn)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (mul_nonneg (gaussPdf_pos t).le (le_max_right _ _)), smul_eq_mul]
    ring
  have hsign (y : ℝ) : max y 0 - max (-y) 0 = y := by
    rcases le_total 0 y with hy | hy
    · rw [max_eq_left hy, max_eq_right (neg_nonpos.mpr hy), sub_zero]
    · rw [max_eq_right hy, max_eq_left (neg_nonneg.mpr hy), zero_sub, neg_neg]
  have hsplit (t : ℝ) : t * gaussPdf t * max (1 * Real.log (q t)) 0 -
      t * gaussPdf t * max ((-1) * Real.log (q t)) 0 = t * gaussPdf t * Real.log (q t) := by
    simp only [one_mul, neg_one_mul, ← mul_sub, hsign]
  refine ⟨((hmom_int 1).sub (hmom_int (-1))).congr (Eventually.of_forall hsplit), ?_⟩
  have houter : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2) / 2)) 0 0 := by
    simpa using (((hasDerivAt_pow 2 (0 : ℝ)).neg).div_const 2).exp
  have hresult := houter.mul ((hder 1).sub (hder (-1)))
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero, zero_div, Real.exp_zero,
    zero_mul, one_mul, zero_add] at hresult
  rw [hmom_eq 1, hmom_eq (-1), ← integral_sub (hmom_int 1) (hmom_int (-1))] at hresult
  simp_rw [hsplit] at hresult
  have heq (x : ℝ) : (∫ t : ℝ, gaussPdf (t - x) * Real.log (q t)) =
      Real.exp (-(x ^ 2) / 2) * (mgf id (W 1) x - mgf id (W (-1)) x) := by
    have hpos := integrable_gauss_log_exp hq hK hquad 1 x
    have hneg := integrable_gauss_log_exp hq hK hquad (-1) x
    dsimp [W]
    rw [gaussLogMeasure_mgf _ hq, gaussLogMeasure_mgf _ hq,
      ← integral_sub hpos hneg, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [gaussPdf_shift_factor]
    simp only [one_mul, neg_one_mul, ← sub_mul, ← mul_sub, hsign]
    ring
  exact (funext heq).symm ▸ hresult

set_option maxHeartbeats 1000000 in
private lemma gauss_log_first_moment_pos {ℓ : ℝ → ℝ} (hstrict : StrictMono ℓ)
    (hint : Integrable (fun t : ℝ => t * gaussPdf t * ℓ t) volume) :
    0 < ∫ t : ℝ, t * gaussPdf t * ℓ t := by
  let f (t : ℝ) := t * gaussPdf t * ℓ t
  let g (t : ℝ) := f t + f (-t)
  have hint_f : Integrable f volume := hint
  have hneg : MeasurePreserving (fun t : ℝ => -t) volume volume :=
    Measure.measurePreserving_neg volume
  have hfneg : Integrable (fun t : ℝ => f (-t)) volume :=
    hneg.integrable_comp_of_integrable hint_f
  have hint_g : Integrable g volume := hint_f.add hfneg
  have hsymm (t : ℝ) : g t = t * gaussPdf t * (ℓ t - ℓ (-t)) := by
    have heven : gaussPdf (-t) = gaussPdf t := by unfold gaussPdf; rw [neg_sq]
    simp only [g, f, heven, neg_mul, ← sub_eq_add_neg, ← mul_sub]
  have hnonneg : 0 ≤ g := fun t => by
    change 0 ≤ g t
    rw [hsymm]
    rcases le_total 0 t with ht | ht
    · have horder : -t ≤ t := by linarith
      exact mul_nonneg (mul_nonneg ht (gaussPdf_pos t).le)
        (sub_nonneg.mpr (hstrict.monotone horder))
    · have horder : t ≤ -t := by linarith
      exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ht (gaussPdf_pos t).le)
        (sub_nonpos.mpr (hstrict.monotone horder))
  have hsubset : Ioo (0 : ℝ) 1 ⊆ Function.support g := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have horder : -t < t := by linarith
    change g t ≠ 0
    rw [hsymm]
    exact (mul_pos (mul_pos ht0 (gaussPdf_pos t)) (sub_pos.mpr (hstrict horder))).ne'
  have hvol : 0 < volume (Ioo (0 : ℝ) 1) := by rw [Real.volume_Ioo]; norm_num
  have hpos : 0 < ∫ t, g t :=
    (integral_pos_iff_support_of_nonneg hnonneg hint_g).mpr (hvol.trans_le (measure_mono hsubset))
  have hsum : (∫ t, g t) = (∫ t, f t) + (∫ t, f t) := by
    rw [show (∫ t, g t) = ∫ t, f t + f (-t) by rfl, integral_add hint_f hfneg, integral_neg_eq_self]
  rw [hsum] at hpos
  change 0 < ∫ t, f t
  by_contra! h
  exact (not_lt_of_ge (add_nonpos h h)) hpos

/-- Strict growth of the exponentially tilted Gaussian mixture makes the
contact at zero simple. -/
theorem HalfLineKKTSol.gap_deriv_zero_lt_zero (sol : HalfLineKKTSol) :
    deriv sol.gap 0 < 0 := by
  let q (t : ℝ) := sol.q t / gaussPdf t
  have hcont : Continuous q := sol.q_cont.div continuous_gaussPdf (fun t => (gaussPdf_pos t).ne')
  obtain ⟨C, hC, hc⟩ := halfline_log_q_quad_bound sol
  obtain ⟨D, hD, hd⟩ := log_gaussPdf_quad_bound 0
  have hquad (t : ℝ) : |Real.log (q t)| ≤ (C + D) * (1 + t ^ 2) := by
    change |Real.log (sol.q t / gaussPdf t)| ≤ _
    rw [Real.log_div (sol.q_pos _).ne' (gaussPdf_pos _).ne', add_mul]
    exact (abs_sub _ _).trans (add_le_add (hc t) (by simpa only [sub_zero] using hd t))
  obtain ⟨hint, hderiv⟩ := gauss_smoothed_log_derivative_zero hcont
    (add_nonneg hC.le hD.le) hquad
  have hstrict : StrictMono (fun t : ℝ => Real.log (q t)) := by
    have hae : ∀ᵐ t ∂sol.μ, 0 ≤ t := by
      rw [ae_iff]
      rw [show {t : ℝ | ¬0 ≤ t} = Iio 0 by ext t; exact not_le]
      exact sol.supp_nonneg
    simpa only [q, sub_zero] using sol.tilted_log_strictMono hae
  have hmoment := gauss_log_first_moment_pos hstrict hint
  have hgap (x : ℝ) : sol.gap x = x ^ 2 / 2 -
      ∫ t : ℝ, gaussPdf (t - x) * Real.log (q t) := by
    have htrans := integral_add_right_eq_self (μ := volume)
      (fun t : ℝ => gaussPdf (t - x) * Real.log (q t)) x
    rw [sol.gap_eq_relative 0 x, sub_zero]
    simp only [add_sub_cancel_right] at htrans
    simpa only [q, sub_zero] using congrArg (fun r : ℝ => x ^ 2 / 2 - r) htrans
  have hsquare : HasDerivAt (fun x : ℝ => x ^ 2 / 2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).div_const 2
  have hfull : HasDerivAt (fun x => x ^ 2 / 2 - ∫ t : ℝ,
      gaussPdf (t - x) * Real.log (q t)) (0 - ∫ t : ℝ, t * gaussPdf t * Real.log (q t)) 0 :=
    hsquare.sub hderiv
  rw [funext hgap, hfull.deriv, zero_sub]
  exact neg_lt_zero.mpr hmoment

/-- Exact structural clauses of the half-line Gaussian limit in Theorem 4(1). -/
theorem HalfLineKKTSol.edge_structure (sol : HalfLineKKTSol) (hF0 : sol.gap 0 = 0)
    (hFneg : (1 / 2 : ℝ) < sol.gap (-1)) :
    (∀ K : Set ℝ, IsCompact K → (K ∩ sol.μ.support).Finite) ∧
    ¬ BddAbove sol.μ.support ∧ deriv sol.gap 0 < 0 ∧ sol.μ.real {0} ∈ Ioo 0 1 := by
  have hnonzero : sol.gap (-1) ≠ 0 := by linarith
  exact ⟨fun K hK => sol.support_inter_compact_finite hnonzero hK, sol.support_unbounded,
    sol.gap_deriv_zero_lt_zero, sol.endpoint_mass_pos hnonzero, sol.endpoint_mass_lt_one hF0⟩

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
