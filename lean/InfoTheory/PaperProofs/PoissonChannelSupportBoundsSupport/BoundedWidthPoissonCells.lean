import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthCm
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Poisson count cells and their continuous densities

The cell interpolation preserves the countable integral and has the Gaussian
pointwise limit. It keeps the exact Gram calculation and its continuous
limit on the same measure space.
-/

open Filter Set MeasureTheory
open scoped Topology
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- The normalized count cell with its left endpoint at the standardized count. -/
noncomputable def poissonCountCell (r : ℝ) (y : ℕ) : Set ℝ :=
  Ico (((y : ℝ) - r ^ 2) / r) (((y : ℝ) + 1 - r ^ 2) / r)

/-- Spread mass uniformly over its count cells. -/
noncomputable def poissonSpread (r : ℝ) (f : ℕ → ℝ) (v : ℝ) : ℝ :=
  ∑' y : ℕ, (poissonCountCell r y).indicator (fun _ => r * f y) v

theorem poissonSpread_measurable (r : ℝ) (f : ℕ → ℝ) : Measurable (poissonSpread r f) :=
  Measurable.tsum fun _ => measurable_const.indicator measurableSet_Ico

theorem poissonSpread_nonneg {r : ℝ} (hr : 0 ≤ r) {f : ℕ → ℝ} (hf : ∀ y, 0 ≤ f y) (v : ℝ) :
    0 ≤ poissonSpread r f v :=
  tsum_nonneg fun y => indicator_nonneg (fun _ _ => mul_nonneg hr (hf y)) v

theorem poissonSpread_eq_on_cell {r v : ℝ} (hr : 0 < r) (f : ℕ → ℝ) {y : ℕ}
    (hy : v ∈ poissonCountCell r y) : poissonSpread r f v = r * f y := by
  have hdisj {z : ℕ} (hz : v ∈ poissonCountCell r z) : z = y := by
    have hz₁ := (div_le_iff₀ hr).mp hz.1
    have hz₂ := (lt_div_iff₀ hr).mp hz.2
    have hy₁ := (div_le_iff₀ hr).mp hy.1
    have hy₂ := (lt_div_iff₀ hr).mp hy.2
    have hzy : (z : ℝ) < (y : ℝ) + 1 := by linarith
    have hyz : (y : ℝ) < (z : ℝ) + 1 := by linarith
    exact le_antisymm
      (Nat.lt_succ_iff.mp (by exact_mod_cast hzy))
      (Nat.lt_succ_iff.mp (by exact_mod_cast hyz))
  rw [poissonSpread, tsum_eq_single y]
  · rw [indicator_of_mem hy]
  · intro z hz
    exact indicator_of_notMem (fun h => hz (hdisj h)) _

theorem integral_poissonSpread {r : ℝ} (hr : 0 < r) {f : ℕ → ℝ} (hf : Summable f) :
    ∫ v, poissonSpread r f v = ∑' y, f y := by
  have hvol (y : ℕ) : volume (poissonCountCell r y) = ENNReal.ofReal (1 / r) := by
    rw [poissonCountCell, Real.volume_Ico]
    congr 1
    ring
  have hInt (y : ℕ) : Integrable ((poissonCountCell r y).indicator (fun _ => r * f y)) := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Ico
    exact integrableOn_const (hs := by
      change volume (poissonCountCell r y) ≠ ⊤
      rw [hvol]
      exact ENNReal.ofReal_ne_top)
  have hcell (y : ℕ) (k : ℝ) : ∫ v, (poissonCountCell r y).indicator (fun _ => r * k) v = k := by
    rw [integral_indicator (s := poissonCountCell r y) (by exact measurableSet_Ico), setIntegral_const, smul_eq_mul, Measure.real_def,
      hvol, ENNReal.toReal_ofReal (by positivity)]
    field_simp
  have hsum : Summable (fun y => ∫ v, ‖(poissonCountCell r y).indicator (fun _ => r * f y) v‖) := by
    refine hf.abs.congr fun y => ?_
    have hnorm (v : ℝ) : ‖(poissonCountCell r y).indicator (fun _ => r * f y) v‖ =
        (poissonCountCell r y).indicator (fun _ => r * |f y|) v := by
      by_cases h : v ∈ poissonCountCell r y
      · simp [h, norm_mul, Real.norm_eq_abs, abs_of_pos hr]
      · simp [h]
    simp_rw [hnorm, hcell]
  change (∫ v, ∑' y, (poissonCountCell r y).indicator (fun _ => r * f y) v) = _
  rw [← integral_tsum_of_summable_integral_norm hInt hsum]
  simp_rw [hcell]

theorem poissonSpread_integrable_of_nonneg {r : ℝ} (hr : 0 < r) {f : ℕ → ℝ}
    (hf : Summable f) (hnn : ∀ y, 0 ≤ f y) : Integrable (poissonSpread r f) := by
  refine ⟨(poissonSpread_measurable r f).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall (poissonSpread_nonneg hr.le hnn))]
  have hf' (y : ℕ) : ∫⁻ v, (poissonCountCell r y).indicator (fun _ => ENNReal.ofReal (r * f y)) v =
      ENNReal.ofReal (f y) := by
    rw [lintegral_indicator_const (s := poissonCountCell r y) (by exact measurableSet_Ico)]
    have hvol : volume (poissonCountCell r y) = ENNReal.ofReal (1 / r) := by
      rw [poissonCountCell, Real.volume_Ico]
      congr 1
      ring
    rw [hvol, ← ENNReal.ofReal_mul (mul_nonneg hr.le (hnn y))]
    congr 1
    field_simp
  have he (v : ℝ) : ENNReal.ofReal (poissonSpread r f v) =
      ∑' y, (poissonCountCell r y).indicator (fun _ => ENNReal.ofReal (r * f y)) v := by
    by_cases hx : ∃ y, v ∈ poissonCountCell r y
    · obtain ⟨y, hy⟩ := hx
      rw [poissonSpread_eq_on_cell hr f hy, tsum_eq_single y, indicator_of_mem hy]
      intro j hj
      apply indicator_of_notMem _ _
      intro hj'
      have hl := (div_le_iff₀ hr).mp hy.1
      have hR := (lt_div_iff₀ hr).mp hy.2
      have hl' := (div_le_iff₀ hr).mp hj'.1
      have hR' := (lt_div_iff₀ hr).mp hj'.2
      have h₁ : (y : ℝ) < (j : ℝ) + 1 := by linarith
      have h₂ : (j : ℝ) < (y : ℝ) + 1 := by linarith
      exact hj (le_antisymm (Nat.lt_succ_iff.mp (by exact_mod_cast h₂))
        (Nat.lt_succ_iff.mp (by exact_mod_cast h₁)))
    · push Not at hx
      simp only [poissonSpread, indicator_of_notMem (hx _), tsum_zero, ENNReal.ofReal_zero]
  simp_rw [he]
  have hm (y : ℕ) : AEMeasurable
      ((poissonCountCell r y).indicator (fun _ => ENNReal.ofReal (r * f y))) volume :=
    (measurable_const.indicator (show MeasurableSet (poissonCountCell r y) from measurableSet_Ico)).aemeasurable
  rw [lintegral_tsum hm]
  simp_rw [hf']
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hf]
  exact ENNReal.ofReal_lt_top

/-- The interpolation of each real Poisson row converges pointwise to
the Gaussian row at its limiting centered input coordinate. -/
theorem poissonSpread_row_tendsto {r t : ℕ → ℝ} {t₀ : ℝ}
    (hr : Tendsto r atTop atTop) (ht : Tendsto t atTop (𝓝 t₀)) (v : ℝ) :
    Tendsto (fun n => poissonSpread (r n) (poissonPmf ((r n + t n / 2) ^ 2)) v)
      atTop (𝓝 (gaussPdf (v - t₀))) := by
  let y (n : ℕ) := ⌊(r n) ^ 2 + r n * v⌋₊
  let V (n : ℕ) := ((y n : ℝ) - (r n) ^ 2) / r n
  have hlarge : ∀ᶠ n in atTop, |v| + 1 ≤ r n := hr.eventually (eventually_ge_atTop _)
  have hevent : ∀ᶠ n in atTop, 0 < r n ∧ v ∈ poissonCountCell (r n) (y n) ∧
      |V n - v| ≤ 1 / r n := by
    filter_upwards [hlarge] with n hn
    have hrₙ : 0 < r n := by linarith [abs_nonneg v]
    have hnn : 0 ≤ (r n) ^ 2 + r n * v := by
      have h := mul_nonneg hrₙ.le (show 0 ≤ r n + v by linarith [neg_abs_le v])
      nlinarith only [h]
    have hy₁ : (y n : ℝ) ≤ (r n) ^ 2 + r n * v := Nat.floor_le hnn
    have hy₂ : (r n) ^ 2 + r n * v < (y n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hc : v ∈ poissonCountCell (r n) (y n) := by
      constructor
      · exact (div_le_iff₀ hrₙ).2 (by linarith)
      · exact (lt_div_iff₀ hrₙ).2 (by linarith)
    refine ⟨hrₙ, hc, ?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr hc.1)]
    apply (le_div_iff₀ hrₙ).2
    rw [neg_sub, sub_mul, div_mul_cancel₀ _ hrₙ.ne']
    linarith
  have hV : Tendsto V atTop (𝓝 v) := by
    have hvr : Tendsto (fun n => (r n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hr
    have hd : Tendsto (fun n => |V n - v|) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) (hevent.mono fun _ h => by
        simpa only [one_div] using h.2.2) hvr
    exact Metric.tendsto_nhds.mpr fun ε hε => by
      simpa only [Real.dist_eq] using hd.eventually (Iio_mem_nhds hε)
  let G := fun n => gaussPdf (V n - t n)
  have hG : Tendsto G atTop (𝓝 (gaussPdf (v - t₀))) := by
    have hpdf : Continuous gaussPdf := by unfold gaussPdf; fun_prop
    exact hpdf.continuousAt.tendsto.comp (hV.sub ht)
  have hdiff : Tendsto (fun n => poissonSpread (r n) (poissonPmf ((r n + t n / 2) ^ 2)) v - G n)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let R := |t₀| + 1
    let T := |v| + 1
    have hR : 0 < R := by dsimp [R]; positivity
    have hT : 0 < T := by dsimp [T]; positivity
    obtain ⟨r₀, _, hloc⟩ := complex_poisson_local_limit hR hT (half_pos hε)
    have ht' := ht.eventually (Metric.ball_mem_nhds t₀ (by norm_num : (0 : ℝ) < 1))
    have hv' := hV.eventually (Metric.ball_mem_nhds v (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hevent, hr.eventually (eventually_ge_atTop r₀), ht', hv'] with n hn hr₀ htn hvn
    have htB : (t n : ℂ) ∈ Metric.closedBall (0 : ℂ) R := by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      have hh : |t n - t₀| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using htn
      exact (abs_le'.mpr ⟨by linarith [le_abs_self t₀, (abs_lt.mp hh).2],
        by linarith [neg_abs_le t₀, (abs_lt.mp hh).1]⟩)
    have hvB : |V n| ≤ T := by
      have hh : |V n - v| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hvn
      exact abs_le'.mpr ⟨by linarith [le_abs_self v, (abs_lt.mp hh).2],
        by linarith [neg_abs_le v, (abs_lt.mp hh).1]⟩
    have h := hloc hr₀ _ htB (y n) hvB
    have hcast : ((r n * poissonPmf ((r n + t n / 2) ^ 2) (y n) - G n : ℝ) : ℂ) =
        (r n : ℂ) * complexPoissonPmf (((r n : ℂ) + (t n : ℂ) / 2) ^ 2) (y n) -
          ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * Complex.exp (-(((V n : ℂ) - (t n : ℂ)) ^ 2) / 2) := by
      unfold G gaussPdf complexPoissonPmf poissonPmf
      push_cast
      rfl
    change ‖(r n : ℂ) * complexPoissonPmf (((r n : ℂ) + (t n : ℂ) / 2) ^ 2) (y n) -
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * Complex.exp (-(((V n : ℂ) - (t n : ℂ)) ^ 2) / 2)‖ ≤ ε / 2 at h
    rw [← hcast, Complex.norm_real, Real.norm_eq_abs] at h
    rw [Real.dist_eq, sub_zero, poissonSpread_eq_on_cell hn.1 _ hn.2.1]
    exact h.trans_lt (half_lt_self hε)
  have hh := hdiff.add hG
  rw [zero_add] at hh
  exact hh.congr' (Eventually.of_forall fun _ => sub_add_cancel _ _)

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poissonSpread_eq_on_cell,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.integral_poissonSpread,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poissonSpread_row_tendsto] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
