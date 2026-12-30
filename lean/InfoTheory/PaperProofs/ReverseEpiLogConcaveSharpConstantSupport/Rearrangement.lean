import InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstantSupport.GiniGainLoss

/-!
# Decreasing Rearrangement (Lemma 2) and Full Gini–Entropy Inequality (Theorem 2)

Formalizes:
- Affine transformations of 1D densities (`scaleDensity`, `shiftDensity`, `reflectDensity`)
  and their effects on `diffEntropy`, `entropyScale`, `giniMean`, `collisionFunc`, `supPdf`.
- **Lemma 2 (`lem:rearr`):** Decreasing rearrangement `rearrangementDensity f hf` is a
  log-concave density on `[0, ∞)` preserving `diffEntropy`, `collisionFunc`, `supPdf`,
  increasing `giniMean`, with equality (when superlevel lengths are strictly decreasing)
  forcing a shift or reflection a.e.
- **Theorem 2 (`thm:gini`):** For every 1D log-concave density `f`,
  `x_Z = max (1 - s_Z T_Z) 0 ∈ [0, 1 - 2/e]`,
  `G_Z ≤ s_Z * (1 - x_Z^2 / 9)`,
  and `G_Z = s_Z` if and only if `f` is a translated, scaled, or reflected one-sided
  exponential density a.e.
-/

open scoped BigOperators NNReal ENNReal Real Topology
open InfoTheory MeasureTheory Set Real Filter

namespace InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstant

/-! ### Log-Concavity Helpers -/

lemma logConcave_rpow_ge {f : Density 1} (hf : LogConcaveLineDensity f)
    {x y t : ℝ} (hx : 0 < pdf1 f x) (hy : 0 < pdf1 f y) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    pdf1 f x ^ (1 - t) * pdf1 f y ^ t ≤ pdf1 f ((1 - t) * x + t * y) := by
  have hmem : (1 - t) * x + t * y ∈ {z : ℝ | 0 < pdf1 f z} := by
    have := hf.1 hx hy (show 0 ≤ 1 - t by linarith) ht0 (by ring)
    simpa [smul_eq_mul, pdf1] using this
  have hlog := hf.2 hx hy (show 0 ≤ 1 - t by linarith) ht0 (by ring)
  simp only [smul_eq_mul] at hlog
  have hpos : 0 < pdf1 f ((1 - t) * x + t * y) := hmem
  calc pdf1 f x ^ (1 - t) * pdf1 f y ^ t
      = Real.exp ((1 - t) * Real.log (pdf1 f x) + t * Real.log (pdf1 f y)) := by
        rw [Real.exp_add, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hy, mul_comm (1 - t), mul_comm t]
    _ ≤ Real.exp (Real.log (pdf1 f ((1 - t) * x + t * y))) := Real.exp_le_exp.mpr hlog
    _ = pdf1 f ((1 - t) * x + t * y) := Real.exp_log hpos

lemma logConcave_of_rpow {f : Density 1}
    (h : ∀ x y t : ℝ, 0 < pdf1 f x → 0 < pdf1 f y → 0 ≤ t → t ≤ 1 →
      pdf1 f x ^ (1 - t) * pdf1 f y ^ t ≤ pdf1 f ((1 - t) * x + t * y)) :
    LogConcaveLineDensity f := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    have ha' : a = 1 - b := by linarith
    subst ha'; simp only [smul_eq_mul]
    have hge := h x y b hx hy hb (by linarith)
    exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _)) hge
  · intro x hx y hy a b ha hb hab
    have ha' : a = 1 - b := by linarith
    subst ha'; simp only [smul_eq_mul]
    have hge := h x y b hx hy hb (by linarith)
    have hpos := mul_pos (Real.rpow_pos_of_pos hx (1 - b)) (Real.rpow_pos_of_pos hy b)
    have hlog := Real.log_le_log hpos hge
    rw [Real.log_mul (Real.rpow_pos_of_pos hx _).ne' (Real.rpow_pos_of_pos hy _).ne',
      Real.log_rpow hx, Real.log_rpow hy] at hlog
    exact hlog

private lemma integral_comp_affine (g : ℝ → ℝ) {a : ℝ} (_ha : a ≠ 0) (b : ℝ) :
    ∫ u : ℝ, g (a * u + b) = |a|⁻¹ * ∫ t : ℝ, g t := by
  have h1 : (∫ u : ℝ, g (a * u + b)) = ∫ u : ℝ, (fun t => g (t + b)) (a * u) := rfl
  rw [h1, Measure.integral_comp_mul_left (fun t => g (t + b)) a, smul_eq_mul, integral_add_right_eq_self, abs_inv]

lemma pdf1_le_supPdf {f : Density 1} (hf : LogConcaveLineDensity f) (x : ℝ) :
    pdf1 f x ≤ supPdf f := by
  by_cases h0 : 0 < pdf1 f x
  · exact le_csSup (supPdf_bddAbove hf) ⟨x, h0, rfl⟩
  · exact (le_antisymm (not_lt.mp h0) (pdf1_nonneg f x)).trans_le (supPdf_pos hf).le

lemma logConcave_entropy_integrable {f : Density 1} (hf : LogConcaveLineDensity f) :
    Integrable (fun x : ℝ => if pdf1 f x ≤ 0 then 0 else -pdf1 f x * Real.log (pdf1 f x)) volume := by
  have h := (logConcave_basic_integrability hf).2.2.2.2
  rw [← Bridge.integrable_fin1_iff]
  refine h.congr (Eventually.of_forall fun x => ?_)
  have hx : (fun _ : Fin 1 => x 0) = x := funext fun i => congrArg x (Fin.eq_zero i).symm
  simp only [pdf1, hx]

/-! ### Affine Transformations of 1D Densities -/

/-- Rescaled density of `a * Z` for `a > 0`: `x ↦ a⁻¹ * f(x / a)`. -/
noncomputable def scaleDensity (a : ℝ) (ha : 0 < a) (f : Density 1) : Density 1 where
  pdf x := a⁻¹ * f.pdf (fun i => x i / a)
  nonneg x := mul_nonneg (inv_nonneg.mpr ha.le) (f.nonneg _)
  integrable := by
    have h1 : Integrable (fun t : ℝ => a⁻¹ * pdf1 f (t / a)) volume := by
      have hcomp := (pdf1_integrable f).comp_div ha.ne'
      exact hcomp.const_mul a⁻¹
    rw [← Bridge.integrable_fin1_iff] at h1
    refine h1.congr (Eventually.of_forall fun x => ?_)
    dsimp only [pdf1]; congr 2; funext i; rw [Fin.eq_zero i]
  integral_one := by
    have heq : (fun x : Fin 1 → ℝ => a⁻¹ * f.pdf (fun i => x i / a)) =
        fun x : Fin 1 → ℝ => a⁻¹ * pdf1 f (x 0 / a) := by
      funext x; dsimp only [pdf1]; congr 2; funext i; rw [Fin.eq_zero i]
    rw [heq, Bridge.integral_fin1_eq (fun t => a⁻¹ * pdf1 f (t / a)),
      integral_const_mul, Measure.integral_comp_div (pdf1 f) a, smul_eq_mul,
      abs_of_pos ha, pdf1_integral_one, mul_one, inv_mul_cancel₀ ha.ne']

lemma pdf1_scaleDensity (a : ℝ) (ha : 0 < a) (f : Density 1) (x : ℝ) :
    pdf1 (scaleDensity a ha f) x = a⁻¹ * pdf1 f (x / a) := rfl

lemma logConcave_scaleDensity {f : Density 1} (hf : LogConcaveLineDensity f)
    {a : ℝ} (ha : 0 < a) : LogConcaveLineDensity (scaleDensity a ha f) := by
  refine logConcave_of_rpow fun x y t hx hy ht0 ht1 => ?_
  simp only [pdf1_scaleDensity] at hx hy ⊢
  have hx' : 0 < pdf1 f (x / a) := (mul_pos_iff_of_pos_left (inv_pos.mpr ha)).mp hx
  have hy' : 0 < pdf1 f (y / a) := (mul_pos_iff_of_pos_left (inv_pos.mpr ha)).mp hy
  have hxy : ((1 - t) * x + t * y) / a = (1 - t) * (x / a) + t * (y / a) := by ring
  rw [hxy]
  have hconc := logConcave_rpow_ge hf hx' hy' ht0 ht1
  rw [Real.mul_rpow (inv_nonneg.mpr ha.le) hx'.le,
    Real.mul_rpow (inv_nonneg.mpr ha.le) hy'.le]
  calc a⁻¹ * pdf1 f ((1 - t) * (x / a) + t * (y / a))
      ≥ a⁻¹ * (pdf1 f (x / a) ^ (1 - t) * pdf1 f (y / a) ^ t) :=
        mul_le_mul_of_nonneg_left hconc (inv_nonneg.mpr ha.le)
    _ = (a⁻¹ ^ (1 - t) * a⁻¹ ^ t) * (pdf1 f (x / a) ^ (1 - t) * pdf1 f (y / a) ^ t) := by
        rw [← Real.rpow_add (inv_pos.mpr ha), sub_add_cancel, Real.rpow_one]
    _ = (a⁻¹ ^ (1 - t) * pdf1 f (x / a) ^ (1 - t)) * (a⁻¹ ^ t * pdf1 f (y / a) ^ t) := by ring

lemma diffEntropy_scaleDensity {f : Density 1} (hf : LogConcaveLineDensity f)
    {a : ℝ} (ha : 0 < a) :
    diffEntropy (scaleDensity a ha f) = diffEntropy f + Real.log a := by
  rw [diffEntropy_eq_integral_pdf1, diffEntropy_eq_integral_pdf1]
  have hf_int := logConcave_entropy_integrable hf
  have hsplit : (fun x : ℝ => if pdf1 (scaleDensity a ha f) x ≤ 0 then 0
      else -pdf1 (scaleDensity a ha f) x * Real.log (pdf1 (scaleDensity a ha f) x)) =
      fun x : ℝ => a⁻¹ * (if pdf1 f (x / a) ≤ 0 then 0
        else -pdf1 f (x / a) * Real.log (pdf1 f (x / a))) +
        Real.log a * (a⁻¹ * pdf1 f (x / a)) := by
    funext x
    simp only [pdf1_scaleDensity]
    by_cases h0 : pdf1 f (x / a) ≤ 0
    · have h0' : pdf1 f (x / a) = 0 := le_antisymm h0 (pdf1_nonneg f _)
      simp [h0']
    · push Not at h0
      have ha' : 0 < a⁻¹ * pdf1 f (x / a) := mul_pos (inv_pos.mpr ha) h0
      simp only [not_le.mpr ha', not_le.mpr h0, ↓reduceIte,
        Real.log_mul (inv_pos.mpr ha).ne' h0.ne', Real.log_inv]
      ring
  rw [hsplit]
  have h1 : Integrable (fun x : ℝ => a⁻¹ * (if pdf1 f (x / a) ≤ 0 then 0
      else -pdf1 f (x / a) * Real.log (pdf1 f (x / a)))) volume :=
    (hf_int.comp_div ha.ne').const_mul a⁻¹
  have h2 : Integrable (fun x : ℝ => Real.log a * (a⁻¹ * pdf1 f (x / a))) volume :=
    ((pdf1_integrable f).comp_div ha.ne').const_mul a⁻¹ |>.const_mul (Real.log a)
  rw [integral_add h1 h2, integral_const_mul,
    Measure.integral_comp_div (fun t => if pdf1 f t ≤ 0 then 0 else -pdf1 f t * Real.log (pdf1 f t)) a,
    smul_eq_mul, abs_of_pos ha, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul,
    integral_const_mul, integral_const_mul, Measure.integral_comp_div (pdf1 f) a,
    smul_eq_mul, abs_of_pos ha, pdf1_integral_one, mul_one, inv_mul_cancel₀ ha.ne', mul_one]

lemma entropyScale_scaleDensity {f : Density 1} (hf : LogConcaveLineDensity f)
    {a : ℝ} (ha : 0 < a) :
    entropyScale (scaleDensity a ha f) = a * entropyScale f := by
  unfold entropyScale
  rw [diffEntropy_scaleDensity hf ha,
    show diffEntropy f + Real.log a - 1 = (diffEntropy f - 1) + Real.log a by ring,
    Real.exp_add, Real.exp_log ha, mul_comm]

lemma collisionFunc_scaleDensity (f : Density 1) {a : ℝ} (ha : 0 < a) :
    collisionFunc (scaleDensity a ha f) = collisionFunc f / a := by
  unfold collisionFunc
  have hsq : (fun x : ℝ => pdf1 (scaleDensity a ha f) x ^ 2) =
      fun x : ℝ => a⁻¹ ^ 2 * pdf1 f (x / a) ^ 2 := by
    funext x; simp only [pdf1_scaleDensity]; ring
  rw [hsq, integral_const_mul, Measure.integral_comp_div (fun t => pdf1 f t ^ 2) a,
    smul_eq_mul, abs_of_pos ha]
  field_simp [ha.ne']

lemma giniMean_scaleDensity (f : Density 1) {a : ℝ} (ha : 0 < a) :
    giniMean (scaleDensity a ha f) = a * giniMean f := by
  unfold giniMean
  have hinner : ∀ x : ℝ, (∫ y : ℝ, |x - y| * pdf1 (scaleDensity a ha f) x * pdf1 (scaleDensity a ha f) y) =
      pdf1 f (x / a) * ∫ v : ℝ, |x / a - v| * pdf1 f v := fun x => by
    have heq : (fun y : ℝ => |x - y| * pdf1 (scaleDensity a ha f) x * pdf1 (scaleDensity a ha f) y) =
        fun y : ℝ => (a⁻¹ * pdf1 f (x / a)) * (|x / a - y / a| * pdf1 f (y / a)) := by
      funext y; simp only [pdf1_scaleDensity]
      have habs : |x - y| = a * |x / a - y / a| := by
        have h1 : x - y = a * (x / a - y / a) := by field_simp [ha.ne']
        rw [h1, abs_mul, abs_of_pos ha]
      rw [habs]; field_simp [ha.ne']
    rw [heq, integral_const_mul,
      Measure.integral_comp_div (fun v => |x / a - v| * pdf1 f v) a, smul_eq_mul,
      abs_of_pos ha, mul_comm (a⁻¹ * pdf1 f (x / a)), ← mul_assoc]
    field_simp [ha.ne']
  simp_rw [hinner]
  rw [Measure.integral_comp_div (fun u => pdf1 f u * ∫ v : ℝ, |u - v| * pdf1 f v) a,
    smul_eq_mul, abs_of_pos ha]
  congr 1; apply integral_congr_ae; refine Eventually.of_forall fun u => ?_
  dsimp only
  rw [← integral_const_mul (pdf1 f u)]
  exact integral_congr_ae (Eventually.of_forall fun v => by ring)

/-- One-sided exponential density of `b + a * E` for `a ≠ 0`, `b ∈ ℝ`. -/
noncomputable def oneSidedExpPdf (a b x : ℝ) : ℝ :=
  if 0 ≤ (x - b) / a then |a|⁻¹ * Real.exp (-((x - b) / a)) else 0

/-! ### Nested-Interval Mean Distance Formula -/

/-- Exact 1D integral `∫ x in Ioo a b, |x - y| = ((y - a)^2 + (b - y)^2) / 2` for `y ∈ [a, b]`. -/
private lemma integral_abs_sub_Ioo {a b y : ℝ} (hay : a ≤ y) (hyb : y ≤ b) :
    ∫ x in Ioo a b, |x - y| = ((y - a) ^ 2 + (b - y) ^ 2) / 2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hay.trans hyb)]
  have hint1 : IntervalIntegrable (fun x => |x - y|) volume a y :=
    (continuous_abs.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun x => |x - y|) volume y b :=
    (continuous_abs.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hL : ∫ x in a..y, |x - y| = (y - a) ^ 2 / 2 := by
    have hcongr : ∫ x in a..y, |x - y| = ∫ x in a..y, (y - x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hay] at hx
      rw [abs_of_nonpos (by linarith [hx.2])]; ring
    rw [hcongr]
    have hd : ∀ x ∈ Set.uIcc a y, HasDerivAt (fun x => -(y - x) ^ 2 / 2) (y - x) x := fun x _ =>
      ((((hasDerivAt_const x y).sub (hasDerivAt_id x)).pow 2).neg.div_const 2).congr_deriv (by simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
    ring
  have hR : ∫ x in y..b, |x - y| = (b - y) ^ 2 / 2 := by
    have hcongr : ∫ x in y..b, |x - y| = ∫ x in y..b, (x - y) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hyb] at hx
      rw [abs_of_nonneg (by linarith [hx.1])]
    rw [hcongr]
    have hd : ∀ x ∈ Set.uIcc y b, HasDerivAt (fun x => (x - y) ^ 2 / 2) (x - y) x := fun x _ =>
      ((((hasDerivAt_id x).sub (hasDerivAt_const x y)).pow 2).div_const 2).congr_deriv (by simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_id.sub continuous_const).intervalIntegrable _ _)]
    ring
  rw [hL, hR]; ring

/-- Exact nested-interval double integral formula: for `a₁ ≤ a₂ ≤ b₂ ≤ b₁`,
`∫_{Ioo a₂ b₂} ∫_{Ioo a₁ b₁} |x - y| dx dy = L₂ * L₁^2 / 4 + L₂^3 / 12 + L₂ * (c₂ - c₁)^2`,
and its gap below the left-aligned rearrangement `(0, L₁) × (0, L₂)` is
exactly `L₂ * (b₁ - b₂) * (a₂ - a₁) ≥ 0`. -/
private lemma nested_interval_dist_gap {a₁ b₁ a₂ b₂ : ℝ}
    (ha : a₁ ≤ a₂) (h2 : a₂ ≤ b₂) (hb : b₂ ≤ b₁) :
    (∫ y in Ioo (0 : ℝ) (b₂ - a₂), ∫ x in Ioo (0 : ℝ) (b₁ - a₁), |x - y|) -
      (∫ y in Ioo a₂ b₂, ∫ x in Ioo a₁ b₁, |x - y|) =
      (b₂ - a₂) * (b₁ - b₂) * (a₂ - a₁) := by
  have heval : ∀ (u₁ v₁ u₂ v₂ : ℝ), u₁ ≤ u₂ → u₂ ≤ v₂ → v₂ ≤ v₁ →
      (∫ y in Ioo u₂ v₂, ∫ x in Ioo u₁ v₁, |x - y|) =
        ((v₂ - u₁) ^ 3 - (u₂ - u₁) ^ 3 + (v₁ - u₂) ^ 3 - (v₁ - v₂) ^ 3) / 6 := by
    intro u₁ v₁ u₂ v₂ hu h2' hv
    rw [setIntegral_congr_fun measurableSet_Ioo (fun y hy =>
      integral_abs_sub_Ioo (hu.trans hy.1.le) (hy.2.le.trans hv))]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h2']
    have hd : ∀ y ∈ Set.uIcc u₂ v₂,
        HasDerivAt (fun y => ((y - u₁) ^ 3 - (v₁ - y) ^ 3) / 6) (((y - u₁) ^ 2 + (v₁ - y) ^ 2) / 2) y :=
      fun y _ =>
        (((((hasDerivAt_id y).sub (hasDerivAt_const y u₁)).pow 3).sub
          (((hasDerivAt_const y v₁).sub (hasDerivAt_id y)).pow 3)).div_const 6).congr_deriv (by simp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((((continuous_id.sub continuous_const).pow 2).add
        ((continuous_const.sub continuous_id).pow 2)).div_const 2).intervalIntegrable _ _)]
    ring
  rw [heval 0 (b₁ - a₁) 0 (b₂ - a₂) le_rfl (sub_nonneg.mpr h2) (by linarith),
    heval a₁ b₁ a₂ b₂ ha h2 hb]
  ring

/-! ### Superlevel Sets and Decreasing Rearrangement (Lemma 2) -/

/-- Open superlevel set `{x : ℝ | v < pdf1 f x}`. -/
def superlevel (f : Density 1) (v : ℝ) : Set ℝ :=
  {x : ℝ | v < pdf1 f x}

/-- Superlevel length `λ(v) = |{x : f(x) > v}|`. -/
noncomputable def superlevelLen (f : Density 1) (v : ℝ) : ℝ :=
  volume.real (superlevel f v)

/-- Decreasing rearrangement density `f*(x) = |{v ∈ (0, M) : λ(v) > x}|` for `x ≥ 0`, `0` for `x < 0`. -/
noncomputable def rearrPdf (f : Density 1) (x : ℝ) : ℝ :=
  if x < 0 then 0 else volume.real {v : ℝ | v ∈ Ioo 0 (supPdf f) ∧ x < superlevelLen f v}

private lemma superlevel_convex {f : Density 1} (hf : LogConcaveLineDensity f)
    {v : ℝ} (hv : 0 ≤ v) : Convex ℝ (superlevel f v) := by
  intro x hx y hy a b ha hb hab
  change v < pdf1 f (a • x + b • y)
  simp only [smul_eq_mul]
  have ha' : a = 1 - b := by linarith
  subst ha'
  have hx' : v < pdf1 f x := hx
  have hy' : v < pdf1 f y := hy
  have hfx_pos : 0 < pdf1 f x := lt_of_le_of_lt hv hx'
  have hfy_pos : 0 < pdf1 f y := lt_of_le_of_lt hv hy'
  have hconc := logConcave_rpow_ge hf hfx_pos hfy_pos hb (by linarith)
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hfx_pos _) (Real.rpow_pos_of_pos hfy_pos _)) hconc
  · have hlt : v < pdf1 f x ^ (1 - b) * pdf1 f y ^ b := by
      rcases eq_or_lt_of_le hb with rfl | hb_pos
      · simpa using hx'
      · rcases eq_or_lt_of_le (show 0 ≤ 1 - b by linarith) with h1b | h1b_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; simpa using hy'
        · calc v = v ^ (1 - b) * v ^ b := by
                rw [← Real.rpow_add hv_pos, sub_add_cancel, Real.rpow_one]
            _ < pdf1 f x ^ (1 - b) * pdf1 f y ^ b :=
                mul_lt_mul'' (Real.rpow_lt_rpow hv_pos.le hx' h1b_pos)
                  (Real.rpow_lt_rpow hv_pos.le hy' hb_pos)
                  (Real.rpow_pos_of_pos hv_pos _).le (Real.rpow_pos_of_pos hv_pos _).le
    exact lt_of_lt_of_le hlt hconc

/-- For `v ∈ (0, supPdf f)`, `superlevel f v` is bounded, nonempty, contains a nonempty open
interval `(sInf, sSup)`, and has positive finite length `sSup - sInf`. -/
private lemma superlevel_interval_props {f : Density 1} (hf : LogConcaveLineDensity f)
    {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) (supPdf f)) :
    let S := superlevel f v
    S.Nonempty ∧ BddBelow S ∧ BddAbove S ∧
    sInf S < sSup S ∧
    Ioo (sInf S) (sSup S) ⊆ S ∧ S ⊆ Icc (sInf S) (sSup S) ∧
    superlevelLen f v = sSup S - sInf S ∧ 0 < superlevelLen f v := by
  intro S
  -- Boundedness from exponential tails `pdf1 f x ≤ C * exp (-κ * |x|)`:
  obtain ⟨κ, C, hκ, hC, hexp⟩ := logConcave_exp_bound hf
  have hbdd : ∀ x ∈ S, |x| ≤ max 0 (Real.log (C / v) / κ) := fun x hx => by
    have hv_lt : v < C * Real.exp (-κ * |x|) := lt_of_lt_of_le hx (hexp x)
    have hdiv : v / C < Real.exp (-κ * |x|) := (div_lt_iff₀ hC).mpr (by linarith)
    have hlog := Real.log_lt_log (div_pos hv.1 hC) hdiv
    rw [Real.log_exp, Real.log_div hv.1.ne' hC.ne'] at hlog
    have hle : |x| ≤ Real.log (C / v) / κ := by
      rw [le_div_iff₀ hκ, Real.log_div hC.ne' hv.1.ne']; linarith
    exact hle.trans (le_max_right _ _)
  set R := max 0 (Real.log (C / v) / κ)
  have hBddBelow : BddBelow S := ⟨-R, fun x hx => by linarith [(abs_le.mp (hbdd x hx)).1]⟩
  have hBddAbove : BddAbove S := ⟨R, fun x hx => (abs_le.mp (hbdd x hx)).2⟩
  -- Nonemptiness: since `v < supPdf f = sSup (pdf1 f '' {x | 0 < pdf1 f x})`:
  have hne : S.Nonempty := by
    have hpos_ne : (pdf1 f '' {x : ℝ | 0 < pdf1 f x}).Nonempty := by
      by_contra h
      have h0 : supPdf f = 0 := by unfold supPdf; rw [not_nonempty_iff_eq_empty.mp h, Real.sSup_empty]
      linarith [hv.1, hv.2]
    obtain ⟨y, ⟨x, _, rfl⟩, hvy⟩ := exists_lt_of_lt_csSup hpos_ne hv.2
    exact ⟨x, hvy⟩
  -- Convexity gives `Ioo (sInf S) (sSup S) ⊆ S ⊆ Icc (sInf S) (sSup S)`:
  have hconv := superlevel_convex hf hv.1.le
  have hsub_Icc : S ⊆ Icc (sInf S) (sSup S) := fun x hx =>
    ⟨csInf_le hBddBelow hx, le_csSup hBddAbove hx⟩
  have hIoo_sub : Ioo (sInf S) (sSup S) ⊆ S := fun x hx => by
    obtain ⟨x₁, hx₁, hx₁_lt⟩ := exists_lt_of_csInf_lt hne hx.1
    obtain ⟨x₂, hx₂, hx₂_gt⟩ := exists_lt_of_lt_csSup hne hx.2
    have hmem : x ∈ Icc x₁ x₂ := ⟨hx₁_lt.le, hx₂_gt.le⟩
    exact hconv.ordConnected.out hx₁ hx₂ hmem
  -- Positive length: pick `x₀ ∈ S`, and another point `y ≠ x₀` with `pdf1 f y > 0` (since `∫ pdf1 f = 1`):
  have hlt : sInf S < sSup S := by
    obtain ⟨x₀, hx₀⟩ := hne
    have hex_y : ∃ y : ℝ, y ≠ x₀ ∧ 0 < pdf1 f y := by
      by_contra hall; push Not at hall
      have hae : pdf1 f =ᵐ[volume] 0 := by
        filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := x₀))] with y hy
        exact le_antisymm (hall y hy) (pdf1_nonneg f y)
      have h0 : ∫ x, pdf1 f x = 0 := by
        calc ∫ x, pdf1 f x = ∫ x, (0 : ℝ) := integral_congr_ae hae
          _ = 0 := integral_zero _ _
      linarith [pdf1_integral_one f]
    obtain ⟨y, hy_ne, hy_pos⟩ := hex_y
    -- For small `t ∈ (0, 1)`, `f((1-t)x₀ + ty) ≥ f(x₀)^(1-t) * f(y)^t → f(x₀) > v`:
    have htend : Tendsto (fun t : ℝ => pdf1 f x₀ ^ (1 - t) * pdf1 f y ^ t) (𝓝[>] 0) (𝓝 (pdf1 f x₀)) := by
      have h1 : Tendsto (fun t : ℝ => pdf1 f x₀ ^ (1 - t) * pdf1 f y ^ t) (𝓝 0)
          (𝓝 (pdf1 f x₀ ^ (1 - (0 : ℝ)) * pdf1 f y ^ (0 : ℝ))) :=
        ((continuousAt_const.rpow (continuousAt_const.sub continuousAt_id)
          (Or.inl (lt_trans hv.1 hx₀).ne')).mul
          (continuousAt_const.rpow continuousAt_id (Or.inl hy_pos.ne')))
      simp only [sub_zero, Real.rpow_one, Real.rpow_zero, mul_one] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), v < pdf1 f x₀ ^ (1 - t) * pdf1 f y ^ t :=
      htend.eventually (lt_mem_nhds hx₀)
    obtain ⟨t, ht_lt, ht_in⟩ := (hev.and (Ioo_mem_nhdsGT zero_lt_one)).exists
    set z := (1 - t) * x₀ + t * y
    have hz_mem : z ∈ S := lt_of_lt_of_le ht_lt
      (logConcave_rpow_ge hf (lt_trans hv.1 hx₀) hy_pos ht_in.1.le ht_in.2.le)
    have hz_ne : z ≠ x₀ := by
      intro heq
      have : t * (y - x₀) = 0 := by linarith
      rcases mul_eq_zero.mp this with rfl | hyx
      · exact ht_in.1.ne' rfl
      · exact hy_ne (sub_eq_zero.mp hyx)
    rcases lt_or_gt_of_ne hz_ne with hzx | hxz
    · exact lt_of_le_of_lt (csInf_le hBddBelow hz_mem) (lt_of_lt_of_le hzx (le_csSup hBddAbove hx₀))
    · exact lt_of_le_of_lt (csInf_le hBddBelow hx₀) (lt_of_lt_of_le hxz (le_csSup hBddAbove hz_mem))
  have hlen : superlevelLen f v = sSup S - sInf S := by
    unfold superlevelLen Measure.real
    have h1 : volume (Ioo (sInf S) (sSup S)) ≤ volume S := measure_mono hIoo_sub
    have h2 : volume S ≤ volume (Icc (sInf S) (sSup S)) := measure_mono hsub_Icc
    rw [Real.volume_Ioo] at h1
    rw [Real.volume_Icc] at h2
    rw [le_antisymm h2 h1, ENNReal.toReal_ofReal (sub_nonneg.mpr hlt.le)]
  exact ⟨hne, hBddBelow, hBddAbove, hlt, hIoo_sub, hsub_Icc, hlen, by linarith⟩

private lemma superlevel_measurableSet {f : Density 1} (hf : LogConcaveLineDensity f)
    {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) (supPdf f)) : MeasurableSet (superlevel f v) := by
  obtain ⟨_, _, _, _, hIoo, hIcc, _, _⟩ := superlevel_interval_props hf hv
  have hS : superlevel f v = Ioo (sInf (superlevel f v)) (sSup (superlevel f v)) ∪
      (superlevel f v ∩ {sInf (superlevel f v), sSup (superlevel f v)}) := by
    ext x; constructor
    · intro hx
      have hcc := hIcc hx
      rcases eq_or_lt_of_le hcc.1 with rfl | h1
      · exact Or.inr ⟨hx, Or.inl rfl⟩
      · rcases eq_or_lt_of_le hcc.2 with rfl | h2
        · exact Or.inr ⟨hx, Or.inr rfl⟩
        · exact Or.inl ⟨h1, h2⟩
    · rintro (h | ⟨h, _⟩); exact hIoo h; exact h
  rw [hS]
  refine measurableSet_Ioo.union ?_
  have hfin : (superlevel f v ∩ {sInf (superlevel f v), sSup (superlevel f v)}).Finite :=
    (Set.toFinite _).subset inter_subset_right
  exact hfin.measurableSet

lemma logConcave_measurable {f : Density 1} (hf : LogConcaveLineDensity f) :
    Measurable (pdf1 f) := by
  refine measurable_of_Ioi fun v => ?_
  change MeasurableSet (superlevel f v)
  by_cases hv0 : v < 0
  · have : superlevel f v = univ := by
      ext x; simp only [superlevel, mem_setOf_eq, mem_univ, iff_true]
      exact lt_of_lt_of_le hv0 (pdf1_nonneg f x)
    rw [this]; exact MeasurableSet.univ
  · push Not at hv0
    by_cases hvM : v < supPdf f
    · rcases eq_or_lt_of_le hv0 with rfl | hv_pos
      · -- `superlevel f 0 = ⋃ n, superlevel f (supPdf f / (n + 2))`!
        have hunion : superlevel f 0 = ⋃ n : ℕ, superlevel f (supPdf f / ((n : ℝ) + 2)) := by
          ext x; simp only [superlevel, mem_setOf_eq, mem_iUnion]
          constructor
          · intro hx
            obtain ⟨n, hn⟩ := exists_nat_gt (supPdf f / pdf1 f x)
            refine ⟨n, ?_⟩
            rw [div_lt_iff₀ (by positivity)]
            have := (div_lt_iff₀ hx).mp hn
            nlinarith [supPdf_pos hf]
          · rintro ⟨n, hx⟩
            exact lt_trans (div_pos (supPdf_pos hf) (by positivity)) hx
        rw [hunion]
        refine MeasurableSet.iUnion fun n => superlevel_measurableSet hf ⟨div_pos (supPdf_pos hf) (by positivity), ?_⟩
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [supPdf_pos hf, Nat.cast_nonneg (α := ℝ) n]
      · exact superlevel_measurableSet hf ⟨hv_pos, hvM⟩
    · have : superlevel f v = ∅ := by
        ext x; simp only [superlevel, mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
        exact (pdf1_le_supPdf hf x).trans (not_lt.mp hvM)
      rw [this]; exact MeasurableSet.empty

private lemma superlevelLen_nonneg (f : Density 1) (v : ℝ) : 0 ≤ superlevelLen f v :=
  ENNReal.toReal_nonneg

private lemma superlevelLen_antitone {f : Density 1} (hf : LogConcaveLineDensity f) :
    AntitoneOn (superlevelLen f) (Ioo (0 : ℝ) (supPdf f)) := fun v₁ hv₁ v₂ hv₂ h12 => by
  unfold superlevelLen Measure.real
  have hsub : superlevel f v₂ ⊆ superlevel f v₁ := fun x hx => lt_of_le_of_lt h12 hx
  have hfin : volume (superlevel f v₁) ≠ ⊤ := by
    obtain ⟨_, _, _, _, _, hIcc, _, _⟩ := superlevel_interval_props hf hv₁
    exact ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono hIcc)
  exact ENNReal.toReal_mono hfin (measure_mono hsub)

/-- Right-continuity of `superlevelLen f`: if `x < λ(v)` for `v ∈ (0, M)`, then `x < λ(w)` for some `w ∈ (v, M)`. -/
private lemma superlevelLen_right_open {f : Density 1} (hf : LogConcaveLineDensity f)
    {v x : ℝ} (hv : v ∈ Ioo (0 : ℝ) (supPdf f)) (hx : x < superlevelLen f v) :
    ∃ w ∈ Ioo v (supPdf f), x < superlevelLen f w := by
  -- Use `superlevel f v = ⋃ n : ℕ, superlevel f (v + (M - v) / (n + 2))`:
  set M := supPdf f
  set seq : ℕ → ℝ := fun n => v + (M - v) / ((n : ℝ) + 2)
  have hseq_mem : ∀ n : ℕ, seq n ∈ Ioo v M := fun n => by
    dsimp only [seq]
    have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpos : 0 < (M - v) / ((n : ℝ) + 2) := div_pos (by linarith [hv.2]) (by positivity)
    have hlt : (M - v) / ((n : ℝ) + 2) < M - v := (div_lt_iff₀ (by positivity)).mpr (by nlinarith [hv.2])
    exact ⟨by linarith, by linarith⟩
  have hmono : Monotone (fun n : ℕ => superlevel f (seq n)) := fun m n hmn y hy => by
    have hle : seq n ≤ seq m := by
      dsimp only [seq]
      have : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
      have := div_le_div_of_nonneg_left (show 0 ≤ M - v by linarith [hv.2]) (by positivity : (0 : ℝ) < (m : ℝ) + 2) this
      linarith
    exact lt_of_le_of_lt hle hy
  have hunion : superlevel f v = ⋃ n : ℕ, superlevel f (seq n) := by
    ext y; simp only [mem_iUnion, superlevel, mem_setOf_eq]
    constructor
    · intro hy
      obtain ⟨n, hn⟩ := exists_nat_gt ((M - v) / (pdf1 f y - v))
      refine ⟨n, ?_⟩
      dsimp only [seq]
      have hpos : 0 < pdf1 f y - v := by linarith
      have h1 : (M - v) / ((n : ℝ) + 2) < pdf1 f y - v := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hpos).mp hn
        nlinarith
      linarith
    · rintro ⟨n, hy⟩
      exact lt_trans (hseq_mem n).1 hy
  have htend_vol : Tendsto (fun n : ℕ => volume (superlevel f (seq n))) atTop (𝓝 (volume (superlevel f v))) := by
    rw [hunion]; exact tendsto_measure_iUnion_atTop hmono
  have hfin : volume (superlevel f v) ≠ ⊤ := by
    obtain ⟨_, _, _, _, _, hIcc, _, _⟩ := superlevel_interval_props hf hv
    exact ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono hIcc)
  have htend_real : Tendsto (fun n : ℕ => superlevelLen f (seq n)) atTop (𝓝 (superlevelLen f v)) :=
    (ENNReal.continuousAt_toReal hfin).tendsto.comp htend_vol
  obtain ⟨n, hn⟩ := (htend_real.eventually (lt_mem_nhds hx)).exists
  exact ⟨seq n, hseq_mem n, hn⟩

/-- Superlevel sandwich of `rearrPdf`: for every `v ∈ (0, M)`,
`Ico 0 (λ v) ⊆ {x | v < f*(x)} ⊆ Icc 0 (λ v)`. -/
private lemma rearrPdf_superlevel_sandwich {f : Density 1} (hf : LogConcaveLineDensity f)
    {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) (supPdf f)) :
    Ico (0 : ℝ) (superlevelLen f v) ⊆ {x : ℝ | v < rearrPdf f x} ∧
    {x : ℝ | v < rearrPdf f x} ⊆ Icc (0 : ℝ) (superlevelLen f v) := by
  have hant := superlevelLen_antitone hf
  constructor
  · intro x hx
    change v < rearrPdf f x
    unfold rearrPdf; rw [if_neg (not_lt.mpr hx.1)]
    obtain ⟨w, hw, hxw⟩ := superlevelLen_right_open hf hv hx.2
    have hsub : Ioo (0 : ℝ) w ⊆ {u : ℝ | u ∈ Ioo 0 (supPdf f) ∧ x < superlevelLen f u} := fun u hu =>
      ⟨⟨hu.1, lt_trans hu.2 hw.2⟩, lt_of_lt_of_le hxw (hant ⟨hu.1, lt_trans hu.2 hw.2⟩ ⟨lt_trans hv.1 hw.1, hw.2⟩ hu.2.le)⟩
    have hfin : volume {u : ℝ | u ∈ Ioo 0 (supPdf f) ∧ x < superlevelLen f u} ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
        (measure_mono fun _ h => h.1)
    have hle : w ≤ volume.real {u : ℝ | u ∈ Ioo 0 (supPdf f) ∧ x < superlevelLen f u} := by
      have hm := ENNReal.toReal_mono hfin (measure_mono hsub)
      rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [hv.1, hw.1])] at hm
      simpa [Measure.real] using hm
    exact lt_of_lt_of_le hw.1 hle
  · intro x hx
    change v < rearrPdf f x at hx
    have hx0 : 0 ≤ x := by
      by_contra hlt; push Not at hlt
      unfold rearrPdf at hx; rw [if_pos hlt] at hx; linarith [hv.1]
    refine ⟨hx0, ?_⟩
    by_contra hgt; push Not at hgt
    unfold rearrPdf at hx; rw [if_neg (not_lt.mpr hx0)] at hx
    have hsub : {u : ℝ | u ∈ Ioo 0 (supPdf f) ∧ x < superlevelLen f u} ⊆ Ioo 0 v := fun u hu => by
      refine ⟨hu.1.1, ?_⟩
      by_contra hge; push Not at hge
      have := hant hv hu.1 hge
      linarith [hu.2]
    have hle : volume.real {u : ℝ | u ∈ Ioo 0 (supPdf f) ∧ x < superlevelLen f u} ≤ v := by
      have hm := ENNReal.toReal_mono (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (measure_mono hsub)
      rw [Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hv.1.le] at hm
      simpa [Measure.real] using hm
    linarith

private lemma rearrPdf_antitoneOn {f : Density 1} : AntitoneOn (rearrPdf f) (Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  unfold rearrPdf; rw [if_neg (not_lt.mpr hy), if_neg (not_lt.mpr hx)]
  have hfin : volume {u : ℝ | u ∈ Ioo 0 (supPdf f) ∧ x < superlevelLen f u} ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      (measure_mono (show {u : ℝ | u ∈ Ioo 0 (supPdf f) ∧ x < superlevelLen f u} ⊆ Ioo 0 (supPdf f) from fun _ h => h.1))
  exact ENNReal.toReal_mono hfin (measure_mono fun u hu => ⟨hu.1, lt_of_le_of_lt hxy hu.2⟩)

private lemma rearrPdf_nonneg (f : Density 1) (x : ℝ) : 0 ≤ rearrPdf f x := by
  unfold rearrPdf; split_ifs; exact le_rfl; exact ENNReal.toReal_nonneg

private lemma rearrPdf_le_supPdf {f : Density 1} (hf : LogConcaveLineDensity f) (x : ℝ) :
    rearrPdf f x ≤ supPdf f := by
  unfold rearrPdf; split_ifs
  · exact (supPdf_pos hf).le
  · have hm := ENNReal.toReal_mono (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      (measure_mono (show {u : ℝ | u ∈ Ioo 0 (supPdf f) ∧ x < superlevelLen f u} ⊆ Ioo 0 (supPdf f) from fun _ h => h.1))
    rw [Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (supPdf_pos hf).le] at hm
    simpa [Measure.real] using hm

private lemma rearrPdf_measurable (f : Density 1) : Measurable (rearrPdf f) := by
  have heq : rearrPdf f = (Ici (0 : ℝ)).indicator (fun x => if 0 ≤ x then rearrPdf f x else rearrPdf f 0) := by
    funext x; by_cases hx : 0 ≤ x
    · simp [Set.indicator_of_mem (show x ∈ Ici (0 : ℝ) from hx), hx]
    · simp [Set.indicator_of_notMem (show x ∉ Ici (0 : ℝ) from hx), rearrPdf, lt_of_not_ge hx]
  rw [heq]
  have hant : Antitone (fun x => if 0 ≤ x then rearrPdf f x else rearrPdf f 0) := by
    intro s t hst; dsimp only; split_ifs with ht hs hs'
    · exact rearrPdf_antitoneOn hs ht hst
    · exact rearrPdf_antitoneOn self_mem_Ici ht (by linarith)
    · linarith
    · exact le_rfl
  exact hant.measurable.indicator measurableSet_Ici

/-- Layer-cake representation of `∫ x, Φ(f(x))` for functions `Φ(t) = ∫ v in (0, t), g(v)`:
equimeasurability of `f` and `f*` preserves integral, collision functional, and entropy! -/
private lemma layer_cake_integral_eq {f : Density 1} (hf : LogConcaveLineDensity f)
    (g : ℝ → ℝ) (hg_meas : Measurable g)
    (hg_int : IntegrableOn (fun v => |g v| * superlevelLen f v) (Ioo 0 (supPdf f)) volume) :
    (∫ x : ℝ, ∫ v in Ioo 0 (pdf1 f x), g v) = ∫ v in Ioo 0 (supPdf f), g v * superlevelLen f v := by
  set M := supPdf f
  have hM : 0 < M := supPdf_pos hf
  -- Use Fubini on `ℝ × Ioo 0 M`:
  set μM : Measure ℝ := volume.restrict (Ioo 0 M)
  have hprod_meas : MeasurableSet {p : ℝ × ℝ | p.2 < pdf1 f p.1} :=
    measurableSet_lt measurable_snd ((logConcave_measurable hf).comp measurable_fst)
  -- Check `Integrable` of `(x, v) ↦ if v < pdf1 f x then g v else 0` on `volume.prod μM`:
  have hint_prod : Integrable (fun p : ℝ × ℝ => if p.2 < pdf1 f p.1 then g p.2 else 0) (volume.prod μM) := by
    refine ⟨((hg_meas.comp measurable_snd).aestronglyMeasurable).indicator hprod_meas |>.congr
      (Eventually.of_forall fun p => by by_cases h : p.2 < pdf1 f p.1 <;> simp [h]), ?_⟩
    have hmeas_norm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal ‖if p.2 < pdf1 f p.1 then g p.2 else 0‖) := by
      have heq : (fun p : ℝ × ℝ => ENNReal.ofReal ‖if p.2 < pdf1 f p.1 then g p.2 else 0‖) =
          {p : ℝ × ℝ | p.2 < pdf1 f p.1}.indicator (fun p => ENNReal.ofReal ‖g p.2‖) := by
        funext p; by_cases h : p.2 < pdf1 f p.1 <;> simp [h]
      rw [heq]
      exact (ENNReal.measurable_ofReal.comp ((hg_meas.norm).comp measurable_snd)).indicator hprod_meas
    have hswap : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ‖if p.2 < pdf1 f p.1 then g p.2 else 0‖ ∂(volume.prod μM) =
        ∫⁻ v : ℝ, ∫⁻ x : ℝ, ENNReal.ofReal ‖if v < pdf1 f x then g v else 0‖ ∂volume ∂μM :=
      lintegral_prod_symm _ hmeas_norm.aemeasurable
    have heq_lint : ∫⁻ p : ℝ × ℝ, ‖if p.2 < pdf1 f p.1 then g p.2 else 0‖ₑ ∂(volume.prod μM) =
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ‖if p.2 < pdf1 f p.1 then g p.2 else 0‖ ∂(volume.prod μM) := by
      congr 1; funext p; exact (ofReal_norm_eq_enorm _).symm
    rw [HasFiniteIntegral, heq_lint, hswap]
    have hinner : ∀ v ∈ Ioo 0 M, (∫⁻ x : ℝ, ENNReal.ofReal ‖if v < pdf1 f x then g v else 0‖) =
        ENNReal.ofReal (|g v| * superlevelLen f v) := fun v hv => by
      have hset : (fun x : ℝ => ENNReal.ofReal ‖if v < pdf1 f x then g v else 0‖) =
          (superlevel f v).indicator (fun _ => ENNReal.ofReal |g v|) := by
        funext x; by_cases h : v < pdf1 f x
        · simp [Set.indicator_of_mem (show x ∈ superlevel f v from h), h, Real.norm_eq_abs]
        · simp [Set.indicator_of_notMem (show x ∉ superlevel f v from h), h]
      rw [hset, lintegral_indicator (superlevel_measurableSet hf hv), lintegral_const,
        Measure.restrict_apply_univ, ENNReal.ofReal_mul (abs_nonneg _)]
      congr 1; unfold superlevelLen Measure.real
      have hfin : volume (superlevel f v) ≠ ⊤ := by
        obtain ⟨_, _, _, _, _, hIcc, _, _⟩ := superlevel_interval_props hf hv
        exact ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono hIcc)
      exact (ENNReal.ofReal_toReal hfin).symm
    rw [setLIntegral_congr_fun measurableSet_Ioo hinner]
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall fun v =>
      mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)]
    exact ENNReal.ofReal_lt_top
  -- Now apply `integral_prod` and `integral_prod_symm`:
  have hlhs : ∫ p : ℝ × ℝ, (if p.2 < pdf1 f p.1 then g p.2 else 0) ∂(volume.prod μM) =
      ∫ x : ℝ, ∫ v in Ioo 0 (pdf1 f x), g v := by
    rw [MeasureTheory.integral_prod _ hint_prod]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hleM : pdf1 f x ≤ M := pdf1_le_supPdf hf x
    have hset : (fun v => (Ioo 0 M).indicator (fun v => if v < pdf1 f x then g v else 0) v) =
        (Ioo 0 (pdf1 f x)).indicator g := by
      funext v; by_cases hv0 : 0 < v
      · by_cases hvf : v < pdf1 f x
        · simp [Set.indicator_of_mem (show v ∈ Ioo 0 M from ⟨hv0, lt_of_lt_of_le hvf hleM⟩),
            Set.indicator_of_mem (show v ∈ Ioo 0 (pdf1 f x) from ⟨hv0, hvf⟩), hvf]
        · simp [Set.indicator_of_notMem (show v ∉ Ioo 0 (pdf1 f x) from fun h => hvf h.2), hvf]
      · simp [Set.indicator_of_notMem (show v ∉ Ioo 0 M from fun h => hv0 h.1),
          Set.indicator_of_notMem (show v ∉ Ioo 0 (pdf1 f x) from fun h => hv0 h.1)]
    dsimp only
    rw [← integral_indicator measurableSet_Ioo, hset, integral_indicator measurableSet_Ioo]
  have hrhs : ∫ p : ℝ × ℝ, (if p.2 < pdf1 f p.1 then g p.2 else 0) ∂(volume.prod μM) =
      ∫ v in Ioo 0 M, g v * superlevelLen f v := by
    rw [MeasureTheory.integral_prod_symm _ hint_prod]
    refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
    have hset : (fun x => if v < pdf1 f x then g v else 0) = (superlevel f v).indicator (fun _ => g v) := by
      funext x; by_cases h : v < pdf1 f x
      · simp [Set.indicator_of_mem (show x ∈ superlevel f v from h), h]
      · simp [Set.indicator_of_notMem (show x ∉ superlevel f v from h), h]
    rw [hset, integral_indicator (superlevel_measurableSet hf hv), setIntegral_const, smul_eq_mul, mul_comm]
    rfl
  rw [← hlhs, hrhs]

private lemma layer_cake_integral_rearr_eq {f : Density 1} (hf : LogConcaveLineDensity f)
    (g : ℝ → ℝ) (hg_meas : Measurable g)
    (hg_int : IntegrableOn (fun v => |g v| * superlevelLen f v) (Ioo 0 (supPdf f)) volume) :
    (∫ x : ℝ, ∫ v in Ioo 0 (rearrPdf f x), g v) = ∫ v in Ioo 0 (supPdf f), g v * superlevelLen f v := by
  set M := supPdf f
  set μM : Measure ℝ := volume.restrict (Ioo 0 M)
  have hprod_meas : MeasurableSet {p : ℝ × ℝ | p.2 < rearrPdf f p.1} :=
    measurableSet_lt measurable_snd ((rearrPdf_measurable f).comp measurable_fst)
  have hvol_eq : ∀ v ∈ Ioo 0 M, volume {x : ℝ | v < rearrPdf f x} = ENNReal.ofReal (superlevelLen f v) := fun v hv => by
    obtain ⟨h1, h2⟩ := rearrPdf_superlevel_sandwich hf hv
    have hm1 : volume (Ico (0 : ℝ) (superlevelLen f v)) ≤ volume {x : ℝ | v < rearrPdf f x} := measure_mono h1
    have hm2 : volume {x : ℝ | v < rearrPdf f x} ≤ volume (Icc (0 : ℝ) (superlevelLen f v)) := measure_mono h2
    rw [Real.volume_Ico, sub_zero] at hm1
    rw [Real.volume_Icc, sub_zero] at hm2
    exact le_antisymm hm2 hm1
  have hint_prod : Integrable (fun p : ℝ × ℝ => if p.2 < rearrPdf f p.1 then g p.2 else 0) (volume.prod μM) := by
    refine ⟨((hg_meas.comp measurable_snd).aestronglyMeasurable).indicator hprod_meas |>.congr
      (Eventually.of_forall fun p => by by_cases h : p.2 < rearrPdf f p.1 <;> simp [h]), ?_⟩
    have hmeas_norm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal ‖if p.2 < rearrPdf f p.1 then g p.2 else 0‖) := by
      have heq : (fun p : ℝ × ℝ => ENNReal.ofReal ‖if p.2 < rearrPdf f p.1 then g p.2 else 0‖) =
          {p : ℝ × ℝ | p.2 < rearrPdf f p.1}.indicator (fun p => ENNReal.ofReal ‖g p.2‖) := by
        funext p; by_cases h : p.2 < rearrPdf f p.1 <;> simp [h]
      rw [heq]
      exact (ENNReal.measurable_ofReal.comp ((hg_meas.norm).comp measurable_snd)).indicator hprod_meas
    have hswap : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ‖if p.2 < rearrPdf f p.1 then g p.2 else 0‖ ∂(volume.prod μM) =
        ∫⁻ v : ℝ, ∫⁻ x : ℝ, ENNReal.ofReal ‖if v < rearrPdf f x then g v else 0‖ ∂volume ∂μM :=
      lintegral_prod_symm _ hmeas_norm.aemeasurable
    have heq_lint : ∫⁻ p : ℝ × ℝ, ‖if p.2 < rearrPdf f p.1 then g p.2 else 0‖ₑ ∂(volume.prod μM) =
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ‖if p.2 < rearrPdf f p.1 then g p.2 else 0‖ ∂(volume.prod μM) := by
      congr 1; funext p; exact (ofReal_norm_eq_enorm _).symm
    rw [HasFiniteIntegral, heq_lint, hswap]
    have hinner : ∀ v ∈ Ioo 0 M, (∫⁻ x : ℝ, ENNReal.ofReal ‖if v < rearrPdf f x then g v else 0‖) =
        ENNReal.ofReal (|g v| * superlevelLen f v) := fun v hv => by
      have hset : (fun x : ℝ => ENNReal.ofReal ‖if v < rearrPdf f x then g v else 0‖) =
          {x : ℝ | v < rearrPdf f x}.indicator (fun _ => ENNReal.ofReal |g v|) := by
        funext x; by_cases h : v < rearrPdf f x
        · simp [Set.indicator_of_mem (show x ∈ {x : ℝ | v < rearrPdf f x} from h), h, Real.norm_eq_abs]
        · simp [Set.indicator_of_notMem (show x ∉ {x : ℝ | v < rearrPdf f x} from h), h]
      rw [hset, lintegral_indicator (measurableSet_lt measurable_const (rearrPdf_measurable f)),
        lintegral_const, Measure.restrict_apply_univ, hvol_eq v hv, ENNReal.ofReal_mul (abs_nonneg _)]
    rw [setLIntegral_congr_fun measurableSet_Ioo hinner]
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall fun v =>
      mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)]
    exact ENNReal.ofReal_lt_top
  have hlhs : ∫ p : ℝ × ℝ, (if p.2 < rearrPdf f p.1 then g p.2 else 0) ∂(volume.prod μM) =
      ∫ x : ℝ, ∫ v in Ioo 0 (rearrPdf f x), g v := by
    rw [MeasureTheory.integral_prod _ hint_prod]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hleM : rearrPdf f x ≤ M := rearrPdf_le_supPdf hf x
    have hset : (fun v => (Ioo 0 M).indicator (fun v => if v < rearrPdf f x then g v else 0) v) =
        (Ioo 0 (rearrPdf f x)).indicator g := by
      funext v; by_cases hv0 : 0 < v
      · by_cases hvf : v < rearrPdf f x
        · simp [Set.indicator_of_mem (show v ∈ Ioo 0 M from ⟨hv0, lt_of_lt_of_le hvf hleM⟩),
            Set.indicator_of_mem (show v ∈ Ioo 0 (rearrPdf f x) from ⟨hv0, hvf⟩), hvf]
        · simp [Set.indicator_of_notMem (show v ∉ Ioo 0 (rearrPdf f x) from fun h => hvf h.2), hvf]
      · simp [Set.indicator_of_notMem (show v ∉ Ioo 0 M from fun h => hv0 h.1),
          Set.indicator_of_notMem (show v ∉ Ioo 0 (rearrPdf f x) from fun h => hv0 h.1)]
    dsimp only
    rw [← integral_indicator measurableSet_Ioo, hset, integral_indicator measurableSet_Ioo]
  have hrhs : ∫ p : ℝ × ℝ, (if p.2 < rearrPdf f p.1 then g p.2 else 0) ∂(volume.prod μM) =
      ∫ v in Ioo 0 M, g v * superlevelLen f v := by
    rw [MeasureTheory.integral_prod_symm _ hint_prod]
    refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
    have hset : (fun x => if v < rearrPdf f x then g v else 0) =
        {x : ℝ | v < rearrPdf f x}.indicator (fun _ => g v) := by
      funext x; by_cases h : v < rearrPdf f x
      · simp [Set.indicator_of_mem (show x ∈ {x : ℝ | v < rearrPdf f x} from h), h]
      · simp [Set.indicator_of_notMem (show x ∉ {x : ℝ | v < rearrPdf f x} from h), h]
    rw [hset, integral_indicator (measurableSet_lt measurable_const (rearrPdf_measurable f)),
      setIntegral_const, smul_eq_mul, Measure.real, hvol_eq v hv,
      ENNReal.toReal_ofReal (superlevel_interval_props hf hv).2.2.2.2.2.2.2.le, mul_comm]
  rw [← hlhs, hrhs]

private lemma superlevelLen_integrable {f : Density 1} (hf : LogConcaveLineDensity f) :
    IntegrableOn (superlevelLen f) (Ioo 0 (supPdf f)) volume ∧
    ∫ v in Ioo 0 (supPdf f), superlevelLen f v = 1 := by
  set M := supPdf f
  set μM : Measure ℝ := volume.restrict (Ioo 0 M)
  have hprod_meas : MeasurableSet {p : ℝ × ℝ | p.2 < pdf1 f p.1} :=
    measurableSet_lt measurable_snd ((logConcave_measurable hf).comp measurable_fst)
  have htonelli : ∫⁻ v in Ioo 0 M, ENNReal.ofReal (superlevelLen f v) = ENNReal.ofReal 1 := by
    have h1 : ∫⁻ v in Ioo 0 M, ENNReal.ofReal (superlevelLen f v) =
        ∫⁻ v : ℝ, ∫⁻ x : ℝ, {p : ℝ × ℝ | p.2 < pdf1 f p.1}.indicator (fun _ => (1 : ℝ≥0∞)) (x, v) ∂volume ∂μM := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
      have hset : (fun x : ℝ => {p : ℝ × ℝ | p.2 < pdf1 f p.1}.indicator (fun _ => (1 : ℝ≥0∞)) (x, v)) =
          (superlevel f v).indicator (fun _ => (1 : ℝ≥0∞)) := by
        funext x; by_cases h : v < pdf1 f x
        · simp [Set.indicator_of_mem (show x ∈ superlevel f v from h),
            Set.indicator_of_mem (show (x, v) ∈ {p : ℝ × ℝ | p.2 < pdf1 f p.1} from h)]
        · simp [Set.indicator_of_notMem (show x ∉ superlevel f v from h),
            Set.indicator_of_notMem (show (x, v) ∉ {p : ℝ × ℝ | p.2 < pdf1 f p.1} from h)]
      rw [hset, lintegral_indicator (superlevel_measurableSet hf hv), lintegral_one,
        Measure.restrict_apply_univ]
      unfold superlevelLen Measure.real
      have hfin : volume (superlevel f v) ≠ ⊤ := by
        obtain ⟨_, _, _, _, _, hIcc, _, _⟩ := superlevel_interval_props hf hv
        exact ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono hIcc)
      exact ENNReal.ofReal_toReal hfin
    rw [h1, ← lintegral_prod_symm _ (measurable_const.indicator hprod_meas).aemeasurable,
      lintegral_prod _ (measurable_const.indicator hprod_meas).aemeasurable]
    have h2 : ∀ x : ℝ, (∫⁻ v : ℝ, {p : ℝ × ℝ | p.2 < pdf1 f p.1}.indicator (fun _ => (1 : ℝ≥0∞)) (x, v) ∂μM) =
        ENNReal.ofReal (pdf1 f x) := fun x => by
      have hset : (fun v : ℝ => (Ioo 0 M).indicator (fun v => {p : ℝ × ℝ | p.2 < pdf1 f p.1}.indicator (fun _ => (1 : ℝ≥0∞)) (x, v)) v) =
          (Ioo 0 (pdf1 f x)).indicator (fun _ => (1 : ℝ≥0∞)) := by
        funext v; by_cases hv0 : 0 < v
        · by_cases hvf : v < pdf1 f x
          · simp [Set.indicator_of_mem (show v ∈ Ioo 0 M from ⟨hv0, lt_of_lt_of_le hvf (pdf1_le_supPdf hf x)⟩),
              Set.indicator_of_mem (show v ∈ Ioo 0 (pdf1 f x) from ⟨hv0, hvf⟩),
              Set.indicator_of_mem (show (x, v) ∈ {p : ℝ × ℝ | p.2 < pdf1 f p.1} from hvf)]
          · simp [Set.indicator_of_notMem (show v ∉ Ioo 0 (pdf1 f x) from fun h => hvf h.2),
              Set.indicator_of_notMem (show (x, v) ∉ {p : ℝ × ℝ | p.2 < pdf1 f p.1} from hvf)]
        · simp [Set.indicator_of_notMem (show v ∉ Ioo 0 M from fun h => hv0 h.1),
            Set.indicator_of_notMem (show v ∉ Ioo 0 (pdf1 f x) from fun h => hv0 h.1)]
      rw [← lintegral_indicator measurableSet_Ioo, hset, lintegral_indicator measurableSet_Ioo,
        lintegral_one, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
    simp_rw [h2]
    rw [← ofReal_integral_eq_lintegral_ofReal (pdf1_integrable f) (Eventually.of_forall (pdf1_nonneg f)),
      pdf1_integral_one]
  have hmeas : AEStronglyMeasurable (superlevelLen f) μM := by
    have hmeas_fun : Measurable (fun v => if v ∈ Ioo 0 M then superlevelLen f v else 0) := by
      refine measurable_of_Ioi fun t => ?_
      by_cases ht : t < 0
      · have heq : (fun v => if v ∈ Ioo 0 M then superlevelLen f v else 0) ⁻¹' Ioi t = univ := by
          ext v; simp only [mem_preimage, mem_Ioi, mem_univ, iff_true]
          split_ifs with hv
          · exact lt_of_lt_of_le ht ENNReal.toReal_nonneg
          · exact ht
        rw [heq]; exact MeasurableSet.univ
      · push Not at ht
        set S := {v : ℝ | v ∈ Ioo 0 M ∧ t < superlevelLen f v}
        have heq : (fun v => if v ∈ Ioo 0 M then superlevelLen f v else 0) ⁻¹' Ioi t = S := by
          ext v; simp only [mem_preimage, mem_Ioi, S, mem_setOf_eq]
          by_cases hv : v ∈ Ioo 0 M
          · simp [hv]
          · simp [hv, not_lt.mpr ht]
        rw [heq]
        by_cases hne : S.Nonempty
        · set s := sSup S
          have hbdd : BddAbove S := ⟨M, fun v hv => hv.1.2.le⟩
          have hant := superlevelLen_antitone hf
          have h1 : Ioo 0 s ⊆ S := fun v hv => by
            obtain ⟨w, hw, hvw⟩ := exists_lt_of_lt_csSup hne hv.2
            have hvM : v ∈ Ioo 0 M := ⟨hv.1, lt_trans hvw hw.1.2⟩
            exact ⟨hvM, lt_of_lt_of_le hw.2 (hant hvM hw.1 hvw.le)⟩
          have h2 : S ⊆ Ioc 0 s := fun v hv => ⟨hv.1.1, le_csSup hbdd hv⟩
          have hS_eq : S = Ioo 0 s ∪ (S ∩ {s}) := by
            ext v; constructor
            · intro hv; rcases eq_or_lt_of_le (h2 hv).2 with rfl | hlt
              · exact Or.inr ⟨hv, rfl⟩
              · exact Or.inl ⟨hv.1.1, hlt⟩
            · rintro (h | ⟨h, _⟩); exact h1 h; exact h
          rw [hS_eq]
          exact measurableSet_Ioo.union (((Set.toFinite {s}).subset inter_subset_right).measurableSet)
        · rw [not_nonempty_iff_eq_empty.mp hne]; exact MeasurableSet.empty
    exact hmeas_fun.aestronglyMeasurable.congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv; simp [hv])
  have hint : IntegrableOn (superlevelLen f) (Ioo 0 M) volume := by
    refine ⟨hmeas, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun v => ‖superlevelLen f v‖ₑ) = fun v => ENNReal.ofReal (superlevelLen f v) := by
      funext v; rw [← ofReal_norm, Real.norm_of_nonneg (show 0 ≤ superlevelLen f v from ENNReal.toReal_nonneg)]
    rw [heq, htonelli]; exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hreal := ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
  rw [htonelli] at hreal
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => ENNReal.toReal_nonneg) zero_le_one).mp hreal

/-- The decreasing rearrangement of a log-concave density `f` as a `Density 1`. -/
noncomputable def rearrangementDensity (f : Density 1) (hf : LogConcaveLineDensity f) : Density 1 where
  pdf x := rearrPdf f (x 0)
  nonneg x := rearrPdf_nonneg f (x 0)
  integrable := by
    have h1 : Integrable (rearrPdf f) volume := by
      have hM : 0 < supPdf f := supPdf_pos hf
      have hlen := (superlevelLen_integrable hf).1
      -- `∫⁻ x, ofReal (rearrPdf f x) = ∫⁻ v in Ioo 0 M, ofReal (λ v) = 1 < ∞`:
      refine ⟨(rearrPdf_measurable f).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      set M := supPdf f
      set μM : Measure ℝ := volume.restrict (Ioo 0 M)
      have hprod_meas : MeasurableSet {p : ℝ × ℝ | p.2 < rearrPdf f p.1} :=
        measurableSet_lt measurable_snd ((rearrPdf_measurable f).comp measurable_fst)
      have heq_l : (∫⁻ x : ℝ, ‖rearrPdf f x‖ₑ) =
          ∫⁻ x : ℝ, ∫⁻ v : ℝ, {p : ℝ × ℝ | p.2 < rearrPdf f p.1}.indicator (fun _ => (1 : ℝ≥0∞)) (x, v) ∂μM := by
        congr 1; funext x
        rw [← ofReal_norm, Real.norm_of_nonneg (rearrPdf_nonneg f x)]
        have hset : (fun v : ℝ => (Ioo 0 M).indicator (fun v => {p : ℝ × ℝ | p.2 < rearrPdf f p.1}.indicator (fun _ => (1 : ℝ≥0∞)) (x, v)) v) =
            (Ioo 0 (rearrPdf f x)).indicator (fun _ => (1 : ℝ≥0∞)) := by
          funext v; by_cases hv0 : 0 < v
          · by_cases hvf : v < rearrPdf f x
            · simp [Set.indicator_of_mem (show v ∈ Ioo 0 M from ⟨hv0, lt_of_lt_of_le hvf (rearrPdf_le_supPdf hf x)⟩),
                Set.indicator_of_mem (show v ∈ Ioo 0 (rearrPdf f x) from ⟨hv0, hvf⟩),
                Set.indicator_of_mem (show (x, v) ∈ {p : ℝ × ℝ | p.2 < rearrPdf f p.1} from hvf)]
            · simp [Set.indicator_of_notMem (show v ∉ Ioo 0 (rearrPdf f x) from fun h => hvf h.2),
                Set.indicator_of_notMem (show (x, v) ∉ {p : ℝ × ℝ | p.2 < rearrPdf f p.1} from hvf)]
          · simp [Set.indicator_of_notMem (show v ∉ Ioo 0 M from fun h => hv0 h.1),
              Set.indicator_of_notMem (show v ∉ Ioo 0 (rearrPdf f x) from fun h => hv0 h.1)]
        rw [← lintegral_indicator measurableSet_Ioo, hset, lintegral_indicator measurableSet_Ioo,
          lintegral_one, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
      rw [heq_l, ← lintegral_prod _ (measurable_const.indicator hprod_meas).aemeasurable,
        lintegral_prod_symm _ (measurable_const.indicator hprod_meas).aemeasurable]
      have hinner : ∀ v ∈ Ioo 0 M, (∫⁻ x : ℝ, {p : ℝ × ℝ | p.2 < rearrPdf f p.1}.indicator (fun _ => (1 : ℝ≥0∞)) (x, v)) =
          ENNReal.ofReal (superlevelLen f v) := fun v hv => by
        have hset : (fun x : ℝ => {p : ℝ × ℝ | p.2 < rearrPdf f p.1}.indicator (fun _ => (1 : ℝ≥0∞)) (x, v)) =
            {x : ℝ | v < rearrPdf f x}.indicator (fun _ => (1 : ℝ≥0∞)) := by
          funext x; by_cases h : v < rearrPdf f x
          · simp [Set.indicator_of_mem (show (x, v) ∈ {p : ℝ × ℝ | p.2 < rearrPdf f p.1} from h),
              Set.indicator_of_mem (show x ∈ {x : ℝ | v < rearrPdf f x} from h)]
          · simp [Set.indicator_of_notMem (show (x, v) ∉ {p : ℝ × ℝ | p.2 < rearrPdf f p.1} from h),
              Set.indicator_of_notMem (show x ∉ {x : ℝ | v < rearrPdf f x} from h)]
        rw [hset, lintegral_indicator (measurableSet_lt measurable_const (rearrPdf_measurable f)),
          lintegral_one, Measure.restrict_apply_univ]
        obtain ⟨h1, h2⟩ := rearrPdf_superlevel_sandwich hf hv
        have hm1 : volume (Ico (0 : ℝ) (superlevelLen f v)) ≤ volume {x : ℝ | v < rearrPdf f x} := measure_mono h1
        have hm2 : volume {x : ℝ | v < rearrPdf f x} ≤ volume (Icc (0 : ℝ) (superlevelLen f v)) := measure_mono h2
        rw [Real.volume_Ico, sub_zero] at hm1
        rw [Real.volume_Icc, sub_zero] at hm2
        exact le_antisymm hm2 hm1
      rw [setLIntegral_congr_fun measurableSet_Ioo hinner,
        ← ofReal_integral_eq_lintegral_ofReal hlen (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
      exact ENNReal.ofReal_lt_top
    exact (Bridge.integrable_fin1_iff (rearrPdf f)).mpr h1
  integral_one := by
    rw [Bridge.integral_fin1_eq (rearrPdf f)]
    have h1 := layer_cake_integral_rearr_eq hf (fun _ => (1 : ℝ)) measurable_const (by
      simpa using (superlevelLen_integrable hf).1)
    have hlhs : (∫ x : ℝ, ∫ _v in Ioo 0 (rearrPdf f x), (1 : ℝ)) = ∫ x : ℝ, rearrPdf f x := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal (rearrPdf_nonneg f x)]
    rw [← hlhs, h1]
    simpa using (superlevelLen_integrable hf).2

lemma pdf1_rearrangementDensity (f : Density 1) (hf : LogConcaveLineDensity f) (x : ℝ) :
    pdf1 (rearrangementDensity f hf) x = rearrPdf f x := rfl

set_option maxHeartbeats 800000 in
/-- **Lemma 2(a), log-concavity:** `rearrangementDensity f hf` is log-concave. -/
theorem rearrangementDensity_logConcave {f : Density 1} (hf : LogConcaveLineDensity f) :
    LogConcaveLineDensity (rearrangementDensity f hf) := by
  set M := supPdf f
  have hM : 0 < M := supPdf_pos hf
  -- `φ(τ) = superlevelLen f (M * exp (-τ))` is concave on `(0, ∞)`:
  set φ : ℝ → ℝ := fun τ => superlevelLen f (M * Real.exp (-τ))
  have hφ_conc : ∀ τ₀ τ₁ θ : ℝ, 0 < τ₀ → 0 < τ₁ → 0 ≤ θ → θ ≤ 1 →
      (1 - θ) * φ τ₀ + θ * φ τ₁ ≤ φ ((1 - θ) * τ₀ + θ * τ₁) := by
    intro τ₀ τ₁ θ hτ₀ hτ₁ hθ0 hθ1
    set v₀ := M * Real.exp (-τ₀)
    set v₁ := M * Real.exp (-τ₁)
    set vθ := M * Real.exp (-((1 - θ) * τ₀ + θ * τ₁))
    have hv₀ : v₀ ∈ Ioo 0 M := ⟨mul_pos hM (Real.exp_pos _), by
      have : Real.exp (-τ₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      nlinarith⟩
    have hv₁ : v₁ ∈ Ioo 0 M := ⟨mul_pos hM (Real.exp_pos _), by
      have : Real.exp (-τ₁) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      nlinarith⟩
    have hτθ : 0 < (1 - θ) * τ₀ + θ * τ₁ := by
      rcases eq_or_lt_of_le hθ0 with rfl | hpos
      · simpa using hτ₀
      · nlinarith
    have hvθ : vθ ∈ Ioo 0 M := ⟨mul_pos hM (Real.exp_pos _), by
      have : Real.exp (-((1 - θ) * τ₀ + θ * τ₁)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      nlinarith⟩
    obtain ⟨_, _, _, hlt0, hIoo0, _, hlen0, _⟩ := superlevel_interval_props hf hv₀
    obtain ⟨_, _, _, hlt1, hIoo1, _, hlen1, _⟩ := superlevel_interval_props hf hv₁
    obtain ⟨_, _, _, _, _, hIccθ, hlenθ, _⟩ := superlevel_interval_props hf hvθ
    set a₀ := sInf (superlevel f v₀); set b₀ := sSup (superlevel f v₀)
    set a₁ := sInf (superlevel f v₁); set b₁ := sSup (superlevel f v₁)
    -- Show `Ioo ((1 - θ) * a₀ + θ * a₁) ((1 - θ) * b₀ + θ * b₁) ⊆ superlevel f vθ`:
    have hsub : Ioo ((1 - θ) * a₀ + θ * a₁) ((1 - θ) * b₀ + θ * b₁) ⊆ superlevel f vθ := by
      intro z hz
      set L := (1 - θ) * (b₀ - a₀) + θ * (b₁ - a₁)
      have hL : 0 < L := by
        rcases eq_or_lt_of_le hθ0 with rfl | hpos
        · simp [L]; linarith
        · nlinarith
      set s := (z - ((1 - θ) * a₀ + θ * a₁)) / L
      have hs0 : 0 < s := div_pos (by linarith [hz.1]) hL
      have hs1 : s < 1 := (div_lt_one hL).mpr (by dsimp only [L]; linarith [hz.2])
      set y₀ := a₀ + s * (b₀ - a₀)
      set y₁ := a₁ + s * (b₁ - a₁)
      have hy₀ : y₀ ∈ superlevel f v₀ := hIoo0 ⟨by nlinarith, by nlinarith⟩
      have hy₁ : y₁ ∈ superlevel f v₁ := hIoo1 ⟨by nlinarith, by nlinarith⟩
      have hz_eq : z = (1 - θ) * y₀ + θ * y₁ := by
        dsimp only [y₀, y₁, s]
        have hL_ne : L ≠ 0 := hL.ne'
        have hnum : (1 - θ) * (a₀ + (z - ((1 - θ) * a₀ + θ * a₁)) / L * (b₀ - a₀)) +
            θ * (a₁ + (z - ((1 - θ) * a₀ + θ * a₁)) / L * (b₁ - a₁)) =
            ((1 - θ) * a₀ + θ * a₁) + (z - ((1 - θ) * a₀ + θ * a₁)) / L * ((1 - θ) * (b₀ - a₀) + θ * (b₁ - a₁)) := by ring
        rw [hnum]; change z = ((1 - θ) * a₀ + θ * a₁) + (z - ((1 - θ) * a₀ + θ * a₁)) / L * L
        rw [div_mul_cancel₀ _ hL_ne]; ring
      change vθ < pdf1 f z
      rw [hz_eq]
      have hconc := logConcave_rpow_ge hf (lt_trans hv₀.1 hy₀) (lt_trans hv₁.1 hy₁) hθ0 hθ1
      have hvθ_eq : vθ = v₀ ^ (1 - θ) * v₁ ^ θ := by
        dsimp only [vθ, v₀, v₁]
        rw [Real.mul_rpow hM.le (Real.exp_pos _).le, Real.mul_rpow hM.le (Real.exp_pos _).le,
          ← Real.exp_mul, ← Real.exp_mul]
        calc M * Real.exp (-((1 - θ) * τ₀ + θ * τ₁))
            = (M ^ (1 - θ) * M ^ θ) * (Real.exp (-τ₀ * (1 - θ)) * Real.exp (-τ₁ * θ)) := by
              rw [← Real.rpow_add hM, sub_add_cancel, Real.rpow_one, ← Real.exp_add]; congr 2; ring
          _ = _ := by ring
      have hlt : v₀ ^ (1 - θ) * v₁ ^ θ < pdf1 f y₀ ^ (1 - θ) * pdf1 f y₁ ^ θ := by
        rcases eq_or_lt_of_le hθ0 with rfl | hpos
        · simpa using (show v₀ < pdf1 f y₀ from hy₀)
        · rcases eq_or_lt_of_le (show 0 ≤ 1 - θ by linarith) with h1 | h1pos
          · have hθ_eq : θ = 1 := by linarith
            subst hθ_eq; simpa using (show v₁ < pdf1 f y₁ from hy₁)
          · exact mul_lt_mul'' (Real.rpow_lt_rpow hv₀.1.le hy₀ h1pos)
              (Real.rpow_lt_rpow hv₁.1.le hy₁ hpos)
              (Real.rpow_pos_of_pos hv₀.1 _).le (Real.rpow_pos_of_pos hv₁.1 _).le
      exact lt_of_lt_of_le (hvθ_eq ▸ hlt) hconc
    have hvol : volume (Ioo ((1 - θ) * a₀ + θ * a₁) ((1 - θ) * b₀ + θ * b₁)) ≤ volume (superlevel f vθ) :=
      measure_mono hsub
    have hfin : volume (superlevel f vθ) ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono hIccθ)
    have hle := ENNReal.toReal_mono hfin hvol
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by nlinarith)] at hle
    change (1 - θ) * superlevelLen f v₀ + θ * superlevelLen f v₁ ≤ superlevelLen f vθ
    rw [hlen0, hlen1]
    unfold superlevelLen Measure.real
    linarith
  -- Now prove log-concavity of `rearrPdf f`:
  refine logConcave_of_rpow fun x₀ x₁ θ hf0_pos hf1_pos hθ0 hθ1 => ?_
  simp only [pdf1_rearrangementDensity] at hf0_pos hf1_pos ⊢
  have hx0_nn : 0 ≤ x₀ := by
    by_contra hlt; push Not at hlt; unfold rearrPdf at hf0_pos; rw [if_pos hlt] at hf0_pos; linarith
  have hx1_nn : 0 ≤ x₁ := by
    by_contra hlt; push Not at hlt; unfold rearrPdf at hf1_pos; rw [if_pos hlt] at hf1_pos; linarith
  -- For any `v₀ ∈ (0, f*(x₀))` and `v₁ ∈ (0, f*(x₁))`, show `v₀^(1-θ) * v₁^θ ≤ f*((1-θ)x₀ + θx₁)`:
  have hbound : ∀ v₀ v₁ : ℝ, 0 < v₀ → v₀ < rearrPdf f x₀ → 0 < v₁ → v₁ < rearrPdf f x₁ →
      v₀ ^ (1 - θ) * v₁ ^ θ ≤ rearrPdf f ((1 - θ) * x₀ + θ * x₁) := by
      intro v₀ v₁ hv0_pos hv0_lt hv1_pos hv1_lt
      -- `v_i < f*(x_i)` implies `∃ u_i ∈ (v_i, M), x_i < λ(u_i)`:
      have hex : ∀ (x v : ℝ), 0 ≤ x → 0 < v → v < rearrPdf f x →
          ∃ u ∈ Ioo v M, x < superlevelLen f u := fun x v hx hv hlt => by
        by_contra hall; push Not at hall
        have hsub : {u : ℝ | u ∈ Ioo 0 M ∧ x < superlevelLen f u} ⊆ Ioo 0 v := fun u hu => by
          refine ⟨hu.1.1, ?_⟩
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hgt
          · obtain ⟨w, hw, hxw⟩ := superlevelLen_right_open hf hu.1 hu.2
            exact not_lt.mpr (hall w hw) hxw
          · exact not_lt.mpr (hall u ⟨hgt, hu.1.2⟩) hu.2
        have hm := ENNReal.toReal_mono (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (measure_mono hsub)
        rw [Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hv.le] at hm
        unfold rearrPdf at hlt; rw [if_neg (not_lt.mpr hx)] at hlt
        exact not_lt.mpr hm hlt
      obtain ⟨u₀, hu₀, hxu0⟩ := hex x₀ v₀ hx0_nn hv0_pos hv0_lt
      obtain ⟨u₁, hu₁, hxu1⟩ := hex x₁ v₁ hx1_nn hv1_pos hv1_lt
      set τ₀ := -Real.log (u₀ / M)
      set τ₁ := -Real.log (u₁ / M)
      have hu0_pos : 0 < u₀ := lt_trans hv0_pos hu₀.1
      have hu1_pos : 0 < u₁ := lt_trans hv1_pos hu₁.1
      have hτ0 : 0 < τ₀ := by
        dsimp only [τ₀]; have := Real.log_neg (div_pos hu0_pos hM) ((div_lt_one hM).mpr hu₀.2); linarith
      have hτ1 : 0 < τ₁ := by
        dsimp only [τ₁]; have := Real.log_neg (div_pos hu1_pos hM) ((div_lt_one hM).mpr hu₁.2); linarith
      have hu0_eq : M * Real.exp (-τ₀) = u₀ := by
        dsimp only [τ₀]; rw [neg_neg, Real.exp_log (div_pos hu0_pos hM)]; field_simp [hM.ne']
      have hu1_eq : M * Real.exp (-τ₁) = u₁ := by
        dsimp only [τ₁]; rw [neg_neg, Real.exp_log (div_pos hu1_pos hM)]; field_simp [hM.ne']
      set uθ := M * Real.exp (-((1 - θ) * τ₀ + θ * τ₁))
      have huθ_eq : uθ = u₀ ^ (1 - θ) * u₁ ^ θ := by
        dsimp only [uθ]
        calc M * Real.exp (-((1 - θ) * τ₀ + θ * τ₁))
            = (M * Real.exp (-τ₀)) ^ (1 - θ) * (M * Real.exp (-τ₁)) ^ θ := by
              rw [Real.mul_rpow hM.le (Real.exp_pos _).le, Real.mul_rpow hM.le (Real.exp_pos _).le,
                ← Real.exp_mul, ← Real.exp_mul]
              calc M * Real.exp (-((1 - θ) * τ₀ + θ * τ₁))
                  = (M ^ (1 - θ) * M ^ θ) * (Real.exp (-τ₀ * (1 - θ)) * Real.exp (-τ₁ * θ)) := by
                    rw [← Real.rpow_add hM, sub_add_cancel, Real.rpow_one, ← Real.exp_add]; congr 2; ring
                _ = _ := by ring
          _ = u₀ ^ (1 - θ) * u₁ ^ θ := by rw [hu0_eq, hu1_eq]
      have hstrict : (1 - θ) * x₀ + θ * x₁ < superlevelLen f uθ := by
        have h1 : (1 - θ) * x₀ + θ * x₁ < (1 - θ) * φ τ₀ + θ * φ τ₁ := by
          dsimp only [φ]; rw [hu0_eq, hu1_eq]
          rcases eq_or_lt_of_le hθ0 with rfl | hpos
          · simpa using hxu0
          · rcases eq_or_lt_of_le (show 0 ≤ 1 - θ by linarith) with h1' | h1pos
            · have hθ_eq : θ = 1 := by linarith
              subst hθ_eq; simpa using hxu1
            · nlinarith
        exact lt_of_lt_of_le h1 (hφ_conc τ₀ τ₁ θ hτ0 hτ1 hθ0 hθ1)
      have huθ_mem : uθ ∈ Ioo 0 M := ⟨by rw [huθ_eq]; positivity, by
        dsimp only [uθ]
        have hτθ : 0 < (1 - θ) * τ₀ + θ * τ₁ := by
          rcases eq_or_lt_of_le hθ0 with rfl | hpos
          · simpa using hτ0
          · nlinarith
        have : Real.exp (-((1 - θ) * τ₀ + θ * τ₁)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        nlinarith⟩
      have hle_rearr : uθ ≤ rearrPdf f ((1 - θ) * x₀ + θ * x₁) := by
        have hmem : (1 - θ) * x₀ + θ * x₁ ∈ Ico (0 : ℝ) (superlevelLen f uθ) :=
          ⟨by nlinarith, hstrict⟩
        exact ((rearrPdf_superlevel_sandwich hf huθ_mem).1 hmem).le
      calc v₀ ^ (1 - θ) * v₁ ^ θ
          ≤ u₀ ^ (1 - θ) * u₁ ^ θ :=
            mul_le_mul (Real.rpow_le_rpow hv0_pos.le hu₀.1.le (by linarith))
              (Real.rpow_le_rpow hv1_pos.le hu₁.1.le hθ0)
              (Real.rpow_pos_of_pos hv1_pos _).le (Real.rpow_pos_of_pos hu0_pos _).le
        _ = uθ := huθ_eq.symm
        _ ≤ rearrPdf f ((1 - θ) * x₀ + θ * x₁) := hle_rearr
  -- Take `v₀ = (1 - 1/(n+2)) * f*(x₀) → f*(x₀)`, `v₁ = (1 - 1/(n+2)) * f*(x₁) → f*(x₁)`:
  have htend : Tendsto (fun n : ℕ =>
      ((1 - 1 / ((n : ℝ) + 2)) * rearrPdf f x₀) ^ (1 - θ) *
      ((1 - 1 / ((n : ℝ) + 2)) * rearrPdf f x₁) ^ θ)
      atTop (𝓝 (rearrPdf f x₀ ^ (1 - θ) * rearrPdf f x₁ ^ θ)) := by
    have hc : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2)
        exact h.congr (fun n => by simp [Nat.cast_add])
      simpa using tendsto_const_nhds.sub hinv
    have h0' : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) * rearrPdf f x₀) atTop (𝓝 (rearrPdf f x₀)) := by
      simpa using hc.mul_const (rearrPdf f x₀)
    have h1' : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) * rearrPdf f x₁) atTop (𝓝 (rearrPdf f x₁)) := by
      simpa using hc.mul_const (rearrPdf f x₁)
    exact (h0'.rpow_const (Or.inl hf0_pos.ne')).mul (h1'.rpow_const (Or.inl hf1_pos.ne'))
  refine le_of_tendsto htend (Eventually.of_forall fun n => ?_)
  have hfac_pos : 0 < 1 - 1 / ((n : ℝ) + 2) := by
    have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have hfac_lt : 1 - 1 / ((n : ℝ) + 2) < 1 := by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  exact hbound _ _ (mul_pos hfac_pos hf0_pos) (by nlinarith) (mul_pos hfac_pos hf1_pos) (by nlinarith)

/-- **Lemma 2(a), functional preservation:** `h(f*) = h(f)`, `T(f*) = T(f)`, `M(f*) = M(f)`. -/
theorem rearrangementDensity_preserves {f : Density 1} (hf : LogConcaveLineDensity f) :
    diffEntropy (rearrangementDensity f hf) = diffEntropy f ∧
    collisionFunc (rearrangementDensity f hf) = collisionFunc f ∧
    supPdf (rearrangementDensity f hf) = supPdf f := by
  set M := supPdf f
  have hM : 0 < M := supPdf_pos hf
  have hlen_int := (superlevelLen_integrable hf).1
  -- 1. `supPdf (rearrangementDensity f hf) = M`:
  have hsup : supPdf (rearrangementDensity f hf) = M := by
    unfold supPdf
    apply le_antisymm
    · refine csSup_le ?_ ?_
      · refine ⟨rearrPdf f 0, 0, ?_, rfl⟩
        have hhalf : M / 2 ∈ Ioo 0 M := ⟨by linarith, by linarith⟩
        have hlen_pos := (superlevel_interval_props hf hhalf).2.2.2.2.2.2.2
        have h0 : M / 2 < rearrPdf f 0 := (rearrPdf_superlevel_sandwich hf hhalf).1 ⟨le_rfl, hlen_pos⟩
        exact lt_trans (show (0 : ℝ) < M / 2 by linarith) h0
      · rintro _ ⟨x, _, rfl⟩; exact rearrPdf_le_supPdf hf x
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      set v := max (M / 2) (M - ε)
      have hv : v ∈ Ioo 0 M := ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), max_lt (by linarith) (by linarith)⟩
      have hlen_pos := (superlevel_interval_props hf hv).2.2.2.2.2.2.2
      have h0 : v < rearrPdf f 0 := (rearrPdf_superlevel_sandwich hf hv).1 ⟨le_rfl, hlen_pos⟩
      have hbdd : BddAbove (pdf1 (rearrangementDensity f hf) '' {x : ℝ | 0 < pdf1 (rearrangementDensity f hf) x}) :=
        ⟨M, by rintro _ ⟨x, _, rfl⟩; exact rearrPdf_le_supPdf hf x⟩
      have hle : rearrPdf f 0 ≤ sSup (pdf1 (rearrangementDensity f hf) '' {x : ℝ | 0 < pdf1 (rearrangementDensity f hf) x}) :=
        le_csSup hbdd ⟨0, lt_trans hv.1 h0, rfl⟩
      have hv_ge : M - ε ≤ v := le_max_right _ _
      linarith
  -- 2. `collisionFunc (rearrangementDensity f hf) = collisionFunc f`:
  have hT : collisionFunc (rearrangementDensity f hf) = collisionFunc f := by
    have hg_int : IntegrableOn (fun v => |2 * v| * superlevelLen f v) (Ioo 0 M) volume := by
      refine (hlen_int.const_mul (2 * M)).mono'
        ((((continuous_const.mul continuous_id).abs).aestronglyMeasurable).mul hlen_int.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (superlevelLen_nonneg f v)),
        abs_of_pos (by linarith [hv.1])]
      nlinarith [hv.2, superlevelLen_nonneg f v]
    have hsq : ∀ (t : ℝ), 0 ≤ t → (∫ v in Ioo 0 t, (2 * v : ℝ)) = t ^ 2 := fun t ht => by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht]
      have hd : ∀ v ∈ Set.uIcc 0 t, HasDerivAt (fun v => v ^ 2) (2 * v) v := fun v _ =>
        (hasDerivAt_pow 2 v).congr_deriv (by norm_num)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_const.mul continuous_id).intervalIntegrable _ _)]
      ring
    have hf1 := layer_cake_integral_eq hf (fun v => 2 * v) (continuous_const.mul continuous_id).measurable hg_int
    have hf2 := layer_cake_integral_rearr_eq hf (fun v => 2 * v) (continuous_const.mul continuous_id).measurable hg_int
    unfold collisionFunc
    congr 1
    calc ∫ x : ℝ, pdf1 (rearrangementDensity f hf) x ^ 2
        = ∫ x : ℝ, ∫ v in Ioo 0 (rearrPdf f x), (2 * v : ℝ) :=
          integral_congr_ae (Eventually.of_forall fun x => (hsq _ (rearrPdf_nonneg f x)).symm)
      _ = ∫ v in Ioo 0 M, (2 * v) * superlevelLen f v := hf2
      _ = ∫ x : ℝ, ∫ v in Ioo 0 (pdf1 f x), (2 * v : ℝ) := hf1.symm
      _ = ∫ x : ℝ, pdf1 f x ^ 2 :=
          integral_congr_ae (Eventually.of_forall fun x => hsq _ (pdf1_nonneg f x))
  -- 3. `diffEntropy (rearrangementDensity f hf) = diffEntropy f`:
  have hh : diffEntropy (rearrangementDensity f hf) = diffEntropy f := by
    have hg_meas : Measurable (fun v : ℝ => -(1 + Real.log v)) :=
      (measurable_const.add Real.measurable_log).neg
    -- Show `|-(1 + log v)| * λ(v)` is integrable on `(0, M)`:
    have hg_int : IntegrableOn (fun v : ℝ => |-(1 + Real.log v)| * superlevelLen f v) (Ioo 0 M) volume := by
      -- Bound `|-(1 + log v)| ≤ (1 + |log M|) + max (-log v) 0`:
      have hlog_neg_int : IntegrableOn (fun v : ℝ => max (-Real.log v) 0 * superlevelLen f v) (Ioo 0 M) volume := by
        refine ⟨((Real.measurable_log.neg.max measurable_const).aestronglyMeasurable).mul
          hlen_int.aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        set μM : Measure ℝ := volume.restrict (Ioo 0 M)
        have hprod_meas : MeasurableSet {p : ℝ × ℝ | p.2 < pdf1 f p.1} :=
          measurableSet_lt measurable_snd ((logConcave_measurable hf).comp measurable_fst)
        have hton : ∫⁻ v : ℝ, ENNReal.ofReal (max (-Real.log v) 0 * superlevelLen f v) ∂μM =
            ∫⁻ x : ℝ, ∫⁻ v in Ioo 0 (pdf1 f x), ENNReal.ofReal (max (-Real.log v) 0) := by
          have h1 : ∀ v ∈ Ioo 0 M, ENNReal.ofReal (max (-Real.log v) 0 * superlevelLen f v) =
              ∫⁻ x : ℝ, if v < pdf1 f x then ENNReal.ofReal (max (-Real.log v) 0) else 0 := fun v hv => by
            have hset : (fun x => if v < pdf1 f x then ENNReal.ofReal (max (-Real.log v) 0) else 0) =
                (superlevel f v).indicator (fun _ => ENNReal.ofReal (max (-Real.log v) 0)) := by
              funext x; by_cases h : v < pdf1 f x
              · simp [Set.indicator_of_mem (show x ∈ superlevel f v from h), h]
              · simp [Set.indicator_of_notMem (show x ∉ superlevel f v from h), h]
            rw [hset, lintegral_indicator (superlevel_measurableSet hf hv), lintegral_const,
              Measure.restrict_apply_univ, ENNReal.ofReal_mul (le_max_right _ _)]
            congr 1; unfold superlevelLen Measure.real
            have hfin : volume (superlevel f v) ≠ ⊤ := by
              obtain ⟨_, _, _, _, _, hIcc, _, _⟩ := superlevel_interval_props hf hv
              exact ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono hIcc)
            exact ENNReal.ofReal_toReal hfin
          rw [setLIntegral_congr_fun measurableSet_Ioo h1]
          have hmeas2 : Measurable (fun p : ℝ × ℝ => if p.2 < pdf1 f p.1 then ENNReal.ofReal (max (-Real.log p.2) 0) else 0) := by
            have heq : (fun p : ℝ × ℝ => if p.2 < pdf1 f p.1 then ENNReal.ofReal (max (-Real.log p.2) 0) else 0) =
                {p : ℝ × ℝ | p.2 < pdf1 f p.1}.indicator (fun p => ENNReal.ofReal (max (-Real.log p.2) 0)) := by
              funext p; by_cases h : p.2 < pdf1 f p.1 <;> simp [h]
            rw [heq]
            exact (ENNReal.measurable_ofReal.comp ((Real.measurable_log.neg.max measurable_const).comp measurable_snd)).indicator hprod_meas
          rw [← lintegral_prod_symm _ hmeas2.aemeasurable, lintegral_prod _ hmeas2.aemeasurable]
          congr 1; funext x
          have hset : (fun v => (Ioo 0 M).indicator (fun v => if v < pdf1 f x then ENNReal.ofReal (max (-Real.log v) 0) else 0) v) =
              (Ioo 0 (pdf1 f x)).indicator (fun v => ENNReal.ofReal (max (-Real.log v) 0)) := by
            funext v; by_cases hv0 : 0 < v
            · by_cases hvf : v < pdf1 f x
              · simp [Set.indicator_of_mem (show v ∈ Ioo 0 M from ⟨hv0, lt_of_lt_of_le hvf (pdf1_le_supPdf hf x)⟩),
                  Set.indicator_of_mem (show v ∈ Ioo 0 (pdf1 f x) from ⟨hv0, hvf⟩), hvf]
              · simp [Set.indicator_of_notMem (show v ∉ Ioo 0 (pdf1 f x) from fun h => hvf h.2), hvf]
            · simp [Set.indicator_of_notMem (show v ∉ Ioo 0 M from fun h => hv0 h.1),
                Set.indicator_of_notMem (show v ∉ Ioo 0 (pdf1 f x) from fun h => hv0 h.1)]
          rw [← lintegral_indicator measurableSet_Ioo, hset, lintegral_indicator measurableSet_Ioo]
        have heq_norm : (∫⁻ v : ℝ, ‖max (-Real.log v) 0 * superlevelLen f v‖ₑ ∂μM) =
            ∫⁻ v : ℝ, ENNReal.ofReal (max (-Real.log v) 0 * superlevelLen f v) ∂μM := by
          congr 1; funext v
          rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (superlevelLen_nonneg f v))]
        rw [heq_norm, hton]
        -- Bound inner integral for each `x`: `∫_0^{f x} max (-log v) 0 ≤ f x + |if f x ≤ 0 then 0 else -f x * log (f x)|`:
        have hdom_int : Integrable (fun x : ℝ => pdf1 f x + |if pdf1 f x ≤ 0 then 0 else -pdf1 f x * Real.log (pdf1 f x)|) volume :=
          (pdf1_integrable f).add (logConcave_entropy_integrable hf).abs
        have hle_dom : ∀ x : ℝ, (∫⁻ v in Ioo 0 (pdf1 f x), ENNReal.ofReal (max (-Real.log v) 0)) ≤
            ENNReal.ofReal (pdf1 f x + |if pdf1 f x ≤ 0 then 0 else -pdf1 f x * Real.log (pdf1 f x)|) := fun x => by
          set t := min (pdf1 f x) 1
          have ht0 : 0 ≤ t := le_min (pdf1_nonneg f x) zero_le_one
          have hsub : ∀ v ∈ Ioo 0 (pdf1 f x), ENNReal.ofReal (max (-Real.log v) 0) =
              (Ioo 0 t).indicator (fun v => ENNReal.ofReal (-Real.log v)) v := fun v hv => by
            by_cases hv1 : v < 1
            · have hvt : v ∈ Ioo 0 t := ⟨hv.1, lt_min hv.2 hv1⟩
              rw [Set.indicator_of_mem hvt, max_eq_left (by linarith [Real.log_neg hv.1 hv1])]
            · push Not at hv1
              have hnot : v ∉ Ioo 0 t := fun h => not_lt.mpr hv1 (lt_of_lt_of_le h.2 (min_le_right _ _))
              rw [Set.indicator_of_notMem hnot, max_eq_right (by linarith [Real.log_nonneg hv1]), ENNReal.ofReal_zero]
          rw [setLIntegral_congr_fun measurableSet_Ioo hsub, lintegral_indicator measurableSet_Ioo,
            Measure.restrict_restrict measurableSet_Ioo, inter_eq_self_of_subset_left (Ioo_subset_Ioo_right (min_le_left _ _))]
          have hint_t : IntegrableOn (fun v => -Real.log v) (Ioo 0 t) volume :=
            ((intervalIntegral.intervalIntegrable_log' (a := 0) (b := t)).neg).1.mono_set Ioo_subset_Ioc_self
          rw [← ofReal_integral_eq_lintegral_ofReal hint_t (by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
            have hv1 : v < 1 := lt_of_lt_of_le hv.2 (min_le_right _ _)
            change 0 ≤ -Real.log v
            linarith [Real.log_neg hv.1 hv1])]
          apply ENNReal.ofReal_le_ofReal
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht0,
            intervalIntegral.integral_neg, integral_log]
          simp only [zero_mul, sub_zero]
          rcases le_or_gt (pdf1 f x) 1 with hf1 | hf1
          · have ht_eq : t = pdf1 f x := min_eq_left hf1
            rw [ht_eq]
            by_cases h0 : pdf1 f x ≤ 0
            · have h0' : pdf1 f x = 0 := le_antisymm h0 (pdf1_nonneg f x); simp [h0']
            · rw [if_neg h0]
              have hnn : 0 ≤ -pdf1 f x * Real.log (pdf1 f x) := by
                have := Real.log_nonpos (pdf1_nonneg f x) hf1; nlinarith [not_le.mp h0]
              rw [abs_of_nonneg hnn]; linarith
          · have ht_eq : t = 1 := min_eq_right hf1.le
            rw [ht_eq, Real.log_one]; linarith [abs_nonneg (if pdf1 f x ≤ 0 then 0 else -pdf1 f x * Real.log (pdf1 f x))]
        calc (∫⁻ x : ℝ, ∫⁻ v in Ioo 0 (pdf1 f x), ENNReal.ofReal (max (-Real.log v) 0))
            ≤ ∫⁻ x : ℝ, ENNReal.ofReal (pdf1 f x + |if pdf1 f x ≤ 0 then 0 else -pdf1 f x * Real.log (pdf1 f x)|) :=
              lintegral_mono hle_dom
          _ = ENNReal.ofReal (∫ x : ℝ, (pdf1 f x + |if pdf1 f x ≤ 0 then 0 else -pdf1 f x * Real.log (pdf1 f x)|)) :=
              (ofReal_integral_eq_lintegral_ofReal hdom_int (Eventually.of_forall fun x =>
                add_nonneg (pdf1_nonneg f x) (abs_nonneg _))).symm
          _ < ⊤ := ENNReal.ofReal_lt_top
      refine ((hlen_int.const_mul (1 + |Real.log M|)).add hlog_neg_int).mono'
        (((continuous_abs.measurable.comp hg_meas).aestronglyMeasurable).mul hlen_int.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (superlevelLen_nonneg f v))]
      have hbd : |-(1 + Real.log v)| ≤ 1 + |Real.log M| + max (-Real.log v) 0 := by
        rw [abs_neg]
        rcases le_or_gt (Real.log v) 0 with hlv | hlv
        · have h1 : |1 + Real.log v| ≤ 1 + (-Real.log v) := by
            have := abs_add_le (1 : ℝ) (Real.log v); rw [abs_of_nonpos hlv, abs_one] at this; exact this
          linarith [le_max_left (-Real.log v) 0, abs_nonneg (Real.log M)]
        · have hle : Real.log v ≤ Real.log M := Real.log_le_log hv.1 hv.2.le
          rw [abs_of_pos (by linarith)]
          linarith [le_abs_self (Real.log M), le_max_right (-Real.log v) 0]
      dsimp only [Pi.add_apply]
      nlinarith [superlevelLen_nonneg f v]
    -- Pointwise FTC: `∫ v in Ioo 0 t, -(1 + log v) = if t ≤ 0 then 0 else -t * log t` for `t ≥ 0`:
    have hent_pt : ∀ (t : ℝ), 0 ≤ t →
        (∫ v in Ioo 0 t, -(1 + Real.log v)) = (if t ≤ 0 then 0 else -t * Real.log t) := fun t ht => by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
        intervalIntegral.integral_neg,
        intervalIntegral.integral_add intervalIntegrable_const intervalIntegral.intervalIntegrable_log',
        intervalIntegral.integral_const, integral_log]
      simp only [sub_zero, smul_eq_mul, mul_one, mul_zero]
      rcases eq_or_lt_of_le ht with rfl | hpos
      · simp
      · rw [if_neg (not_le.mpr hpos)]; ring
    have hf1 := layer_cake_integral_eq hf (fun v => -(1 + Real.log v)) hg_meas hg_int
    have hf2 := layer_cake_integral_rearr_eq hf (fun v => -(1 + Real.log v)) hg_meas hg_int
    rw [diffEntropy_eq_integral_pdf1, diffEntropy_eq_integral_pdf1]
    calc (∫ x : ℝ, if pdf1 (rearrangementDensity f hf) x ≤ 0 then 0
            else -pdf1 (rearrangementDensity f hf) x * Real.log (pdf1 (rearrangementDensity f hf) x))
        = ∫ x : ℝ, ∫ v in Ioo 0 (rearrPdf f x), -(1 + Real.log v) :=
          integral_congr_ae (Eventually.of_forall fun x => (hent_pt _ (rearrPdf_nonneg f x)).symm)
      _ = ∫ v in Ioo 0 M, -(1 + Real.log v) * superlevelLen f v := hf2
      _ = ∫ x : ℝ, ∫ v in Ioo 0 (pdf1 f x), -(1 + Real.log v) := hf1.symm
      _ = ∫ x : ℝ, if pdf1 f x ≤ 0 then 0 else -pdf1 f x * Real.log (pdf1 f x) :=
          integral_congr_ae (Eventually.of_forall fun x => hent_pt _ (pdf1_nonneg f x))
  exact ⟨hh, hT, hsup⟩

/-- **Lemma 2(b) & (c):** `G(f*) ≥ G(f)`, and if `G(f*) = G(f)` with `λ` strictly decreasing
on `(0, M)`, then `f` is a shift or reflection of `f*` almost everywhere. -/
theorem rearrangementDensity_gini_ge {f : Density 1} (hf : LogConcaveLineDensity f) :
    giniMean f ≤ giniMean (rearrangementDensity f hf) ∧
    (giniMean f = giniMean (rearrangementDensity f hf) →
      StrictAntiOn (superlevelLen f) (Ioo (0 : ℝ) (supPdf f)) →
      ∃ x₀ : ℝ, (∀ᵐ x, pdf1 f x = rearrPdf f (x - x₀)) ∨
        (∀ᵐ x, pdf1 f x = rearrPdf f (x₀ - x))) := by
  set M := supPdf f
  set f' := rearrangementDensity f hf
  have hf' : LogConcaveLineDensity f' := rearrangementDensity_logConcave hf
  set μM : Measure ℝ := volume.restrict (Ioo 0 M)
  -- Express `ofReal (giniMean g)` via Tonelli over `(v, w) ∈ (0, M)^2`:
  have hgini_layer : ∀ (g : Density 1) (hg : LogConcaveLineDensity g) (hM_eq : supPdf g = M),
      ENNReal.ofReal (giniMean g) =
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (∫ x in Ioo (sInf (superlevel g p.1)) (sSup (superlevel g p.1)),
          ∫ y in Ioo (sInf (superlevel g p.2)) (sSup (superlevel g p.2)), |x - y|) ∂(μM.prod μM) := by
    intro g hg hM_eq
    have hg_int : Integrable (fun q : ℝ × ℝ => |q.1 - q.2| * pdf1 g q.1 * pdf1 g q.2) (volume.prod volume) := by
      obtain ⟨_, _, _, h1, _⟩ := logConcave_basic_integrability hg
      have hdom : Integrable (fun q : ℝ × ℝ => (|q.1| * pdf1 g q.1) * pdf1 g q.2 +
          pdf1 g q.1 * (|q.2| * pdf1 g q.2)) (volume.prod volume) :=
        (h1.mul_prod (pdf1_integrable g)).add ((pdf1_integrable g).mul_prod h1)
      refine hdom.mono' ?_ (Eventually.of_forall fun q => ?_)
      · exact ((continuous_abs.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
          ((logConcave_measurable hg).comp measurable_fst).aestronglyMeasurable).mul
          ((logConcave_measurable hg).comp measurable_snd).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (pdf1_nonneg g _)) (pdf1_nonneg g _))]
        have htri : |q.1 - q.2| ≤ |q.1| + |q.2| := abs_sub q.1 q.2
        have hnn : 0 ≤ pdf1 g q.1 * pdf1 g q.2 := mul_nonneg (pdf1_nonneg g _) (pdf1_nonneg g _)
        nlinarith
    have hgini_eq : giniMean g = ∫ q : ℝ × ℝ, |q.1 - q.2| * pdf1 g q.1 * pdf1 g q.2 ∂(volume.prod volume) := by
      unfold giniMean; exact (MeasureTheory.integral_prod _ hg_int).symm
    rw [hgini_eq, ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall fun q =>
      mul_nonneg (mul_nonneg (abs_nonneg _) (pdf1_nonneg g _)) (pdf1_nonneg g _))]
    -- Rewrite `ofReal (|x - y| * g(x) * g(y))` as inner lintegral over `(v, w) ∈ (0, M)^2`:
    have hpt : ∀ q : ℝ × ℝ, ENNReal.ofReal (|q.1 - q.2| * pdf1 g q.1 * pdf1 g q.2) =
        ∫⁻ p : ℝ × ℝ, (if p.1 < pdf1 g q.1 ∧ p.2 < pdf1 g q.2 then ENNReal.ofReal |q.1 - q.2| else 0) ∂(μM.prod μM) := by
      intro q
      have hinner : ∀ v : ℝ, (∫⁻ w : ℝ, (if v < pdf1 g q.1 ∧ w < pdf1 g q.2 then ENNReal.ofReal |q.1 - q.2| else 0) ∂μM) =
          if v < pdf1 g q.1 then ENNReal.ofReal |q.1 - q.2| * ENNReal.ofReal (pdf1 g q.2) else 0 := fun v => by
        by_cases hv : v < pdf1 g q.1
        · simp only [hv, true_and]
          have hset : (fun w => (Ioo 0 M).indicator (fun w => if w < pdf1 g q.2 then ENNReal.ofReal |q.1 - q.2| else 0) w) =
              (Ioo 0 (pdf1 g q.2)).indicator (fun _ => ENNReal.ofReal |q.1 - q.2|) := by
            funext w; by_cases hw0 : 0 < w
            · by_cases hwg : w < pdf1 g q.2
              · simp [Set.indicator_of_mem (show w ∈ Ioo 0 M from ⟨hw0, hM_eq ▸ lt_of_lt_of_le hwg (pdf1_le_supPdf hg q.2)⟩),
                  Set.indicator_of_mem (show w ∈ Ioo 0 (pdf1 g q.2) from ⟨hw0, hwg⟩), hwg]
              · simp [Set.indicator_of_notMem (show w ∉ Ioo 0 (pdf1 g q.2) from fun h => hwg h.2), hwg]
            · simp [Set.indicator_of_notMem (show w ∉ Ioo 0 M from fun h => hw0 h.1),
                Set.indicator_of_notMem (show w ∉ Ioo 0 (pdf1 g q.2) from fun h => hw0 h.1)]
          rw [← lintegral_indicator measurableSet_Ioo, hset, lintegral_indicator measurableSet_Ioo,
            lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
          simp [hv]
        · simp [hv]
      have hmeas_p : Measurable (fun p : ℝ × ℝ =>
          if p.1 < pdf1 g q.1 ∧ p.2 < pdf1 g q.2 then ENNReal.ofReal |q.1 - q.2| else 0) := by
        have heq : (fun p : ℝ × ℝ => if p.1 < pdf1 g q.1 ∧ p.2 < pdf1 g q.2 then ENNReal.ofReal |q.1 - q.2| else 0) =
            ({p : ℝ × ℝ | p.1 < pdf1 g q.1} ∩ {p : ℝ × ℝ | p.2 < pdf1 g q.2}).indicator (fun _ => ENNReal.ofReal |q.1 - q.2|) := by
          funext p; by_cases h : p.1 < pdf1 g q.1 ∧ p.2 < pdf1 g q.2 <;> simp [h]
        rw [heq]
        exact measurable_const.indicator
          ((measurableSet_lt measurable_fst measurable_const).inter (measurableSet_lt measurable_snd measurable_const))
      rw [lintegral_prod _ hmeas_p.aemeasurable]
      simp_rw [hinner]
      have hset : (fun v => (Ioo 0 M).indicator (fun v => if v < pdf1 g q.1 then
            ENNReal.ofReal |q.1 - q.2| * ENNReal.ofReal (pdf1 g q.2) else 0) v) =
          (Ioo 0 (pdf1 g q.1)).indicator (fun _ => ENNReal.ofReal |q.1 - q.2| * ENNReal.ofReal (pdf1 g q.2)) := by
        funext v; by_cases hv0 : 0 < v
        · by_cases hvg : v < pdf1 g q.1
          · simp [Set.indicator_of_mem (show v ∈ Ioo 0 M from ⟨hv0, hM_eq ▸ lt_of_lt_of_le hvg (pdf1_le_supPdf hg q.1)⟩),
              Set.indicator_of_mem (show v ∈ Ioo 0 (pdf1 g q.1) from ⟨hv0, hvg⟩), hvg]
          · simp [Set.indicator_of_notMem (show v ∉ Ioo 0 (pdf1 g q.1) from fun h => hvg h.2), hvg]
        · simp [Set.indicator_of_notMem (show v ∉ Ioo 0 M from fun h => hv0 h.1),
            Set.indicator_of_notMem (show v ∉ Ioo 0 (pdf1 g q.1) from fun h => hv0 h.1)]
      rw [← lintegral_indicator measurableSet_Ioo, hset, lintegral_indicator measurableSet_Ioo,
        lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
        ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (pdf1_nonneg g _)),
        ENNReal.ofReal_mul (abs_nonneg _), mul_assoc, mul_assoc, mul_comm (ENNReal.ofReal (pdf1 g q.1))]
    simp_rw [hpt]
    have hmeas4 : Measurable (fun r : (ℝ × ℝ) × (ℝ × ℝ) =>
        if r.2.1 < pdf1 g r.1.1 ∧ r.2.2 < pdf1 g r.1.2 then ENNReal.ofReal |r.1.1 - r.1.2| else 0) := by
      have heq : (fun r : (ℝ × ℝ) × (ℝ × ℝ) =>
          if r.2.1 < pdf1 g r.1.1 ∧ r.2.2 < pdf1 g r.1.2 then ENNReal.ofReal |r.1.1 - r.1.2| else 0) =
          ({r : (ℝ × ℝ) × (ℝ × ℝ) | r.2.1 < pdf1 g r.1.1} ∩ {r : (ℝ × ℝ) × (ℝ × ℝ) | r.2.2 < pdf1 g r.1.2}).indicator
            (fun r => ENNReal.ofReal |r.1.1 - r.1.2|) := by
        funext r; by_cases h : r.2.1 < pdf1 g r.1.1 ∧ r.2.2 < pdf1 g r.1.2 <;> simp [h]
      rw [heq]
      exact (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
        ((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst)))).indicator
        ((measurableSet_lt (measurable_fst.comp measurable_snd) ((logConcave_measurable hg).comp (measurable_fst.comp measurable_fst))).inter
         (measurableSet_lt (measurable_snd.comp measurable_snd) ((logConcave_measurable hg).comp (measurable_snd.comp measurable_fst))))
    rw [← lintegral_prod _ hmeas4.aemeasurable, lintegral_prod_symm _ hmeas4.aemeasurable]
    refine lintegral_congr_ae ?_
    have h1 : ∀ᵐ p : ℝ × ℝ ∂(μM.prod μM), p.1 ∈ Ioo 0 M :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    have h2 : ∀ᵐ p : ℝ × ℝ ∂(μM.prod μM), p.2 ∈ Ioo 0 M :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [h1.and h2] with p ⟨hp1, hp2⟩
    have hp1' : p.1 ∈ Ioo 0 (supPdf g) := hM_eq.symm ▸ hp1
    have hp2' : p.2 ∈ Ioo 0 (supPdf g) := hM_eq.symm ▸ hp2
    obtain ⟨_, _, _, _, hIoo1, hIcc1, _, _⟩ := superlevel_interval_props hg hp1'
    obtain ⟨_, _, _, _, hIoo2, hIcc2, _, _⟩ := superlevel_interval_props hg hp2'
    set a₁ := sInf (superlevel g p.1); set b₁ := sSup (superlevel g p.1)
    set a₂ := sInf (superlevel g p.2); set b₂ := sSup (superlevel g p.2)
    have hae1 : (superlevel g p.1 : Set ℝ) =ᵐ[volume] Ioo a₁ b₁ := by
      have hdiff : (superlevel g p.1 \ Ioo a₁ b₁) ⊆ {a₁, b₁} := fun x hx => by
        have hcc := hIcc1 hx.1
        rcases eq_or_lt_of_le hcc.1 with rfl | h1; exact Or.inl rfl
        rcases eq_or_lt_of_le hcc.2 with rfl | h2; exact Or.inr rfl
        exact False.elim (hx.2 ⟨h1, h2⟩)
      exact ae_eq_set.mpr ⟨measure_mono_null hdiff ((Set.toFinite _).measure_zero volume),
        measure_mono_null (sdiff_eq_empty.mpr hIoo1).subset measure_empty⟩
    have hae2 : (superlevel g p.2 : Set ℝ) =ᵐ[volume] Ioo a₂ b₂ := by
      have hdiff : (superlevel g p.2 \ Ioo a₂ b₂) ⊆ {a₂, b₂} := fun x hx => by
        have hcc := hIcc2 hx.1
        rcases eq_or_lt_of_le hcc.1 with rfl | h1; exact Or.inl rfl
        rcases eq_or_lt_of_le hcc.2 with rfl | h2; exact Or.inr rfl
        exact False.elim (hx.2 ⟨h1, h2⟩)
      exact ae_eq_set.mpr ⟨measure_mono_null hdiff ((Set.toFinite _).measure_zero volume),
        measure_mono_null (sdiff_eq_empty.mpr hIoo2).subset measure_empty⟩
    have hprod_ae : (superlevel g p.1 ×ˢ superlevel g p.2 : Set (ℝ × ℝ)) =ᵐ[volume.prod volume] Ioo a₁ b₁ ×ˢ Ioo a₂ b₂ := by
      have h1_ae : ∀ᵐ x : ℝ, (x ∈ superlevel g p.1) ↔ (x ∈ Ioo a₁ b₁) := by
        filter_upwards [compl_mem_ae_iff.mpr (ae_eq_set.mp hae1).1, compl_mem_ae_iff.mpr (ae_eq_set.mp hae1).2] with x h1 h2
        exact ⟨fun hx => by by_contra hn; exact h1 ⟨hx, hn⟩, fun hx => by by_contra hn; exact h2 ⟨hx, hn⟩⟩
      have h2_ae : ∀ᵐ x : ℝ, (x ∈ superlevel g p.2) ↔ (x ∈ Ioo a₂ b₂) := by
        filter_upwards [compl_mem_ae_iff.mpr (ae_eq_set.mp hae2).1, compl_mem_ae_iff.mpr (ae_eq_set.mp hae2).2] with x h1 h2
        exact ⟨fun hx => by by_contra hn; exact h1 ⟨hx, hn⟩, fun hx => by by_contra hn; exact h2 ⟨hx, hn⟩⟩
      have h1' : ∀ᵐ q : ℝ × ℝ ∂(volume.prod volume), (q.1 ∈ superlevel g p.1) ↔ (q.1 ∈ Ioo a₁ b₁) :=
        Measure.quasiMeasurePreserving_fst.ae h1_ae
      have h2' : ∀ᵐ q : ℝ × ℝ ∂(volume.prod volume), (q.2 ∈ superlevel g p.2) ↔ (q.2 ∈ Ioo a₂ b₂) :=
        Measure.quasiMeasurePreserving_snd.ae h2_ae
      exact ae_eq_set.mpr ⟨by
        rw [← compl_mem_ae_iff]; filter_upwards [h1', h2'] with q hq1 hq2 hmem
        exact hmem.2 ⟨hq1.mp hmem.1.1, hq2.mp hmem.1.2⟩, by
        rw [← compl_mem_ae_iff]; filter_upwards [h1', h2'] with q hq1 hq2 hmem
        exact hmem.2 ⟨hq1.mpr hmem.1.1, hq2.mpr hmem.1.2⟩⟩
    have hset : (fun q : ℝ × ℝ => if p.1 < pdf1 g q.1 ∧ p.2 < pdf1 g q.2 then ENNReal.ofReal |q.1 - q.2| else 0) =
        (superlevel g p.1 ×ˢ superlevel g p.2).indicator (fun q => ENNReal.ofReal |q.1 - q.2|) := by
      funext q; by_cases h : p.1 < pdf1 g q.1 ∧ p.2 < pdf1 g q.2
      · simp [Set.indicator_of_mem (show q ∈ superlevel g p.1 ×ˢ superlevel g p.2 from h), h]
      · simp [Set.indicator_of_notMem (show q ∉ superlevel g p.1 ×ˢ superlevel g p.2 from h), h]
    rw [hset, lintegral_indicator ((superlevel_measurableSet hg hp1').prod (superlevel_measurableSet hg hp2')),
      setLIntegral_congr hprod_ae, ← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    have hint_box : IntegrableOn (fun q : ℝ × ℝ => |q.1 - q.2|) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) (volume.prod volume) := by
      have hcomp : IsCompact (Icc a₁ b₁ ×ˢ Icc a₂ b₂) := isCompact_Icc.prod isCompact_Icc
      exact ((continuous_abs.comp (continuous_fst.sub continuous_snd)).continuousOn.integrableOn_compact hcomp).mono_set
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    rw [lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
      ← ofReal_integral_eq_lintegral_ofReal hint_box (Eventually.of_forall fun _ => abs_nonneg _),
      ← Measure.prod_restrict]
    congr 1
    exact MeasureTheory.integral_prod _ (by rw [Measure.prod_restrict]; exact hint_box)
  -- Evaluate the `f'` endpoints: `sInf (superlevel f' v) = 0` and `sSup (superlevel f' v) = superlevelLen f v`!
  have hf'_ends : ∀ v ∈ Ioo 0 M,
      sInf (superlevel f' v) = 0 ∧ sSup (superlevel f' v) = superlevelLen f v := fun v hv => by
    obtain ⟨h1, h2⟩ := rearrPdf_superlevel_sandwich hf hv
    have hpos := (superlevel_interval_props hf hv).2.2.2.2.2.2.2
    have hne : (superlevel f' v).Nonempty := ⟨0, h1 ⟨le_rfl, hpos⟩⟩
    have hlo : sInf (superlevel f' v) = 0 :=
      le_antisymm (csInf_le ⟨0, fun x hx => (h2 hx).1⟩ (h1 ⟨le_rfl, hpos⟩))
        (le_csInf hne fun x hx => (h2 hx).1)
    have hhi : sSup (superlevel f' v) = superlevelLen f v := by
      apply le_antisymm
      · exact csSup_le hne fun x hx => (h2 hx).2
      · refine le_of_forall_pos_le_add fun ε hε => ?_
        set x := max 0 (superlevelLen f v - ε)
        have hx : x ∈ Ico 0 (superlevelLen f v) := ⟨le_max_left _ _, max_lt hpos (by linarith)⟩
        have hle : x ≤ sSup (superlevel f' v) := le_csSup ⟨superlevelLen f v, fun y hy => (h2 hy).2⟩ (h1 hx)
        linarith [le_max_right (0 : ℝ) (superlevelLen f v - ε)]
    exact ⟨hlo, hhi⟩
  -- Define the pointwise nonnegative gap `gap (v, w) ≥ 0`:
  set a : ℝ → ℝ := fun v => sInf (superlevel f v)
  set b : ℝ → ℝ := fun v => sSup (superlevel f v)
  set gap : ℝ × ℝ → ℝ := fun p =>
    (∫ x in Ioo (0 : ℝ) (superlevelLen f p.1), ∫ y in Ioo (0 : ℝ) (superlevelLen f p.2), |x - y|) -
    (∫ x in Ioo (a p.1) (b p.1), ∫ y in Ioo (a p.2) (b p.2), |x - y|)
  have hgap_formula : ∀ p : ℝ × ℝ, p.1 ∈ Ioo 0 M → p.2 ∈ Ioo 0 M →
      gap p = if p.1 ≤ p.2 then (b p.2 - a p.2) * (b p.1 - b p.2) * (a p.2 - a p.1)
        else (b p.1 - a p.1) * (b p.2 - b p.1) * (a p.1 - a p.2) := by
    intro p hp1 hp2
    obtain ⟨hne1, hbb1, hba1, hlt1, _, _, hlen1, _⟩ := superlevel_interval_props hf hp1
    obtain ⟨hne2, hbb2, hba2, hlt2, _, _, hlen2, _⟩ := superlevel_interval_props hf hp2
    -- Swap integral order when needed:
    have hswap : ∀ (u₁ v₁ u₂ v₂ : ℝ),
        (∫ x in Ioo u₁ v₁, ∫ y in Ioo u₂ v₂, |x - y|) = ∫ y in Ioo u₂ v₂, ∫ x in Ioo u₁ v₁, |x - y| := by
      intro u₁ v₁ u₂ v₂
      have hint_box : Integrable (fun q : ℝ × ℝ => |q.1 - q.2|)
          ((volume.restrict (Ioo u₁ v₁)).prod (volume.restrict (Ioo u₂ v₂))) := by
        rw [Measure.prod_restrict]
        exact ((continuous_abs.comp (continuous_fst.sub continuous_snd)).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
      rw [← MeasureTheory.integral_prod _ hint_box, MeasureTheory.integral_prod_symm _ hint_box]
    dsimp only [gap]
    split_ifs with h12
    · -- `p.1 ≤ p.2` ⇒ `superlevel f p.2 ⊆ superlevel f p.1` ⇒ `a p.1 ≤ a p.2 < b p.2 ≤ b p.1`
      have hsub : superlevel f p.2 ⊆ superlevel f p.1 := fun x hx => lt_of_le_of_lt h12 hx
      have ha12 : a p.1 ≤ a p.2 := csInf_le_csInf hbb1 hne2 hsub
      have hb21 : b p.2 ≤ b p.1 := csSup_le_csSup hba1 hne2 hsub
      rw [hswap 0 _ 0 _, hswap (a p.1) _ (a p.2) _, hlen1, hlen2]
      exact nested_interval_dist_gap ha12 hlt2.le hb21
    · push Not at h12
      have hsub : superlevel f p.1 ⊆ superlevel f p.2 := fun x hx => lt_of_le_of_lt h12.le hx
      have ha21 : a p.2 ≤ a p.1 := csInf_le_csInf hbb2 hne1 hsub
      have hb12 : b p.1 ≤ b p.2 := csSup_le_csSup hba2 hne1 hsub
      have habs_sym : ∀ (u₁ v₁ u₂ v₂ : ℝ),
          (∫ x in Ioo u₁ v₁, ∫ y in Ioo u₂ v₂, |x - y|) = ∫ x in Ioo u₁ v₁, ∫ y in Ioo u₂ v₂, |y - x| :=
        fun _ _ _ _ => setIntegral_congr_fun measurableSet_Ioo fun x _ =>
          setIntegral_congr_fun measurableSet_Ioo fun y _ => abs_sub_comm x y
      rw [habs_sym 0 _ 0 _, habs_sym (a p.1) _ (a p.2) _, hlen1, hlen2]
      exact nested_interval_dist_gap ha21 hlt1.le hb12
  have hgap_nn : ∀ p : ℝ × ℝ, p.1 ∈ Ioo 0 M → p.2 ∈ Ioo 0 M → 0 ≤ gap p := fun p hp1 hp2 => by
    rw [hgap_formula p hp1 hp2]
    obtain ⟨hne1, hbb1, hba1, hlt1, _, _, _, _⟩ := superlevel_interval_props hf hp1
    obtain ⟨hne2, hbb2, hba2, hlt2, _, _, _, _⟩ := superlevel_interval_props hf hp2
    split_ifs with h12
    · have hsub : superlevel f p.2 ⊆ superlevel f p.1 := fun x hx => lt_of_le_of_lt h12 hx
      have ha12 : a p.1 ≤ a p.2 := csInf_le_csInf hbb1 hne2 hsub
      have hb21 : b p.2 ≤ b p.1 := csSup_le_csSup hba1 hne2 hsub
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hlt2.le) (sub_nonneg.mpr hb21)) (sub_nonneg.mpr ha12)
    · push Not at h12
      have hsub : superlevel f p.1 ⊆ superlevel f p.2 := fun x hx => lt_of_le_of_lt h12.le hx
      have ha21 : a p.2 ≤ a p.1 := csInf_le_csInf hbb2 hne1 hsub
      have hb12 : b p.1 ≤ b p.2 := csSup_le_csSup hba2 hne1 hsub
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hlt1.le) (sub_nonneg.mpr hb12)) (sub_nonneg.mpr ha21)
  have hM' : supPdf f' = M := (rearrangementDensity_preserves hf).2.2
  have hL_f := hgini_layer f hf rfl
  have hL_f' := hgini_layer f' hf' hM'
  -- Pointwise equality `ofReal (orig p) + ofReal (gap p) = ofReal (rearr p)` on `(0, M)^2`:
  have hadd_ae : ∀ᵐ p : ℝ × ℝ ∂(μM.prod μM),
      ENNReal.ofReal (∫ x in Ioo (a p.1) (b p.1), ∫ y in Ioo (a p.2) (b p.2), |x - y|) +
        ENNReal.ofReal (gap p) =
      ENNReal.ofReal (∫ x in Ioo (sInf (superlevel f' p.1)) (sSup (superlevel f' p.1)),
        ∫ y in Ioo (sInf (superlevel f' p.2)) (sSup (superlevel f' p.2)), |x - y|) := by
    have h1 : ∀ᵐ p : ℝ × ℝ ∂(μM.prod μM), p.1 ∈ Ioo 0 M :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    have h2 : ∀ᵐ p : ℝ × ℝ ∂(μM.prod μM), p.2 ∈ Ioo 0 M :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [h1.and h2] with p ⟨hp1, hp2⟩
    rw [(hf'_ends p.1 hp1).1, (hf'_ends p.1 hp1).2, (hf'_ends p.2 hp2).1, (hf'_ends p.2 hp2).2]
    have horig_nn : 0 ≤ ∫ x in Ioo (a p.1) (b p.1), ∫ y in Ioo (a p.2) (b p.2), |x - y| :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ => setIntegral_nonneg measurableSet_Ioo fun _ _ => abs_nonneg _
    rw [← ENNReal.ofReal_add horig_nn (hgap_nn p hp1 hp2)]
    congr 1; dsimp only [gap]; ring
  -- Part (b): `giniMean f ≤ giniMean f'`:
  have hgini_le : giniMean f ≤ giniMean f' := by
    have hle_enn : ENNReal.ofReal (giniMean f) ≤ ENNReal.ofReal (giniMean f') := by
      rw [hL_f, hL_f']
      refine lintegral_mono_ae ?_
      filter_upwards [hadd_ae] with p hp
      rw [← hp]; exact le_self_add
    have hnn' : 0 ≤ giniMean f' := integral_nonneg fun _ => integral_nonneg fun _ =>
      mul_nonneg (mul_nonneg (abs_nonneg _) (pdf1_nonneg f' _)) (pdf1_nonneg f' _)
    exact (ENNReal.ofReal_le_ofReal_iff hnn').mp hle_enn
  refine ⟨hgini_le, fun heq_gini hstrict => ?_⟩
  -- Part (c): equality forces `gap = 0` a.e. on `(0, M)^2`!
  have ha_mono : MonotoneOn a (Ioo 0 M) := fun v₁ hv₁ v₂ hv₂ h12 => by
    obtain ⟨_, hbb1, _, _, _, _, _, _⟩ := superlevel_interval_props hf hv₁
    obtain ⟨hne2, _, _, _, _, _, _, _⟩ := superlevel_interval_props hf hv₂
    exact csInf_le_csInf hbb1 hne2 (fun x hx => lt_of_le_of_lt h12 hx)
  have hb_anti : AntitoneOn b (Ioo 0 M) := fun v₁ hv₁ v₂ hv₂ h12 => by
    obtain ⟨_, _, hba1, _, _, _, _, _⟩ := superlevel_interval_props hf hv₁
    obtain ⟨hne2, _, _, _, _, _, _, _⟩ := superlevel_interval_props hf hv₂
    exact csSup_le_csSup hba1 hne2 (fun x hx => lt_of_le_of_lt h12 hx)
  have ha_aem : AEMeasurable a μM := by
    have hm : Measurable (fun v => if v ∈ Ioo 0 M then a v else 0) := by
      refine measurable_of_Ioi fun t => ?_
      set S := {v : ℝ | v ∈ Ioo 0 M ∧ t < a v}
      have hS_meas : MeasurableSet S := by
        by_cases hne : S.Nonempty
        · set s := sInf S
          have hbdd : BddBelow S := ⟨0, fun v hv => hv.1.1.le⟩
          have h1 : Ioo s M ⊆ S := fun v hv => by
            obtain ⟨w, hw, hvw⟩ := exists_lt_of_csInf_lt hne hv.1
            have hvM : v ∈ Ioo 0 M := ⟨lt_trans hw.1.1 hvw, hv.2⟩
            exact ⟨hvM, lt_of_lt_of_le hw.2 (ha_mono hw.1 hvM hvw.le)⟩
          have h2 : S ⊆ Ico s M := fun v hv => ⟨csInf_le hbdd hv, hv.1.2⟩
          have hS_eq : S = Ioo s M ∪ (S ∩ {s}) := by
            ext v; constructor
            · intro hv; rcases eq_or_lt_of_le (h2 hv).1 with rfl | hlt
              · exact Or.inr ⟨hv, rfl⟩
              · exact Or.inl ⟨hlt, hv.1.2⟩
            · rintro (h | ⟨h, _⟩); exact h1 h; exact h
          rw [hS_eq]; exact measurableSet_Ioo.union (((Set.toFinite {s}).subset inter_subset_right).measurableSet)
        · rw [not_nonempty_iff_eq_empty.mp hne]; exact MeasurableSet.empty
      by_cases ht : t < 0
      · have heq : (fun v => if v ∈ Ioo 0 M then a v else 0) ⁻¹' Ioi t = S ∪ (Ioo 0 M)ᶜ := by
          ext v; simp only [mem_preimage, mem_Ioi, mem_union, mem_compl_iff, S, mem_setOf_eq]
          by_cases hv : v ∈ Ioo 0 M
          · simp [hv]
          · simp [hv, ht]
        rw [heq]; exact hS_meas.union measurableSet_Ioo.compl
      · push Not at ht
        have heq : (fun v => if v ∈ Ioo 0 M then a v else 0) ⁻¹' Ioi t = S := by
          ext v; simp only [mem_preimage, mem_Ioi, S, mem_setOf_eq]
          by_cases hv : v ∈ Ioo 0 M
          · simp [hv]
          · simp [hv, not_lt.mpr ht]
        rw [heq]; exact hS_meas
    exact hm.aemeasurable.congr (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv; simp [hv])
  have hb_aem : AEMeasurable b μM := by
    have hm : Measurable (fun v => if v ∈ Ioo 0 M then b v else 0) := by
      refine measurable_of_Ioi fun t => ?_
      set S := {v : ℝ | v ∈ Ioo 0 M ∧ t < b v}
      have hS_meas : MeasurableSet S := by
        by_cases hne : S.Nonempty
        · set s := sSup S
          have hbdd : BddAbove S := ⟨M, fun v hv => hv.1.2.le⟩
          have h1 : Ioo 0 s ⊆ S := fun v hv => by
            obtain ⟨w, hw, hvw⟩ := exists_lt_of_lt_csSup hne hv.2
            have hvM : v ∈ Ioo 0 M := ⟨hv.1, lt_trans hvw hw.1.2⟩
            exact ⟨hvM, lt_of_lt_of_le hw.2 (hb_anti hvM hw.1 hvw.le)⟩
          have h2 : S ⊆ Ioc 0 s := fun v hv => ⟨hv.1.1, le_csSup hbdd hv⟩
          have hS_eq : S = Ioo 0 s ∪ (S ∩ {s}) := by
            ext v; constructor
            · intro hv; rcases eq_or_lt_of_le (h2 hv).2 with rfl | hlt
              · exact Or.inr ⟨hv, rfl⟩
              · exact Or.inl ⟨hv.1.1, hlt⟩
            · rintro (h | ⟨h, _⟩); exact h1 h; exact h
          rw [hS_eq]; exact measurableSet_Ioo.union (((Set.toFinite {s}).subset inter_subset_right).measurableSet)
        · rw [not_nonempty_iff_eq_empty.mp hne]; exact MeasurableSet.empty
      by_cases ht : t < 0
      · have heq : (fun v => if v ∈ Ioo 0 M then b v else 0) ⁻¹' Ioi t = S ∪ (Ioo 0 M)ᶜ := by
          ext v; simp only [mem_preimage, mem_Ioi, mem_union, mem_compl_iff, S, mem_setOf_eq]
          by_cases hv : v ∈ Ioo 0 M
          · simp [hv]
          · simp [hv, ht]
        rw [heq]; exact hS_meas.union measurableSet_Ioo.compl
      · push Not at ht
        have heq : (fun v => if v ∈ Ioo 0 M then b v else 0) ⁻¹' Ioi t = S := by
          ext v; simp only [mem_preimage, mem_Ioi, S, mem_setOf_eq]
          by_cases hv : v ∈ Ioo 0 M
          · simp [hv]
          · simp [hv, not_lt.mpr ht]
        rw [heq]; exact hS_meas
    exact hm.aemeasurable.congr (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv; simp [hv])
  have hgap_aem : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (gap p)) (μM.prod μM) := by
    have ha1 : AEMeasurable (fun p : ℝ × ℝ => a p.1) (μM.prod μM) :=
      ha_aem.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have ha2 : AEMeasurable (fun p : ℝ × ℝ => a p.2) (μM.prod μM) :=
      ha_aem.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have hb1 : AEMeasurable (fun p : ℝ × ℝ => b p.1) (μM.prod μM) :=
      hb_aem.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hb2 : AEMeasurable (fun p : ℝ × ℝ => b p.2) (μM.prod μM) :=
      hb_aem.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have h1 := ((hb2.sub ha2).mul (hb1.sub hb2)).mul (ha2.sub ha1)
    have h2 := ((hb1.sub ha1).mul (hb2.sub hb1)).mul (ha1.sub ha2)
    have hif : AEMeasurable (fun p : ℝ × ℝ => if p.1 ≤ p.2 then (b p.2 - a p.2) * (b p.1 - b p.2) * (a p.2 - a p.1)
        else (b p.1 - a p.1) * (b p.2 - b p.1) * (a p.1 - a p.2)) (μM.prod μM) :=
      ((h1.indicator (measurableSet_le measurable_fst measurable_snd)).add
        (h2.indicator (measurableSet_le measurable_fst measurable_snd).compl)).congr
        (Eventually.of_forall fun p => by by_cases h : p.1 ≤ p.2 <;> simp [h])
    refine (ENNReal.measurable_ofReal.comp_aemeasurable hif).congr ?_
    have hp1 : ∀ᵐ p : ℝ × ℝ ∂(μM.prod μM), p.1 ∈ Ioo 0 M :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    have hp2 : ∀ᵐ p : ℝ × ℝ ∂(μM.prod μM), p.2 ∈ Ioo 0 M :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [hp1.and hp2] with p ⟨h1', h2'⟩
    rw [hgap_formula p h1' h2']; rfl
  have hgap_lint_zero : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (gap p) ∂(μM.prod μM) = 0 := by
    have hsum_eq : ENNReal.ofReal (giniMean f) + ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (gap p) ∂(μM.prod μM) =
        ENNReal.ofReal (giniMean f') := by
      rw [hL_f, hL_f', ← lintegral_add_right' _ hgap_aem]
      exact lintegral_congr_ae hadd_ae
    rw [heq_gini] at hsum_eq
    have hsum_eq' : ENNReal.ofReal (giniMean f') + ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (gap p) ∂(μM.prod μM) =
        ENNReal.ofReal (giniMean f') + 0 := by rw [add_zero]; exact hsum_eq
    exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp hsum_eq'
  -- Hence for a.e. `p = (v, w) ∈ (0, M)^2`, `a v = a w ∨ b v = b w`:
  have hshare_ae : ∀ᵐ p : ℝ × ℝ ∂(μM.prod μM), a p.1 = a p.2 ∨ b p.1 = b p.2 := by
    have h0 := (lintegral_eq_zero_iff' hgap_aem).mp hgap_lint_zero
    have hp1 : ∀ᵐ p : ℝ × ℝ ∂(μM.prod μM), p.1 ∈ Ioo 0 M :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    have hp2 : ∀ᵐ p : ℝ × ℝ ∂(μM.prod μM), p.2 ∈ Ioo 0 M :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [h0, hp1, hp2] with p hp0 h1' h2'
    have hgap0 : gap p = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp hp0) (hgap_nn p h1' h2')
    rw [hgap_formula p h1' h2'] at hgap0
    obtain ⟨_, _, _, hlt1, _, _, _, _⟩ := superlevel_interval_props hf h1'
    obtain ⟨_, _, _, hlt2, _, _, _, _⟩ := superlevel_interval_props hf h2'
    split_ifs at hgap0 with h12
    · rcases mul_eq_zero.mp hgap0 with hmul | ha_eq
      · rcases mul_eq_zero.mp hmul with hlen | hb_eq
        · linarith
        · exact Or.inr (sub_eq_zero.mp hb_eq)
      · exact Or.inl (sub_eq_zero.mp ha_eq).symm
    · rcases mul_eq_zero.mp hgap0 with hmul | ha_eq
      · rcases mul_eq_zero.mp hmul with hlen | hb_eq
        · linarith
        · exact Or.inr (sub_eq_zero.mp hb_eq).symm
      · exact Or.inl (sub_eq_zero.mp ha_eq)
  -- By Fubini, pick `v₀ ∈ (0, M)` such that for a.e. `w ∈ (0, M)`, `a v₀ = a w ∨ b v₀ = b w`:
  have hcurry : ∀ᵐ v ∂μM, ∀ᵐ w ∂μM, a v = a w ∨ b v = b w := Measure.ae_ae_of_ae_prod hshare_ae
  have hμM_pos : μM univ ≠ 0 := by
    dsimp only [μM]; rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
    exact (ENNReal.ofReal_pos.mpr (supPdf_pos hf)).ne'
  have hv₀_ex : ∃ v₀ ∈ Ioo 0 M, ∀ᵐ w ∂μM, a v₀ = a w ∨ b v₀ = b w := by
    have hev := (ae_restrict_mem measurableSet_Ioo).and hcurry
    have hne : {v : ℝ | v ∈ Ioo 0 M ∧ ∀ᵐ w ∂μM, a v = a w ∨ b v = b w}.Nonempty := by
      by_contra h
      have h0 : μM univ = 0 := by
        have hcompl : ({v : ℝ | v ∈ Ioo 0 M ∧ ∀ᵐ w ∂μM, a v = a w ∨ b v = b w}ᶜ : Set ℝ) = univ := by
          rw [not_nonempty_iff_eq_empty.mp h, compl_empty]
        rw [← hcompl]; exact hev
      exact hμM_pos h0
    exact hne
  obtain ⟨v₀, hv₀, hv₀_ae⟩ := hv₀_ex
  -- Partition `(0, M) \ {v₀}` into `S_ℓ = {w | a w = a v₀}` and `S_r = {w | b w = b v₀}`:
  set S_l := {w : ℝ | w ∈ Ioo 0 M ∧ w ≠ v₀ ∧ a w = a v₀}
  set S_r := {w : ℝ | w ∈ Ioo 0 M ∧ w ≠ v₀ ∧ b w = b v₀}
  -- No pair `(v, w) ∈ S_l × S_r` can share an endpoint because `superlevelLen` is strictly decreasing!
  have hdisj_prod : ∀ p : ℝ × ℝ, p ∈ S_l ×ˢ S_r → ¬(a p.1 = a p.2 ∨ b p.1 = b p.2) := by
    intro p ⟨⟨hvM, hv_ne, hav⟩, ⟨hwM, hw_ne, hbw⟩⟩ hshare
    have hlen_v : b p.1 - a p.1 = superlevelLen f p.1 := (superlevel_interval_props hf hvM).2.2.2.2.2.2.1.symm
    have hlen_w : b p.2 - a p.2 = superlevelLen f p.2 := (superlevel_interval_props hf hwM).2.2.2.2.2.2.1.symm
    have hlen_0 : b v₀ - a v₀ = superlevelLen f v₀ := (superlevel_interval_props hf hv₀).2.2.2.2.2.2.1.symm
    have hne_lv : superlevelLen f p.1 ≠ superlevelLen f v₀ := fun heq =>
      hv_ne (hstrict.injOn hvM hv₀ heq)
    have hne_lw : superlevelLen f p.2 ≠ superlevelLen f v₀ := fun heq =>
      hw_ne (hstrict.injOn hwM hv₀ heq)
    rcases hshare with ha_eq | hb_eq
    · -- `a p.2 = a p.1 = a v₀` and `b p.2 = b v₀` ⇒ `λ(p.2) = λ(v₀)`, contradiction!
      exact hne_lw (by linarith)
    · -- `b p.1 = b p.2 = b v₀` and `a p.1 = a v₀` ⇒ `λ(p.1) = λ(v₀)`, contradiction!
      exact hne_lv (by linarith)
  have hprod_null : (μM.prod μM) (S_l ×ˢ S_r) = 0 := by
    refine measure_mono_null (fun p hp => ?_) hshare_ae
    exact hdisj_prod p hp
  rw [Measure.prod_prod, mul_eq_zero] at hprod_null
  -- Helper: if `∀ᵐ v ∂μM, a v = x₀`, then `∀ᵐ x, pdf1 f x = rearrPdf f (x - x₀)`!
  -- Likewise if `∀ᵐ v ∂μM, b v = x₀`, then `∀ᵐ x, pdf1 f x = rearrPdf f (x₀ - x)`!
  have hrecover_left : ∀ x₀ : ℝ, (∀ᵐ v ∂μM, a v = x₀) → ∀ᵐ x : ℝ, pdf1 f x = rearrPdf f (x - x₀) := by
    intro x₀ ha_eq
    -- By Fubini on `(x, v) ∈ ℝ × (0, M)`: for a.e. `v`, `1_{v < f x} = 1_{v < f*(x - x₀)}` for a.e. `x`!
    -- Therefore `∫ v in Ioo 0 M, |1_{v < f x} - 1_{v < f*(x - x₀)}| = 0` for a.e. `x`!
    have hdiff_zero : ∫⁻ x : ℝ, ∫⁻ v : ℝ, (if (v < pdf1 f x) ↔ (v < rearrPdf f (x - x₀)) then 0 else 1) ∂μM = 0 := by
      have hmeas_d : Measurable (fun p : ℝ × ℝ =>
          if (p.2 < pdf1 f p.1) ↔ (p.2 < rearrPdf f (p.1 - x₀)) then (0 : ℝ≥0∞) else 1) := by
        have hS1 : MeasurableSet {p : ℝ × ℝ | p.2 < pdf1 f p.1} :=
          measurableSet_lt measurable_snd ((logConcave_measurable hf).comp measurable_fst)
        have hS2 : MeasurableSet {p : ℝ × ℝ | p.2 < rearrPdf f (p.1 - x₀)} :=
          measurableSet_lt measurable_snd ((rearrPdf_measurable f).comp (measurable_fst.sub measurable_const))
        have hsym : MeasurableSet ((({p : ℝ × ℝ | p.2 < pdf1 f p.1} \ {p : ℝ × ℝ | p.2 < rearrPdf f (p.1 - x₀)}) ∪
            ({p : ℝ × ℝ | p.2 < rearrPdf f (p.1 - x₀)} \ {p : ℝ × ℝ | p.2 < pdf1 f p.1}))) :=
          (hS1.diff hS2).union (hS2.diff hS1)
        have heq : (fun p : ℝ × ℝ => if (p.2 < pdf1 f p.1) ↔ (p.2 < rearrPdf f (p.1 - x₀)) then (0 : ℝ≥0∞) else 1) =
            ((({p : ℝ × ℝ | p.2 < pdf1 f p.1} \ {p : ℝ × ℝ | p.2 < rearrPdf f (p.1 - x₀)}) ∪
              ({p : ℝ × ℝ | p.2 < rearrPdf f (p.1 - x₀)} \ {p : ℝ × ℝ | p.2 < pdf1 f p.1}))).indicator (fun _ => (1 : ℝ≥0∞)) := by
          funext p; by_cases h1 : p.2 < pdf1 f p.1 <;> by_cases h2 : p.2 < rearrPdf f (p.1 - x₀) <;> simp [h1, h2]
        rw [heq]; exact measurable_const.indicator hsym
      rw [← lintegral_prod _ hmeas_d.aemeasurable, lintegral_prod_symm _ hmeas_d.aemeasurable]
      refine lintegral_eq_zero_iff' (by exact (hmeas_d.lintegral_prod_left').aemeasurable) |>.mpr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ha_eq] with v hv hav
      obtain ⟨_, _, _, _, hIoo, hIcc, hlen, _⟩ := superlevel_interval_props hf hv
      obtain ⟨h1', h2'⟩ := rearrPdf_superlevel_sandwich hf hv
      have hnull : volume {x : ℝ | ¬((v < pdf1 f x) ↔ (v < rearrPdf f (x - x₀)))} = 0 := by
        have hsub : {x : ℝ | ¬((v < pdf1 f x) ↔ (v < rearrPdf f (x - x₀)))} ⊆ {x₀, x₀ + superlevelLen f v} := by
          intro x hx
          by_contra hne
          have hx1 : x ≠ x₀ := fun h => hne (Or.inl h)
          have hx2 : x ≠ x₀ + superlevelLen f v := fun h => hne (Or.inr h)
          apply hx; constructor
          · intro hfx
            have hcc := hIcc hfx
            have hlt1 : x₀ < x := lt_of_le_of_ne (hav ▸ hcc.1) hx1.symm
            have hlt2 : x < x₀ + superlevelLen f v := lt_of_le_of_ne (by linarith [hcc.2, hav, hlen]) hx2
            exact h1' ⟨by linarith, by linarith⟩
          · intro hrx
            have hcc := h2' hrx
            have hlt1 : a v < x := lt_of_le_of_ne (by linarith [hcc.1, hav]) (fun h => hx1 (by linarith))
            have hlt2 : x < b v := lt_of_le_of_ne (by linarith [hcc.2, hav, hlen]) (fun h => hx2 (by linarith))
            exact hIoo ⟨hlt1, hlt2⟩
        exact measure_mono_null hsub ((Set.toFinite _).measure_zero volume)
      refine lintegral_eq_zero_iff' ?_ |>.mpr ?_
      · exact (hmeas_d.comp (measurable_id.prodMk measurable_const)).aemeasurable
      · filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
        simp only [mem_compl_iff, mem_setOf_eq, not_not] at hx
        simp [hx]
    have hae_x : ∀ᵐ x : ℝ, (∫⁻ v : ℝ, (if (v < pdf1 f x) ↔ (v < rearrPdf f (x - x₀)) then 0 else 1) ∂μM) = 0 := by
      have hmeas_x : AEMeasurable (fun x : ℝ => ∫⁻ v : ℝ, (if (v < pdf1 f x) ↔ (v < rearrPdf f (x - x₀)) then 0 else 1) ∂μM) volume := by
        have hS1 : MeasurableSet {p : ℝ × ℝ | p.2 < pdf1 f p.1} :=
          measurableSet_lt measurable_snd ((logConcave_measurable hf).comp measurable_fst)
        have hS2 : MeasurableSet {p : ℝ × ℝ | p.2 < rearrPdf f (p.1 - x₀)} :=
          measurableSet_lt measurable_snd ((rearrPdf_measurable f).comp (measurable_fst.sub measurable_const))
        have hsym : MeasurableSet ((({p : ℝ × ℝ | p.2 < pdf1 f p.1} \ {p : ℝ × ℝ | p.2 < rearrPdf f (p.1 - x₀)}) ∪
            ({p : ℝ × ℝ | p.2 < rearrPdf f (p.1 - x₀)} \ {p : ℝ × ℝ | p.2 < pdf1 f p.1}))) :=
          (hS1.diff hS2).union (hS2.diff hS1)
        have hm : Measurable (fun p : ℝ × ℝ =>
            if (p.2 < pdf1 f p.1) ↔ (p.2 < rearrPdf f (p.1 - x₀)) then (0 : ℝ≥0∞) else 1) := by
          have heq : (fun p : ℝ × ℝ => if (p.2 < pdf1 f p.1) ↔ (p.2 < rearrPdf f (p.1 - x₀)) then (0 : ℝ≥0∞) else 1) =
              ((({p : ℝ × ℝ | p.2 < pdf1 f p.1} \ {p : ℝ × ℝ | p.2 < rearrPdf f (p.1 - x₀)}) ∪
                ({p : ℝ × ℝ | p.2 < rearrPdf f (p.1 - x₀)} \ {p : ℝ × ℝ | p.2 < pdf1 f p.1}))).indicator (fun _ => (1 : ℝ≥0∞)) := by
            funext p; by_cases h1 : p.2 < pdf1 f p.1 <;> by_cases h2 : p.2 < rearrPdf f (p.1 - x₀) <;> simp [h1, h2]
          rw [heq]; exact measurable_const.indicator hsym
        exact hm.lintegral_prod_right'.aemeasurable
      exact (lintegral_eq_zero_iff' hmeas_x).mp hdiff_zero
    filter_upwards [hae_x] with x hx
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- `pdf1 f x < rearrPdf f (x - x₀) ≤ M`: the open interval `(pdf1 f x, rearrPdf f (x - x₀))` has positive measure!
      have hsub : Ioo (pdf1 f x) (rearrPdf f (x - x₀)) ⊆ Ioo 0 M := fun v hv =>
        ⟨lt_of_le_of_lt (pdf1_nonneg f x) hv.1, lt_of_lt_of_le hv.2 (rearrPdf_le_supPdf hf _)⟩
      have hpos : 0 < ∫⁻ v : ℝ, (if (v < pdf1 f x) ↔ (v < rearrPdf f (x - x₀)) then 0 else 1) ∂μM := by
        have hle : volume (Ioo (pdf1 f x) (rearrPdf f (x - x₀))) ≤
            ∫⁻ v : ℝ, (if (v < pdf1 f x) ↔ (v < rearrPdf f (x - x₀)) then 0 else 1) ∂μM := by
          calc volume (Ioo (pdf1 f x) (rearrPdf f (x - x₀)))
              = ∫⁻ v in Ioo (pdf1 f x) (rearrPdf f (x - x₀)), (1 : ℝ≥0∞) := by
                rw [lintegral_one, Measure.restrict_apply_univ]
            _ ≤ ∫⁻ v in Ioo (pdf1 f x) (rearrPdf f (x - x₀)), (if (v < pdf1 f x) ↔ (v < rearrPdf f (x - x₀)) then 0 else 1) := by
                refine setLIntegral_mono' measurableSet_Ioo fun v hv => ?_
                have h1 : ¬(v < pdf1 f x) := not_lt.mpr hv.1.le
                have h2 : v < rearrPdf f (x - x₀) := hv.2
                simp [h1, h2]
            _ ≤ ∫⁻ v in Ioo 0 M, (if (v < pdf1 f x) ↔ (v < rearrPdf f (x - x₀)) then 0 else 1) :=
                lintegral_mono_set hsub
        exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)) hle
      exact hpos.ne' hx
    · have hsub : Ioo (rearrPdf f (x - x₀)) (pdf1 f x) ⊆ Ioo 0 M := fun v hv =>
        ⟨lt_of_le_of_lt (rearrPdf_nonneg f _) hv.1, lt_of_lt_of_le hv.2 (pdf1_le_supPdf hf _)⟩
      have hpos : 0 < ∫⁻ v : ℝ, (if (v < pdf1 f x) ↔ (v < rearrPdf f (x - x₀)) then 0 else 1) ∂μM := by
        have hle : volume (Ioo (rearrPdf f (x - x₀)) (pdf1 f x)) ≤
            ∫⁻ v : ℝ, (if (v < pdf1 f x) ↔ (v < rearrPdf f (x - x₀)) then 0 else 1) ∂μM := by
          calc volume (Ioo (rearrPdf f (x - x₀)) (pdf1 f x))
              = ∫⁻ v in Ioo (rearrPdf f (x - x₀)) (pdf1 f x), (1 : ℝ≥0∞) := by
                rw [lintegral_one, Measure.restrict_apply_univ]
            _ ≤ ∫⁻ v in Ioo (rearrPdf f (x - x₀)) (pdf1 f x), (if (v < pdf1 f x) ↔ (v < rearrPdf f (x - x₀)) then 0 else 1) := by
                refine setLIntegral_mono' measurableSet_Ioo fun v hv => ?_
                have h1 : v < pdf1 f x := hv.2
                have h2 : ¬(v < rearrPdf f (x - x₀)) := not_lt.mpr hv.1.le
                simp [h1, h2]
            _ ≤ ∫⁻ v in Ioo 0 M, (if (v < pdf1 f x) ↔ (v < rearrPdf f (x - x₀)) then 0 else 1) :=
                lintegral_mono_set hsub
        exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)) hle
      exact hpos.ne' hx
  have hrecover_right : ∀ x₀ : ℝ, (∀ᵐ v ∂μM, b v = x₀) → ∀ᵐ x : ℝ, pdf1 f x = rearrPdf f (x₀ - x) := by
    intro x₀ hb_eq
    have hdiff_zero : ∫⁻ x : ℝ, ∫⁻ v : ℝ, (if (v < pdf1 f x) ↔ (v < rearrPdf f (x₀ - x)) then 0 else 1) ∂μM = 0 := by
      have hS1 : MeasurableSet {p : ℝ × ℝ | p.2 < pdf1 f p.1} :=
        measurableSet_lt measurable_snd ((logConcave_measurable hf).comp measurable_fst)
      have hS2 : MeasurableSet {p : ℝ × ℝ | p.2 < rearrPdf f (x₀ - p.1)} :=
        measurableSet_lt measurable_snd ((rearrPdf_measurable f).comp (measurable_const.sub measurable_fst))
      have hsym : MeasurableSet ((({p : ℝ × ℝ | p.2 < pdf1 f p.1} \ {p : ℝ × ℝ | p.2 < rearrPdf f (x₀ - p.1)}) ∪
          ({p : ℝ × ℝ | p.2 < rearrPdf f (x₀ - p.1)} \ {p : ℝ × ℝ | p.2 < pdf1 f p.1}))) :=
        (hS1.diff hS2).union (hS2.diff hS1)
      have hmeas_d : Measurable (fun p : ℝ × ℝ =>
          if (p.2 < pdf1 f p.1) ↔ (p.2 < rearrPdf f (x₀ - p.1)) then (0 : ℝ≥0∞) else 1) := by
        have heq : (fun p : ℝ × ℝ => if (p.2 < pdf1 f p.1) ↔ (p.2 < rearrPdf f (x₀ - p.1)) then (0 : ℝ≥0∞) else 1) =
            ((({p : ℝ × ℝ | p.2 < pdf1 f p.1} \ {p : ℝ × ℝ | p.2 < rearrPdf f (x₀ - p.1)}) ∪
              ({p : ℝ × ℝ | p.2 < rearrPdf f (x₀ - p.1)} \ {p : ℝ × ℝ | p.2 < pdf1 f p.1}))).indicator (fun _ => (1 : ℝ≥0∞)) := by
          funext p; by_cases h1 : p.2 < pdf1 f p.1 <;> by_cases h2 : p.2 < rearrPdf f (x₀ - p.1) <;> simp [h1, h2]
        rw [heq]; exact measurable_const.indicator hsym
      rw [← lintegral_prod _ hmeas_d.aemeasurable, lintegral_prod_symm _ hmeas_d.aemeasurable]
      refine lintegral_eq_zero_iff' (by exact (hmeas_d.lintegral_prod_left').aemeasurable) |>.mpr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hb_eq] with v hv hbv
      obtain ⟨_, _, _, _, hIoo, hIcc, hlen, _⟩ := superlevel_interval_props hf hv
      obtain ⟨h1', h2'⟩ := rearrPdf_superlevel_sandwich hf hv
      have hnull : volume {x : ℝ | ¬((v < pdf1 f x) ↔ (v < rearrPdf f (x₀ - x)))} = 0 := by
        have hsub : {x : ℝ | ¬((v < pdf1 f x) ↔ (v < rearrPdf f (x₀ - x)))} ⊆ {x₀, x₀ - superlevelLen f v} := by
          intro x hx
          by_contra hne
          have hx1 : x ≠ x₀ := fun h => hne (Or.inl h)
          have hx2 : x ≠ x₀ - superlevelLen f v := fun h => hne (Or.inr h)
          apply hx; constructor
          · intro hfx
            have hcc := hIcc hfx
            have hlt1 : x < x₀ := lt_of_le_of_ne (hbv ▸ hcc.2) hx1
            have hlt2 : x₀ - superlevelLen f v < x := lt_of_le_of_ne (by linarith [hcc.1, hbv, hlen]) hx2.symm
            exact h1' ⟨by linarith, by linarith⟩
          · intro hrx
            have hcc := h2' hrx
            have hlt1 : a v < x := lt_of_le_of_ne (by linarith [hcc.2, hbv, hlen]) (fun h => hx2 (by linarith))
            have hlt2 : x < b v := lt_of_le_of_ne (by linarith [hcc.1, hbv]) (fun h => hx1 (by linarith))
            exact hIoo ⟨hlt1, hlt2⟩
        exact measure_mono_null hsub ((Set.toFinite _).measure_zero volume)
      refine lintegral_eq_zero_iff' (hmeas_d.comp (measurable_id.prodMk measurable_const)).aemeasurable |>.mpr ?_
      filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
      simp only [mem_compl_iff, mem_setOf_eq, not_not] at hx
      simp [hx]
    have hae_x : ∀ᵐ x : ℝ, (∫⁻ v : ℝ, (if (v < pdf1 f x) ↔ (v < rearrPdf f (x₀ - x)) then 0 else 1) ∂μM) = 0 := by
      have hS1 : MeasurableSet {p : ℝ × ℝ | p.2 < pdf1 f p.1} :=
        measurableSet_lt measurable_snd ((logConcave_measurable hf).comp measurable_fst)
      have hS2 : MeasurableSet {p : ℝ × ℝ | p.2 < rearrPdf f (x₀ - p.1)} :=
        measurableSet_lt measurable_snd ((rearrPdf_measurable f).comp (measurable_const.sub measurable_fst))
      have hsym : MeasurableSet ((({p : ℝ × ℝ | p.2 < pdf1 f p.1} \ {p : ℝ × ℝ | p.2 < rearrPdf f (x₀ - p.1)}) ∪
          ({p : ℝ × ℝ | p.2 < rearrPdf f (x₀ - p.1)} \ {p : ℝ × ℝ | p.2 < pdf1 f p.1}))) :=
        (hS1.diff hS2).union (hS2.diff hS1)
      have hm : Measurable (fun p : ℝ × ℝ =>
          if (p.2 < pdf1 f p.1) ↔ (p.2 < rearrPdf f (x₀ - p.1)) then (0 : ℝ≥0∞) else 1) := by
        have heq : (fun p : ℝ × ℝ => if (p.2 < pdf1 f p.1) ↔ (p.2 < rearrPdf f (x₀ - p.1)) then (0 : ℝ≥0∞) else 1) =
            ((({p : ℝ × ℝ | p.2 < pdf1 f p.1} \ {p : ℝ × ℝ | p.2 < rearrPdf f (x₀ - p.1)}) ∪
              ({p : ℝ × ℝ | p.2 < rearrPdf f (x₀ - p.1)} \ {p : ℝ × ℝ | p.2 < pdf1 f p.1}))).indicator (fun _ => (1 : ℝ≥0∞)) := by
          funext p; by_cases h1 : p.2 < pdf1 f p.1 <;> by_cases h2 : p.2 < rearrPdf f (x₀ - p.1) <;> simp [h1, h2]
        rw [heq]; exact measurable_const.indicator hsym
      exact (lintegral_eq_zero_iff' hm.lintegral_prod_right'.aemeasurable).mp hdiff_zero
    filter_upwards [hae_x] with x hx
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : Ioo (pdf1 f x) (rearrPdf f (x₀ - x)) ⊆ Ioo 0 M := fun v hv =>
        ⟨lt_of_le_of_lt (pdf1_nonneg f x) hv.1, lt_of_lt_of_le hv.2 (rearrPdf_le_supPdf hf _)⟩
      have hpos : 0 < ∫⁻ v : ℝ, (if (v < pdf1 f x) ↔ (v < rearrPdf f (x₀ - x)) then 0 else 1) ∂μM := by
        have hle : volume (Ioo (pdf1 f x) (rearrPdf f (x₀ - x))) ≤
            ∫⁻ v : ℝ, (if (v < pdf1 f x) ↔ (v < rearrPdf f (x₀ - x)) then 0 else 1) ∂μM := by
          calc volume (Ioo (pdf1 f x) (rearrPdf f (x₀ - x)))
              = ∫⁻ v in Ioo (pdf1 f x) (rearrPdf f (x₀ - x)), (1 : ℝ≥0∞) := by
                rw [lintegral_one, Measure.restrict_apply_univ]
            _ ≤ ∫⁻ v in Ioo (pdf1 f x) (rearrPdf f (x₀ - x)), (if (v < pdf1 f x) ↔ (v < rearrPdf f (x₀ - x)) then 0 else 1) := by
                refine setLIntegral_mono' measurableSet_Ioo fun v hv => ?_
                simp [not_lt.mpr hv.1.le, hv.2]
            _ ≤ ∫⁻ v in Ioo 0 M, (if (v < pdf1 f x) ↔ (v < rearrPdf f (x₀ - x)) then 0 else 1) :=
                lintegral_mono_set hsub
        exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)) hle
      exact hpos.ne' hx
    · have hsub : Ioo (rearrPdf f (x₀ - x)) (pdf1 f x) ⊆ Ioo 0 M := fun v hv =>
        ⟨lt_of_le_of_lt (rearrPdf_nonneg f _) hv.1, lt_of_lt_of_le hv.2 (pdf1_le_supPdf hf _)⟩
      have hpos : 0 < ∫⁻ v : ℝ, (if (v < pdf1 f x) ↔ (v < rearrPdf f (x₀ - x)) then 0 else 1) ∂μM := by
        have hle : volume (Ioo (rearrPdf f (x₀ - x)) (pdf1 f x)) ≤
            ∫⁻ v : ℝ, (if (v < pdf1 f x) ↔ (v < rearrPdf f (x₀ - x)) then 0 else 1) ∂μM := by
          calc volume (Ioo (rearrPdf f (x₀ - x)) (pdf1 f x))
              = ∫⁻ v in Ioo (rearrPdf f (x₀ - x)) (pdf1 f x), (1 : ℝ≥0∞) := by
                rw [lintegral_one, Measure.restrict_apply_univ]
            _ ≤ ∫⁻ v in Ioo (rearrPdf f (x₀ - x)) (pdf1 f x), (if (v < pdf1 f x) ↔ (v < rearrPdf f (x₀ - x)) then 0 else 1) := by
                refine setLIntegral_mono' measurableSet_Ioo fun v hv => ?_
                simp [hv.2, not_lt.mpr hv.1.le]
            _ ≤ ∫⁻ v in Ioo 0 M, (if (v < pdf1 f x) ↔ (v < rearrPdf f (x₀ - x)) then 0 else 1) :=
                lintegral_mono_set hsub
        exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)) hle
      exact hpos.ne' hx
  -- Conclude from `μM S_l = 0 ∨ μM S_r = 0`:
  rcases hprod_null with hSl | hSr
  · refine ⟨b v₀, Or.inr (hrecover_right (b v₀) ?_)⟩
    have hnot_Sl : ∀ᵐ w ∂μM, w ∉ S_l := compl_mem_ae_iff.mpr hSl
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hv₀_ae, hnot_Sl] with w hw hshare hnot
    by_cases hwv : w = v₀
    · rw [hwv]
    · rcases hshare with ha_eq | hb_eq
      · exact False.elim (hnot ⟨hw, hwv, ha_eq.symm⟩)
      · exact hb_eq.symm
  · refine ⟨a v₀, Or.inl (hrecover_left (a v₀) ?_)⟩
    have hnot_Sr : ∀ᵐ w ∂μM, w ∉ S_r := compl_mem_ae_iff.mpr hSr
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hv₀_ae, hnot_Sr] with w hw hshare hnot
    by_cases hwv : w = v₀
    · rw [hwv]
    · rcases hshare with ha_eq | hb_eq
      · exact ha_eq.symm
      · exact False.elim (hnot ⟨hw, hwv, hb_eq.symm⟩)

/-! ### Theorem 2 (`thm:gini`): Full Gini–Entropy Inequality -/

set_option maxHeartbeats 800000 in
/-- **Theorem 2 (`thm:gini`, Gini–entropy inequality):**
For any 1D log-concave density `f`, with `x_Z = max (1 - s_Z * T_Z) 0`:
1. `0 ≤ x_Z ≤ 1 - 2 / e`,
2. `G_Z ≤ s_Z * (1 - x_Z^2 / 9)`,
3. `G_Z = s_Z` if and only if `f` is a translated, scaled, or reflected one-sided exponential
   density almost everywhere (`∃ a ≠ 0, b, ∀ᵐ x, pdf1 f x = oneSidedExpPdf a b x`). -/
theorem gini_entropy_inequality {f : Density 1} (hf : LogConcaveLineDensity f) :
    let s := entropyScale f
    let x := max (1 - s * collisionFunc f) 0
    (0 ≤ x ∧ x ≤ 1 - 2 / Real.exp 1) ∧
    giniMean f ≤ s * (1 - x ^ 2 / 9) ∧
    (giniMean f = s ↔ ∃ (a b : ℝ), a ≠ 0 ∧ ∀ᵐ t, pdf1 f t = oneSidedExpPdf a b t) := by
  intro s x
  have hs_pos : 0 < s := entropyScale_pos f
  -- Scale by `1 / s` so `f_s` has `entropyScale f_s = 1`, i.e. `diffEntropy f_s = 1`:
  set f_s := scaleDensity s⁻¹ (inv_pos.mpr hs_pos) f
  have hfs : LogConcaveLineDensity f_s := logConcave_scaleDensity hf (inv_pos.mpr hs_pos)
  have hs_fs : entropyScale f_s = 1 := by
    rw [entropyScale_scaleDensity hf (inv_pos.mpr hs_pos), inv_mul_cancel₀ hs_pos.ne']
  have hh_fs : diffEntropy f_s = 1 := by
    have h1 : Real.exp (diffEntropy f_s - 1) = Real.exp 0 := by
      rw [Real.exp_zero]; exact hs_fs
    linarith [Real.exp_injective h1]
  have hT_fs : collisionFunc f_s = s * collisionFunc f := by
    rw [collisionFunc_scaleDensity f (inv_pos.mpr hs_pos), div_inv_eq_mul, mul_comm]
  have hG_fs : giniMean f_s = giniMean f / s := by
    rw [giniMean_scaleDensity f (inv_pos.mpr hs_pos), inv_mul_eq_div]
  -- Decreasing rearrangement `f*` of `f_s`:
  set f' := rearrangementDensity f_s hfs
  have hf' : LogConcaveLineDensity f' := rearrangementDensity_logConcave hfs
  obtain ⟨hh_f', hT_f', hM_f'⟩ := rearrangementDensity_preserves hfs
  obtain ⟨hG_rearr, hG_rearr_eq⟩ := rearrangementDensity_gini_ge hfs
  -- Apply `gini_entropy_antitone_normalized` to `p = densityQuantile f'`:
  obtain ⟨hq_mem_cdf, _, hq_smono, _, hq_deriv⟩ := quantileFunc_spec hf'
  have hp_conc := densityQuantile_concave hf'
  have hp_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < densityQuantile f' u := fun u hu => densityQuantile_pos hf' hu
  have hp_ant : AntitoneOn (densityQuantile f') (Ioo (0 : ℝ) 1) := by
    intro u₁ hu₁ u₂ hu₂ h12
    -- `quantileFunc f' u₁ ≤ quantileFunc f' u₂` and both are in `[0, ∞)` because `f'` vanishes on `(-∞, 0)`:
    have hq_le : quantileFunc f' u₁ ≤ quantileFunc f' u₂ := hq_smono.monotoneOn hu₁ hu₂ h12
    have hq1_nn : 0 ≤ quantileFunc f' u₁ := by
      have hpos := densityQuantile_pos hf' hu₁
      by_contra hlt; push Not at hlt
      have h0 : pdf1 f' (quantileFunc f' u₁) = 0 := by
        simp only [f', pdf1_rearrangementDensity, rearrPdf, if_pos hlt]
      exact hpos.ne' h0
    have hq2_nn : 0 ≤ quantileFunc f' u₂ := le_trans hq1_nn hq_le
    exact rearrPdf_antitoneOn hq1_nn hq2_nn hq_le
  obtain ⟨hlog_int, hh_q⟩ := diffEntropy_eq_quantile hf'
  obtain ⟨hp_int, hT_q⟩ := collisionFunc_eq_quantile hf'
  obtain ⟨hG_int, hG_q⟩ := giniMean_eq_quantile hf'
  have hp_ent : ∫ u in Ioo (0 : ℝ) 1, Real.log (densityQuantile f' u) = -1 := by linarith
  obtain ⟨hx_bds, hG'_le, hG'_eq_iff⟩ :=
    gini_entropy_antitone_normalized hp_conc hp_pos hp_ant hlog_int hp_ent hp_int hG_int
  have hT_eq' : 2 * ∫ u in Ioo (0 : ℝ) 1, densityQuantile f' u = s * collisionFunc f := by
    rw [← hT_q, hT_f', hT_fs]
  have hx_eq : max (1 - 2 * ∫ u in Ioo (0 : ℝ) 1, densityQuantile f' u) 0 = x := by
    rw [hT_eq']
  rw [hx_eq] at hx_bds hG'_le
  have hG_bound : giniMean f ≤ s * (1 - x ^ 2 / 9) := by
    have h1 : giniMean f / s ≤ 1 - x ^ 2 / 9 := by
      calc giniMean f / s = giniMean f_s := hG_fs.symm
        _ ≤ giniMean f' := hG_rearr
        _ = 2 * ∫ u in Ioo (0 : ℝ) 1, u * (1 - u) / densityQuantile f' u := hG_q
        _ ≤ collisionFactor x := hG'_le
        _ = 1 - x ^ 2 / 9 := rfl
    exact (div_le_iff₀ hs_pos).mp h1 |>.trans_eq (mul_comm _ _)
  refine ⟨hx_bds, hG_bound, ⟨fun hEq => ?_, ?_⟩⟩
  · -- Forward direction `giniMean f = s → ∃ a ≠ 0, b, pdf1 f =ᵐ oneSidedExpPdf a b`:
    have hG_fs1 : giniMean f_s = 1 := by rw [hG_fs, hEq, div_self hs_pos.ne']
    have hG'_le1 : giniMean f' ≤ 1 := by
      calc giniMean f' = 2 * ∫ u in Ioo (0 : ℝ) 1, u * (1 - u) / densityQuantile f' u := hG_q
        _ ≤ collisionFactor x := hG'_le
        _ = 1 - x ^ 2 / 9 := rfl
        _ ≤ 1 := by nlinarith [sq_nonneg x]
    have hG'_1 : giniMean f' = 1 := le_antisymm hG'_le1 (hG_fs1 ▸ hG_rearr)
    have hp_exp : ∀ u ∈ Ioo (0 : ℝ) 1, densityQuantile f' u = 1 - u :=
      hG'_eq_iff.mp (hG_q.symm.trans hG'_1)
    -- From `p(u) = 1 - u`, `f'` equals `standardExponential` on `(0, ∞)` (so `M = 1` and `λ(v) = -log v`):
    have hM_fs : supPdf f_s = 1 := by
      rw [← hM_f', ← densityQuantile_sup hf']
      have himg : densityQuantile f' '' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
        ext y; simp only [mem_image, mem_Ioo]; constructor
        · rintro ⟨u, hu, rfl⟩; rw [hp_exp u hu]; exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
        · intro hy; refine ⟨1 - y, ⟨by linarith [hy.2], by linarith [hy.1]⟩, ?_⟩
          rw [hp_exp (1 - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩]; ring
      rw [himg, csSup_Ioo zero_lt_one]
    -- Show `rearrPdf f_s t = if 0 ≤ t then Real.exp (-t) else 0` for all `t > 0`:
    -- First, `cdf f' 0 = 0` (since `f' = 0` on `(-∞, 0)`), and for `u ∈ (0, 1)`, `Q'(u) = 1 / (1 - u)`,
    -- so `quantileFunc f' u = -log (1 - u)`!
    have hq_exp : ∀ u ∈ Ioo (0 : ℝ) 1, quantileFunc f' u = -Real.log (1 - u) := by
      -- Both `quantileFunc f'` and `-log (1 - u)` have derivative `1 / (1 - u)` on `(0, 1)` and tend to `0` at `0⁺`!
      have hderiv_q : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt (quantileFunc f') (1 / (1 - u)) u := fun u hu => by
        have hd := hq_deriv u hu
        rw [hp_exp u hu] at hd; exact hd
      have hderiv_l : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun u => -Real.log (1 - u)) (1 / (1 - u)) u := fun u hu => by
        have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) u :=
          ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by ring)
        have h2 := (h1.log (by linarith [hu.2] : 1 - u ≠ 0)).neg
        exact h2.congr_deriv (by field_simp [(by linarith [hu.2] : 1 - u ≠ 0)])
      -- Their difference `g(u) = Q(u) + log (1 - u)` has derivative `0` on `(0, 1)`, hence is constant `c`:
      have hconst : ∃ c : ℝ, ∀ u ∈ Ioo (0 : ℝ) 1, quantileFunc f' u = c - Real.log (1 - u) := by
        refine ⟨quantileFunc f' (1 / 2) + Real.log (1 - 1 / 2), fun u hu => ?_⟩
        have hdiff_d : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t => quantileFunc f' t + Real.log (1 - t)) 0 t := fun t ht => by
          have hd := (hderiv_q t ht).sub (hderiv_l t ht)
          convert hd using 1
          · funext s; dsimp only [Pi.sub_apply]; ring
          · ring
        have heq := (convex_Ioo (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
          (fun t ht => (hdiff_d t ht).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt ht) (hdiff_d t ht).differentiableAt,
              (hdiff_d t ht).hasFDerivAt.fderiv]
            ext; simp)
          hu (by norm_num : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1)
        linarith
      obtain ⟨c, hc⟩ := hconst
      -- Show `c = 0`: `c ≤ 0` cannot be `< 0` since `Q(u) ≥ 0` and `-log (1 - u) → 0` as `u → 0⁺`;
      -- and `c > 0` would imply `f' = 0` on `(0, c)`, contradicting `f'(0) = M = 1` and `f'` antitone on `[0, ∞)`!
      have hc0 : c = 0 := by
        have hc_ge : 0 ≤ c := by
          have htend : Tendsto (fun u : ℝ => c - Real.log (1 - u)) (𝓝[>] 0) (𝓝 c) := by
            have h1 : Tendsto (fun u : ℝ => c - Real.log (1 - u)) (𝓝 0) (𝓝 (c - Real.log (1 - 0))) :=
              continuousAt_const.sub (Real.continuousAt_log (by norm_num : (1 - (0 : ℝ)) ≠ 0) |>.comp
                (continuousAt_const.sub continuousAt_id))
            simp only [sub_zero, Real.log_one, sub_zero] at h1
            exact h1.mono_left nhdsWithin_le_nhds
          refine ge_of_tendsto htend ?_
          filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
          rw [← hc u hu]
          have hpos := densityQuantile_pos hf' hu
          by_contra hlt; push Not at hlt
          have h0 : densityQuantile f' u = 0 := by
            change rearrPdf f_s (quantileFunc f' u) = 0
            unfold rearrPdf; rw [if_pos hlt]
          exact hpos.ne' h0
        by_contra hc_ne
        have hc_pos : 0 < c := lt_of_le_of_ne hc_ge (Ne.symm hc_ne)
        -- For every `u ∈ (0, 1)`, `Q(u) > c`, so `cdf f' c ≤ u`, hence `cdf f' c = 0`, contradicting `f' > 0` on `[0, c/2]`!
        have hcdf_c : cdf f' c = 0 := by
          apply le_antisymm
          · refine le_of_forall_pos_le_add fun ε hε => ?_
            set u := min (1 / 2) ε
            have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_min (by norm_num) hε, lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
            have hlt : c < quantileFunc f' u := by
              rw [hc u hu]
              have : Real.log (1 - u) < 0 := Real.log_neg (by linarith [hu.2]) (by linarith [hu.1])
              linarith
            have hle : cdf f' c ≤ cdf f' (quantileFunc f' u) :=
              setIntegral_mono_set (pdf1_integrable f').integrableOn (Eventually.of_forall (pdf1_nonneg f'))
                (Eventually.of_forall (Iic_subset_Iic.mpr hlt.le))
            rw [(hq_mem_cdf u hu).2] at hle
            linarith [min_le_right (1 / 2 : ℝ) ε]
          · exact setIntegral_nonneg measurableSet_Iic fun _ _ => pdf1_nonneg f' _
        -- On the other hand, `∫ x in Ioo 0 (min c (superlevelLen f_s (1/2))), pdf1 f' x ≥ (1/2) * min c (λ(1/2)) > 0`!
        have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 (supPdf f_s) := by rw [hM_fs]; norm_num
        have hlen_pos := (superlevel_interval_props hfs hhalf).2.2.2.2.2.2.2
        set δ := min c (superlevelLen f_s (1 / 2))
        have hδ_pos : 0 < δ := lt_min hc_pos hlen_pos
        have hpos_int : (1 / 2 : ℝ) * δ ≤ cdf f' c := by
          calc (1 / 2 : ℝ) * δ = ∫ _x in Ioo (0 : ℝ) δ, (1 / 2 : ℝ) := by
                rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
                  ENNReal.toReal_ofReal hδ_pos.le, mul_comm]
            _ ≤ ∫ x in Ioo (0 : ℝ) δ, pdf1 f' x := by
                refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
                  ((pdf1_integrable f').integrableOn) measurableSet_Ioo fun x hx => ?_
                have hmem : x ∈ Ico (0 : ℝ) (superlevelLen f_s (1 / 2)) :=
                  ⟨hx.1.le, lt_of_lt_of_le hx.2 (min_le_right _ _)⟩
                exact ((rearrPdf_superlevel_sandwich hfs hhalf).1 hmem).le
            _ ≤ ∫ x in Iic c, pdf1 f' x :=
                setIntegral_mono_set (pdf1_integrable f').integrableOn
                  (Eventually.of_forall (pdf1_nonneg f'))
                  (Eventually.of_forall fun x hx => le_trans hx.2.le (min_le_left _ _))
        linarith
      intro u hu; rw [hc u hu, hc0, zero_sub]
    -- Hence for all `t > 0`, `rearrPdf f_s t = Real.exp (-t)`!
    have hrearr_exp : ∀ t : ℝ, 0 < t → rearrPdf f_s t = Real.exp (-t) := fun t ht => by
      set u := 1 - Real.exp (-t)
      have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨by have := Real.exp_lt_one_iff.mpr (by linarith : -t < 0); linarith,
        by linarith [Real.exp_pos (-t)]⟩
      have hqt : quantileFunc f' u = t := by
        rw [hq_exp u hu]; dsimp only [u]; rw [show 1 - (1 - Real.exp (-t)) = Real.exp (-t) by ring, Real.log_exp, neg_neg]
      have hval := hp_exp u hu
      change rearrPdf f_s (quantileFunc f' u) = 1 - u at hval
      rw [hqt] at hval; dsimp only [u] at hval; linarith
    -- Therefore `superlevelLen f_s v = -Real.log v` for all `v ∈ (0, 1)`, which is strictly decreasing!
    have hlen_exp : ∀ v ∈ Ioo (0 : ℝ) (supPdf f_s), superlevelLen f_s v = -Real.log v := fun v hv => by
      have hv1 : v ∈ Ioo (0 : ℝ) 1 := hM_fs ▸ hv
      obtain ⟨h1', h2'⟩ := rearrPdf_superlevel_sandwich hfs hv
      have hlog_pos : 0 < -Real.log v := by linarith [Real.log_neg hv1.1 hv1.2]
      apply le_antisymm
      · by_contra hgt; push Not at hgt
        set t := (-Real.log v + superlevelLen f_s v) / 2
        have ht_pos : 0 < t := by dsimp only [t]; linarith
        have ht_mem : t ∈ Ico 0 (superlevelLen f_s v) := ⟨ht_pos.le, by dsimp only [t]; linarith⟩
        have hlt : v < rearrPdf f_s t := h1' ht_mem
        rw [hrearr_exp t ht_pos] at hlt
        have hle : Real.exp (-t) ≤ v := by
          rw [← Real.exp_log hv1.1]; exact Real.exp_le_exp.mpr (by dsimp only [t]; linarith)
        linarith
      · by_contra hlt; push Not at hlt
        set t := (superlevelLen f_s v + (-Real.log v)) / 2
        have ht_pos : 0 < t := by dsimp only [t]; linarith [(superlevel_interval_props hfs hv).2.2.2.2.2.2.2]
        have hgt_v : v < rearrPdf f_s t := by
          rw [hrearr_exp t ht_pos, ← Real.exp_log hv1.1]
          exact Real.exp_lt_exp.mpr (by dsimp only [t]; linarith)
        have hcc := h2' hgt_v
        have hle : t ≤ superlevelLen f_s v := hcc.2
        dsimp only [t] at hle; linarith
    have hstrict : StrictAntiOn (superlevelLen f_s) (Ioo (0 : ℝ) (supPdf f_s)) := fun v₁ hv₁ v₂ hv₂ h12 => by
      rw [hlen_exp v₁ hv₁, hlen_exp v₂ hv₂]
      linarith [Real.log_lt_log hv₁.1 h12]
    obtain ⟨x₀, hshift | hrefl⟩ := hG_rearr_eq (hG_fs1.trans hG'_1.symm) hstrict
    · -- Shift: `pdf1 f_s t = rearrPdf f_s (t - x₀)` a.e. ⇒ `pdf1 f y = oneSidedExpPdf s (s * x₀) y` a.e.!
      refine ⟨s, s * x₀, hs_pos.ne', ?_⟩
      -- Map `t ↦ s * t` (measure-preserving up to nonzero scaling):
      have hscale_ae : ∀ᵐ y : ℝ, pdf1 f_s (y / s) = rearrPdf f_s (y / s - x₀) := by
        rw [ae_iff] at hshift ⊢
        have : {y : ℝ | ¬pdf1 f_s (y / s) = rearrPdf f_s (y / s - x₀)} =
            (fun y : ℝ => s⁻¹ • y) ⁻¹' {t : ℝ | ¬pdf1 f_s t = rearrPdf f_s (t - x₀)} := by
          ext y; simp [div_eq_inv_mul]
        rw [this, Measure.addHaar_preimage_smul volume (inv_ne_zero hs_pos.ne'), hshift, mul_zero]
      filter_upwards [hscale_ae, compl_mem_ae_iff.mpr (Real.volume_singleton (a := s * x₀))] with y hy hne
      have hfs_eq : pdf1 f_s (y / s) = s * pdf1 f y := by
        simp only [f_s, pdf1_scaleDensity, inv_inv, div_inv_eq_mul, div_mul_cancel₀ y hs_pos.ne']
      rw [hfs_eq] at hy
      have hne' : y / s - x₀ ≠ 0 := fun h => hne (by
        have : y / s = x₀ := sub_eq_zero.mp h
        calc y = s * (y / s) := (mul_div_cancel₀ y hs_pos.ne').symm
          _ = s * x₀ := by rw [this])
      have hratio : (y - s * x₀) / s = y / s - x₀ := by field_simp [hs_pos.ne']
      unfold oneSidedExpPdf; rw [hratio, abs_of_pos hs_pos]
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · rw [if_neg (not_le.mpr hlt)]
        have h0 : rearrPdf f_s (y / s - x₀) = 0 := by unfold rearrPdf; rw [if_pos hlt]
        rw [h0] at hy; exact (mul_eq_zero.mp hy).resolve_left hs_pos.ne'
      · rw [hrearr_exp _ hgt] at hy; rw [if_pos hgt.le]
        field_simp [hs_pos.ne'] at hy ⊢; linarith
    · -- Reflection: `pdf1 f_s t = rearrPdf f_s (x₀ - t)` a.e. ⇒ `pdf1 f y = oneSidedExpPdf (-s) (s * x₀) y` a.e.!
      refine ⟨-s, s * x₀, neg_ne_zero.mpr hs_pos.ne', ?_⟩
      have hscale_ae : ∀ᵐ y : ℝ, pdf1 f_s (y / s) = rearrPdf f_s (x₀ - y / s) := by
        rw [ae_iff] at hrefl ⊢
        have : {y : ℝ | ¬pdf1 f_s (y / s) = rearrPdf f_s (x₀ - y / s)} =
            (fun y : ℝ => s⁻¹ • y) ⁻¹' {t : ℝ | ¬pdf1 f_s t = rearrPdf f_s (x₀ - t)} := by
          ext y; simp [div_eq_inv_mul]
        rw [this, Measure.addHaar_preimage_smul volume (inv_ne_zero hs_pos.ne'), hrefl, mul_zero]
      filter_upwards [hscale_ae, compl_mem_ae_iff.mpr (Real.volume_singleton (a := s * x₀))] with y hy hne
      have hfs_eq : pdf1 f_s (y / s) = s * pdf1 f y := by
        simp only [f_s, pdf1_scaleDensity, inv_inv, div_inv_eq_mul, div_mul_cancel₀ y hs_pos.ne']
      rw [hfs_eq] at hy
      have hne' : x₀ - y / s ≠ 0 := fun h => hne (by
        have : y / s = x₀ := (sub_eq_zero.mp h).symm
        calc y = s * (y / s) := (mul_div_cancel₀ y hs_pos.ne').symm
          _ = s * x₀ := by rw [this])
      have hratio : (y - s * x₀) / (-s) = x₀ - y / s := by field_simp [hs_pos.ne']; ring
      unfold oneSidedExpPdf; rw [hratio, abs_neg, abs_of_pos hs_pos]
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · rw [if_neg (not_le.mpr hlt)]
        have h0 : rearrPdf f_s (x₀ - y / s) = 0 := by unfold rearrPdf; rw [if_pos hlt]
        rw [h0] at hy; exact (mul_eq_zero.mp hy).resolve_left hs_pos.ne'
      · rw [hrearr_exp _ hgt] at hy; rw [if_pos hgt.le]
        field_simp [hs_pos.ne'] at hy ⊢; linarith
  · -- Converse: any `oneSidedExpPdf a b` with `a ≠ 0` has `giniMean f = |a| = entropyScale f`!
    rintro ⟨a, b, ha, hae⟩
    have habs : 0 < |a| := abs_pos.mpr ha
    -- Direct change of variables `u = (t - b) / a`:
    have hdiff_exp : diffEntropy f = 1 + Real.log |a| := by
      rw [diffEntropy_eq_integral_pdf1]
      have hcongr : (fun t : ℝ => if pdf1 f t ≤ 0 then 0 else -pdf1 f t * Real.log (pdf1 f t)) =ᵐ[volume]
          fun t => if 0 ≤ (t - b) / a then
            -(|a|⁻¹ * Real.exp (-((t - b) / a))) * Real.log (|a|⁻¹ * Real.exp (-((t - b) / a))) else 0 := by
        filter_upwards [hae] with t ht
        rw [ht]; unfold oneSidedExpPdf
        split_ifs with h1 h2 h2
        · exfalso; exact not_lt.mpr h2 (mul_pos (inv_pos.mpr habs) (Real.exp_pos _))
        · rfl
        · rfl
        · exfalso; exact h2 le_rfl
      rw [integral_congr_ae hcongr]
      -- Substitute `u = (t - b) / a`, i.e., `t = a * u + b`:
      have hsub := integral_comp_affine (fun t => if 0 ≤ (t - b) / a then
        -(|a|⁻¹ * Real.exp (-((t - b) / a))) * Real.log (|a|⁻¹ * Real.exp (-((t - b) / a))) else 0) ha b
      -- Wait: `integral_comp_mul_add g ha b` says `∫ u, g (a * u + b) = |a|⁻¹ * ∫ t, g t`, so `∫ t, g t = |a| * ∫ u, g (a * u + b)`!
      have hval : ∫ t : ℝ, (if 0 ≤ (t - b) / a then
          -(|a|⁻¹ * Real.exp (-((t - b) / a))) * Real.log (|a|⁻¹ * Real.exp (-((t - b) / a))) else 0) =
          ∫ u : ℝ, if 0 ≤ u then Real.exp (-u) * (u + Real.log |a|) else 0 := by
        have h1 : (∫ t : ℝ, if 0 ≤ (t - b) / a then
            -(|a|⁻¹ * Real.exp (-((t - b) / a))) * Real.log (|a|⁻¹ * Real.exp (-((t - b) / a))) else 0) =
            |a| * ∫ u : ℝ, (if 0 ≤ (a * u + b - b) / a then
              -(|a|⁻¹ * Real.exp (-((a * u + b - b) / a))) * Real.log (|a|⁻¹ * Real.exp (-((a * u + b - b) / a))) else 0) := by
          rw [hsub, ← mul_assoc, mul_inv_cancel₀ habs.ne', one_mul]
        rw [h1, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        have hu_eq : (a * u + b - b) / a = u := by rw [add_sub_cancel_right, mul_div_cancel_left₀ _ ha]
        dsimp only; rw [hu_eq]
        split_ifs with hu
        · rw [Real.log_mul (inv_pos.mpr habs).ne' (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
          field_simp [habs.ne']; ring
        · ring
      rw [hval]
      have hset : (fun u : ℝ => if 0 ≤ u then Real.exp (-u) * (u + Real.log |a|) else 0) =
          (Ici (0 : ℝ)).indicator (fun u => Real.exp (-u) * u + Real.log |a| * Real.exp (-u)) := by
        funext u; by_cases hu : 0 ≤ u
        · simp [Set.indicator_of_mem (show u ∈ Ici (0 : ℝ) from hu), hu]; ring
        · simp [Set.indicator_of_notMem (show u ∉ Ici (0 : ℝ) from hu), hu]
      rw [hset, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
      have h1_int : IntegrableOn (fun u => Real.exp (-u) * u) (Ioi (0 : ℝ)) volume := by
        have h0 := integrableOn_exp_mul_Ioi (a := -1 / 2) (by norm_num : (-1 / 2 : ℝ) < 0) 0
        refine (h0.const_mul 2).mono' ((Real.continuous_exp.comp continuous_neg).mul continuous_id).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (show 0 < u from hu).le)]
        have hle : u ≤ 2 * Real.exp (u / 2) := by
          have := Real.add_one_le_exp (u / 2); linarith
        have hexp_eq : Real.exp (-u) * Real.exp (u / 2) = Real.exp (-1 / 2 * u) := by
          rw [← Real.exp_add]; congr 1; ring
        nlinarith [Real.exp_pos (-u)]
      have h2_int : IntegrableOn (fun u => Real.log |a| * Real.exp (-u)) (Ioi (0 : ℝ)) volume :=
        (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0 |>.congr_fun (fun u _ => by ring_nf) measurableSet_Ioi).const_mul _
      rw [integral_add h1_int h2_int, integral_const_mul]
      have hexp1 : ∫ u in Ioi (0 : ℝ), Real.exp (-u) = 1 := by
        have h := integral_exp_mul_Ioi (a := -1) (by norm_num : (-1 : ℝ) < 0) 0
        simp only [neg_mul, one_mul, mul_zero, Real.exp_zero, div_neg, div_one, neg_neg] at h
        exact h
      have hxe1 : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u = 1 := by
        have hd : ∀ u ∈ Ici (0 : ℝ), HasDerivAt (fun u => -(u + 1) * Real.exp (-u)) (Real.exp (-u) * u) u := fun u _ => by
          have h1 : HasDerivAt (fun u : ℝ => -(u + 1)) (-1) u :=
            ((hasDerivAt_id u).add_const (1 : ℝ)).neg
          have h2 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-u)) u :=
            ((hasDerivAt_id u).neg.exp).congr_deriv (by simp)
          exact (h1.mul h2).congr_deriv (by ring)
        have hlim : Tendsto (fun u : ℝ => -(u + 1) * Real.exp (-u)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun u : ℝ => u * Real.exp (-u)) atTop (𝓝 0) := by
            have := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
            simpa using this
          have h2 : Tendsto (fun u : ℝ => Real.exp (-u)) atTop (𝓝 0) :=
            Real.tendsto_exp_neg_atTop_nhds_zero
          have h3 := (h1.add h2).neg
          simp only [add_zero, neg_zero] at h3
          exact h3.congr (fun u => by ring)
        have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd h1_int hlim
        simp only [zero_add, neg_zero, Real.exp_zero, mul_one, zero_sub, neg_neg] at hftc
        exact hftc
      rw [hxe1, hexp1, mul_one]
    have hs_eq : s = |a| := by
      dsimp only [s]; unfold entropyScale
      rw [hdiff_exp, show 1 + Real.log |a| - 1 = Real.log |a| by ring, Real.exp_log habs]
    -- Compute `giniMean f = |a|` by the same substitution `u = (x - b)/a, v = (y - b)/a`:
    have hG_eq : giniMean f = |a| := by
      unfold giniMean
      have hinner : ∀ x : ℝ, (∫ y : ℝ, |x - y| * pdf1 f x * pdf1 f y) =
          pdf1 f x * ∫ y : ℝ, |x - y| * oneSidedExpPdf a b y := fun x => by
        have h1 : (fun y : ℝ => |x - y| * pdf1 f x * pdf1 f y) =ᵐ[volume]
            fun y => pdf1 f x * (|x - y| * oneSidedExpPdf a b y) := by
          filter_upwards [hae] with y hy; rw [hy]; ring
        rw [integral_congr_ae h1, integral_const_mul]
      simp_rw [hinner]
      have houter : (fun x : ℝ => pdf1 f x * ∫ y : ℝ, |x - y| * oneSidedExpPdf a b y) =ᵐ[volume]
          fun x => oneSidedExpPdf a b x * ∫ y : ℝ, |x - y| * oneSidedExpPdf a b y := by
        filter_upwards [hae] with x hx; rw [hx]
      rw [integral_congr_ae houter]
      -- Substitute `x = a * u + b` and `y = a * v + b`:
      have hsub_y : ∀ u : ℝ, (∫ y : ℝ, |a * u + b - y| * oneSidedExpPdf a b y) =
          |a| * ∫ v in Ioi (0 : ℝ), |u - v| * Real.exp (-v) := fun u => by
        have hsy := integral_comp_affine (fun y => |a * u + b - y| * oneSidedExpPdf a b y) ha b
        have h1 : (∫ y : ℝ, |a * u + b - y| * oneSidedExpPdf a b y) =
            |a| * ∫ v : ℝ, |a * u + b - (a * v + b)| * oneSidedExpPdf a b (a * v + b) := by
          rw [hsy, ← mul_assoc, mul_inv_cancel₀ habs.ne', one_mul]
        rw [h1]
        have h2 : (fun v : ℝ => |a * u + b - (a * v + b)| * oneSidedExpPdf a b (a * v + b)) =
            (Ici (0 : ℝ)).indicator (fun v => |u - v| * Real.exp (-v)) := by
          funext v; unfold oneSidedExpPdf
          have hv_eq : (a * v + b - b) / a = v := by rw [add_sub_cancel_right, mul_div_cancel_left₀ _ ha]
          have habs_uv : |a * u + b - (a * v + b)| = |a| * |u - v| := by
            rw [← abs_mul]; congr 1; ring
          rw [hv_eq, habs_uv]
          by_cases hv : 0 ≤ v
          · simp [hv]; field_simp [habs.ne']
          · simp [hv]
        rw [h2, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
      have hsx := integral_comp_affine
        (fun x => oneSidedExpPdf a b x * ∫ y : ℝ, |x - y| * oneSidedExpPdf a b y) ha b
      have h1 : (∫ x : ℝ, oneSidedExpPdf a b x * ∫ y : ℝ, |x - y| * oneSidedExpPdf a b y) =
          |a| * ∫ u : ℝ, oneSidedExpPdf a b (a * u + b) * ∫ y : ℝ, |a * u + b - y| * oneSidedExpPdf a b y := by
        rw [hsx, ← mul_assoc, mul_inv_cancel₀ habs.ne', one_mul]
      rw [h1]
      simp_rw [hsub_y]
      have h2 : (fun u : ℝ => oneSidedExpPdf a b (a * u + b) * (|a| * ∫ v in Ioi (0 : ℝ), |u - v| * Real.exp (-v))) =
          (Ici (0 : ℝ)).indicator (fun u => Real.exp (-u) * ∫ v in Ioi (0 : ℝ), |u - v| * Real.exp (-v)) := by
        funext u; unfold oneSidedExpPdf
        have hu_eq : (a * u + b - b) / a = u := by rw [add_sub_cancel_right, mul_div_cancel_left₀ _ ha]
        rw [hu_eq]
        by_cases hu : 0 ≤ u
        · simp [hu]; field_simp [habs.ne']
        · simp [hu]
      rw [h2, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
      -- Now evaluate `∫ u in Ioi 0, exp (-u) * ∫ v in Ioi 0, |u - v| * exp (-v) = 1`:
      have hinner_eval : ∀ u ∈ Ioi (0 : ℝ),
          (∫ v in Ioi (0 : ℝ), |u - v| * Real.exp (-v)) = u - 1 + 2 * Real.exp (-u) := fun u hu => by
        have hhu : 0 < u := hu
        have hint_v : IntegrableOn (fun v => |u - v| * Real.exp (-v)) (Ioi (0 : ℝ)) volume := by
          have h0 := integrableOn_exp_mul_Ioi (a := -1 / 2) (by norm_num : (-1 / 2 : ℝ) < 0) 0
          refine (h0.const_mul (u + 2)).mono'
            ((continuous_abs.comp (continuous_const.sub continuous_id)).mul (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
          rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
          have htri : |u - v| ≤ u + v := by
            calc |u - v| ≤ |u| + |v| := abs_sub u v
              _ = u + v := by rw [abs_of_pos hhu, abs_of_pos (show 0 < v from hv)]
          have hv2 : v ≤ 2 * Real.exp (v / 2) := by linarith [Real.add_one_le_exp (v / 2)]
          have h1e : (1 : ℝ) ≤ Real.exp (v / 2) := Real.one_le_exp (by linarith [show 0 < v from hv])
          have hexp_eq : Real.exp (-v) * Real.exp (v / 2) = Real.exp (-1 / 2 * v) := by
            rw [← Real.exp_add]; congr 1; ring
          have hle1 : |u - v| ≤ (u + 2) * Real.exp (v / 2) := by
            nlinarith [Real.exp_pos (v / 2), hhu]
          calc |u - v| * Real.exp (-v) ≤ (u + 2) * Real.exp (v / 2) * Real.exp (-v) :=
                mul_le_mul_of_nonneg_right hle1 (Real.exp_pos _).le
            _ = (u + 2) * (Real.exp (-v) * Real.exp (v / 2)) := by ring
            _ = (u + 2) * Real.exp (-1 / 2 * v) := by rw [hexp_eq]
        have hsplit : Ioi (0 : ℝ) = Ioc 0 u ∪ Ioi u := (Ioc_union_Ioi_eq_Ioi hhu.le).symm
        rw [hsplit, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          (hint_v.mono_set (Ioc_subset_Ioi_self)) (hint_v.mono_set (Ioi_subset_Ioi hhu.le))]
        have hL : ∫ v in Ioc 0 u, |u - v| * Real.exp (-v) = u - 1 + Real.exp (-u) := by
          rw [← intervalIntegral.integral_of_le hhu.le]
          have hcongr : ∫ v in (0 : ℝ)..u, |u - v| * Real.exp (-v) = ∫ v in (0 : ℝ)..u, (u - v) * Real.exp (-v) := by
            refine intervalIntegral.integral_congr fun v hv => ?_
            rw [Set.uIcc_of_le hhu.le] at hv; rw [abs_of_nonneg (by linarith [hv.2])]
          rw [hcongr]
          have hd : ∀ v ∈ Set.uIcc 0 u,
              HasDerivAt (fun v => (v - u + 1) * Real.exp (-v)) ((u - v) * Real.exp (-v)) v := fun v _ => by
            have h1 : HasDerivAt (fun v : ℝ => v - u + 1) 1 v :=
              ((hasDerivAt_id v).sub_const u).add_const (1 : ℝ)
            have h2 : HasDerivAt (fun v : ℝ => Real.exp (-v)) (-Real.exp (-v)) v :=
              ((hasDerivAt_id v).neg.exp).congr_deriv (by simp)
            exact (h1.mul h2).congr_deriv (by ring)
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            (((continuous_const.sub continuous_id).mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable _ _)]
          simp [Real.exp_zero]; ring
        have hR : ∫ v in Ioi u, |u - v| * Real.exp (-v) = Real.exp (-u) := by
          have hcongr : ∫ v in Ioi u, |u - v| * Real.exp (-v) = ∫ v in Ioi u, (v - u) * Real.exp (-v) :=
            setIntegral_congr_fun measurableSet_Ioi fun v hv => by
              rw [abs_of_neg (by linarith [show u < v from hv])]; ring
          rw [hcongr]
          have hint_R : IntegrableOn (fun v => (v - u) * Real.exp (-v)) (Ioi u) volume :=
            (hint_v.mono_set (Ioi_subset_Ioi hhu.le)).congr_fun (fun v hv => by
              dsimp only; rw [abs_of_neg (by linarith [show u < v from hv])]; ring) measurableSet_Ioi
          have hd : ∀ v ∈ Ici u,
              HasDerivAt (fun v => -(v - u + 1) * Real.exp (-v)) ((v - u) * Real.exp (-v)) v := fun v _ => by
            have h1 : HasDerivAt (fun v : ℝ => -(v - u + 1)) (-1) v :=
              (((hasDerivAt_id v).sub_const u).add_const (1 : ℝ)).neg
            have h2 : HasDerivAt (fun v : ℝ => Real.exp (-v)) (-Real.exp (-v)) v :=
              ((hasDerivAt_id v).neg.exp).congr_deriv (by simp)
            exact (h1.mul h2).congr_deriv (by ring)
          have hlim : Tendsto (fun v : ℝ => -(v - u + 1) * Real.exp (-v)) atTop (𝓝 0) := by
            have h1 : Tendsto (fun v : ℝ => v * Real.exp (-v)) atTop (𝓝 0) := by
              simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
            have h2 : Tendsto (fun v : ℝ => (1 - u) * Real.exp (-v)) atTop (𝓝 0) := by
              simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (1 - u)
            have h3 := (h1.add h2).neg
            simp only [add_zero, neg_zero] at h3
            exact h3.congr (fun v => by ring)
          have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint_R hlim
          simp only [sub_self, zero_add, zero_sub] at hftc
          linarith [hftc]
        rw [hL, hR]; ring
      rw [setIntegral_congr_fun measurableSet_Ioi fun u hu => by rw [hinner_eval u hu]]
      have htot : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * (u - 1 + 2 * Real.exp (-u)) = 1 := by
        have hint_tot : IntegrableOn (fun u => Real.exp (-u) * (u - 1 + 2 * Real.exp (-u))) (Ioi (0 : ℝ)) volume := by
          have h0 := integrableOn_exp_mul_Ioi (a := -1 / 2) (by norm_num : (-1 / 2 : ℝ) < 0) 0
          refine (h0.const_mul 5).mono'
            ((Real.continuous_exp.comp continuous_neg).mul
              ((continuous_id.sub continuous_const).add (continuous_const.mul (Real.continuous_exp.comp continuous_neg)))).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          have hu0 : 0 < u := hu
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-u))]
          have he1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          have habs_b : |u - 1 + 2 * Real.exp (-u)| ≤ u + 3 := by
            calc |u - 1 + 2 * Real.exp (-u)| ≤ |u - 1| + |2 * Real.exp (-u)| := abs_add_le _ _
              _ ≤ u + 1 + 2 := by
                  have h1 : |u - 1| ≤ u + 1 := by
                    calc |u - 1| ≤ |u| + |1| := abs_sub u 1
                      _ = u + 1 := by rw [abs_of_pos hu0, abs_one]
                  rw [abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.exp (-u))]; linarith
              _ = u + 3 := by ring
          have hu2 : u ≤ 2 * Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
          have h1e : (1 : ℝ) ≤ Real.exp (u / 2) := Real.one_le_exp (by linarith)
          have hexp_eq : Real.exp (-u) * Real.exp (u / 2) = Real.exp (-1 / 2 * u) := by
            rw [← Real.exp_add]; congr 1; ring
          nlinarith [Real.exp_pos (-u)]
        have hd : ∀ u ∈ Ici (0 : ℝ),
            HasDerivAt (fun u => -u * Real.exp (-u) - Real.exp (-2 * u))
              (Real.exp (-u) * (u - 1 + 2 * Real.exp (-u))) u := fun u _ => by
          have h1 : HasDerivAt (fun u : ℝ => -u) (-1) u := (hasDerivAt_id u).neg
          have h2 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-u)) u :=
            ((hasDerivAt_id u).neg.exp).congr_deriv (by simp)
          have h3 : HasDerivAt (fun u : ℝ => Real.exp (-2 * u)) (-2 * Real.exp (-2 * u)) u :=
            (((hasDerivAt_id u).const_mul (-2 : ℝ)).exp).congr_deriv (by simp; ring)
          have h4 := (h1.mul h2).sub h3
          refine h4.congr_deriv ?_
          have hsq : Real.exp (-2 * u) = Real.exp (-u) * Real.exp (-u) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hsq]; ring
        have hlim : Tendsto (fun u : ℝ => -u * Real.exp (-u) - Real.exp (-2 * u)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun u : ℝ => -u * Real.exp (-u)) atTop (𝓝 0) := by
            have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).neg
            simpa using this
          have h2 : Tendsto (fun u : ℝ => Real.exp (-2 * u)) atTop (𝓝 0) := by
            have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
            exact h.congr (fun u => by dsimp only [Function.comp_apply, id_eq]; congr 1; ring)
          simpa using h1.sub h2
        have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint_tot hlim
        simp only [neg_zero, zero_mul, mul_zero, Real.exp_zero, zero_sub, neg_neg] at hftc
        exact hftc
      rw [htot, mul_one]
    rw [hG_eq, hs_eq]

end InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstant

