import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthGaussianThreshold
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.TwoPointFull

/-!
# First-order convergence of the Poisson endpoint weight

At equal weights, the endpoint divergence difference is of order (b^{-1}): the
Gaussian values cancel by symmetry and the first-order coefficient is bounded on
compact sets of widths. Uniform binary weight curvature converts this into a rate
for the stationary weight on compact sets of strictly positive widths.
-/

open MeasureTheory

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private lemma symBinaryCorrection_endpoint_bounded {A : ℝ} (hA : 0 ≤ A) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {a : ℝ}, 0 ≤ a → a ≤ A → |symBinaryCorrection a a| ≤ M := by
  let M : ℝ := 256 * (A + 1) ^ 6
  let B : ℝ := A ^ 3 / 6 + (A ^ 2 / 4) * (A + M) + (A / 2) * M + M / 6
  have hM : 0 ≤ M := by unfold M; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B, hB, fun {a} ha haA => ?_⟩
  let L : ℝ → ℝ := fun x => Real.log (Real.cosh (a * x))
  let F : ℝ → ℝ := fun v => a * v - a ^ 2 / 2 - L v + a ^ 2 / 2
  let J : ℝ → ℝ := fun v => (a ^ 3 / 12 - a ^ 2 * v / 4) -
    (a ^ 3 / 12 * Real.tanh (a * v) - a ^ 2 * v / 4)
  have hLcd : ContDiff ℝ 6 L := (log_cosh_contDiff_bounds a).1
  have hLbd (j : ℕ) (hj₁ : 1 ≤ j) (hj₆ : j ≤ 6) (v : ℝ) :
      |iteratedDeriv j L v| ≤ M := calc
    _ ≤ 256 * (|a| + 1) ^ 6 := (log_cosh_contDiff_bounds a).2 j hj₁ hj₆ v
    _ ≤ M := by
      unfold M
      rw [abs_of_nonneg ha]
      gcongr
  have hL₁cd : ContDiff ℝ 5 (deriv L) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((5 : ℕ) + 1) L from hLcd)).2.2
  have hF₁ : deriv F = fun v => a - deriv L v := by
    funext v
    have ha' : HasDerivAt (fun v : ℝ => a * v - a ^ 2 / 2) a v := by
      simpa only [id_eq, mul_one] using
        ((hasDerivAt_id v).const_mul a).sub_const (a ^ 2 / 2)
    exact ((ha'.sub (hLcd.differentiable (by norm_num) v).hasDerivAt).add_const _).deriv
  have hF₂ : iteratedDeriv 2 F = -(iteratedDeriv 2 L) := by
    funext v
    rw [show (2 : ℕ) = 1 + 1 by decide]
    simp only [iteratedDeriv_succ (n := 1), iteratedDeriv_one, Pi.neg_apply, hF₁]
    exact ((hL₁cd.differentiable (by norm_num) v).hasDerivAt.const_sub a).deriv
  have hF₃ : iteratedDeriv 3 F = -(iteratedDeriv 3 L) := by
    funext v
    rw [show (3 : ℕ) = 2 + 1 by decide]
    simp only [iteratedDeriv_succ (n := 2), hF₂, deriv.neg, Pi.neg_apply]
  have hF₁bd (v : ℝ) : |deriv F v| ≤ A + M := by
    rw [hF₁]
    have h := hLbd 1 le_rfl (by norm_num) v
    rw [iteratedDeriv_one] at h
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg ha]; linarith)
  have hJbd (v : ℝ) : |J v| ≤ A ^ 3 / 6 := by
    have heq : J v = a ^ 3 / 12 - a ^ 3 / 12 * Real.tanh (a * v) := by unfold J; ring
    rw [heq]
    have ha₃ : a ^ 3 ≤ A ^ 3 := pow_le_pow_left₀ ha haA 3
    have hmul := mul_le_mul_of_nonneg_left (Real.abs_tanh_lt_one (a * v)).le
      (by positivity : 0 ≤ a ^ 3 / 12)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ a ^ 3 / 12)]
    linarith
  let K : ℝ → ℝ := fun v =>
    J v + (a ^ 2 / 4) * deriv F v + (a / 2) * iteratedDeriv 2 F v +
      (1 / 6 : ℝ) * iteratedDeriv 3 F v
  have hK (v : ℝ) : |K v| ≤ B := by
    have h₂ : |iteratedDeriv 2 F v| ≤ M := by
      rw [hF₂, Pi.neg_apply, abs_neg]
      exact hLbd 2 (by norm_num) (by norm_num) v
    have h₃ : |iteratedDeriv 3 F v| ≤ M := by
      rw [hF₃, Pi.neg_apply, abs_neg]
      exact hLbd 3 (by norm_num) (by norm_num) v
    have ha₂ := pow_le_pow_left₀ ha haA 2
    unfold K
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)) le_rfl) |>.trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a ^ 2 / 4),
      abs_of_nonneg (by positivity : 0 ≤ a / 2), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
    unfold B
    have hfirst := mul_le_mul (show a ^ 2 / 4 ≤ A ^ 2 / 4 by linarith) (hF₁bd v)
      (abs_nonneg _) (by positivity : 0 ≤ A ^ 2 / 4)
    have hsecond := mul_le_mul (show a / 2 ≤ A / 2 by linarith) h₂
      (abs_nonneg _) (by positivity : 0 ≤ A / 2)
    have hthird : 1 / 6 * |iteratedDeriv 3 F v| ≤ M / 6 := by linarith
    exact add_le_add (add_le_add (add_le_add (hJbd v) hfirst) hsecond) hthird
  have hg : Integrable (fun z : ℝ => B * gaussPdf z) volume := by
    exact (by simpa only [sub_zero] using integrable_gaussPdf_shift 0 :
      Integrable gaussPdf volume).const_mul B
  change |∫ z : ℝ, gaussPdf z * K (a + z)| ≤ B
  calc
    _ ≤ ∫ z : ℝ, |gaussPdf z * K (a + z)| := abs_integral_le_integral_abs
    _ ≤ ∫ z : ℝ, B * gaussPdf z := integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ => abs_nonneg _) hg
      (Filter.Eventually.of_forall fun z => by
        change |gaussPdf z * K (a + z)| ≤ B * gaussPdf z
        rw [abs_mul, abs_of_pos (gaussPdf_pos z), mul_comm B]
        exact mul_le_mul_of_nonneg_left (hK _) (gaussPdf_pos z).le)
    _ = B := by rw [integral_const_mul, integral_gaussPdf_eq_one, mul_one]

/-- The endpoint KKT difference at equal weights is uniformly (O(b^{-1})). -/
theorem centered_poisson_binary_equal_weight_endpoint_difference {A : ℝ} (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : ℝ}, 0 ≤ a → a ≤ A → 2 * A + 2 ≤ b →
      |poissonKL ((b + a) ^ 2) (twoPointQ (b ^ 2) (2 * b * a + a ^ 2) (1 / 2)) -
        poissonKL (b ^ 2) (twoPointQ (b ^ 2) (2 * b * a + a ^ 2) (1 / 2))| ≤ C / b := by
  obtain ⟨M, hM, hbnd⟩ := symBinaryCorrection_endpoint_bounded hA
  obtain ⟨C, hC, hexp⟩ := poisson_binary_divergence_expansion hA
  refine ⟨2 * C + 2 * M, by positivity, fun {a b} ha haA hb => ?_⟩
  let r := b + a / 2
  have hr : 2 * A + 2 ≤ r := by unfold r; linarith
  have hrb : b ≤ r := by unfold r; linarith
  have hb₀ : 0 < b := by linarith
  have hr₀ : 0 < r := hb₀.trans_le hrb
  have hpos := hexp (r := r) (t := a) ha haA (by rwa [abs_of_nonneg ha]) hr
  have hneg := hexp (r := r) (t := -a) ha haA (by rwa [abs_neg, abs_of_nonneg ha]) hr
  rw [symBinaryGaussDiv_neg, symBinaryCorrection_odd] at hneg
  have hdiff : |symBinaryPoissonDiv r a a - symBinaryPoissonDiv r a (-a) -
      2 * r⁻¹ * symBinaryCorrection a a| ≤ 2 * C / r ^ 2 := by
    have heq : symBinaryPoissonDiv r a a - symBinaryPoissonDiv r a (-a) -
        2 * r⁻¹ * symBinaryCorrection a a =
      (symBinaryPoissonDiv r a a - (symBinaryGaussDiv a a + r⁻¹ * symBinaryCorrection a a)) -
        (symBinaryPoissonDiv r a (-a) - (symBinaryGaussDiv a a + r⁻¹ * -symBinaryCorrection a a)) := by ring
    rw [heq]
    rw [show 2 * C / r ^ 2 = C / r ^ 2 + C / r ^ 2 by ring]
    exact (abs_sub _ _).trans (add_le_add hpos hneg)
  have he : |symBinaryPoissonDiv r a a - symBinaryPoissonDiv r a (-a)| ≤
      (2 * C + 2 * M) / b := by
    have hr₁ : r ≤ r ^ 2 := by nlinarith [mul_nonneg (show 0 ≤ r - 1 by linarith) hr₀.le]
    have hC' := div_le_div_of_nonneg_left (show 0 ≤ 2 * C by positivity) hb₀ (hrb.trans hr₁)
    have hM' := div_le_div_of_nonneg_left (show 0 ≤ 2 * M by positivity) hb₀ hrb
    have hK : |2 * r⁻¹ * symBinaryCorrection a a| ≤ 2 * M / r := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * r⁻¹)]
      simpa only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        mul_le_mul_of_nonneg_left (hbnd ha haA) (show 0 ≤ 2 * r⁻¹ by positivity)
    have htriangle : |symBinaryPoissonDiv r a a - symBinaryPoissonDiv r a (-a)| ≤
        |symBinaryPoissonDiv r a a - symBinaryPoissonDiv r a (-a) -
          2 * r⁻¹ * symBinaryCorrection a a| + |2 * r⁻¹ * symBinaryCorrection a a| := by
      simpa only [sub_add_cancel] using abs_add_le
        (symBinaryPoissonDiv r a a - symBinaryPoissonDiv r a (-a) -
          2 * r⁻¹ * symBinaryCorrection a a) (2 * r⁻¹ * symBinaryCorrection a a)
    rw [add_div]
    linarith
  have hQ : symBinaryPoissonQ r a = twoPointQ (b ^ 2) (2 * b * a + a ^ 2) (1 / 2) := by
    funext y
    have h₁ : r + a / 2 = b + a := by unfold r; ring
    have h₂ : r - a / 2 = b := by unfold r; ring
    have h₃ : b ^ 2 + (2 * b * a + a ^ 2) = (b + a) ^ 2 := by ring
    unfold symBinaryPoissonQ twoPointQ
    rw [h₁, h₂, h₃]
    ring
  unfold symBinaryPoissonDiv at he
  have h₁ : r + a / 2 = b + a := by unfold r; ring
  have h₂ : r + -a / 2 = b := by unfold r; ring
  rwa [h₁, h₂, hQ] at he

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  let thm := ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centered_poisson_binary_equal_weight_endpoint_difference
  let axioms ← Lean.collectAxioms thm
  let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
  unless unexpected.isEmpty do
    throwError "{thm} depends on non-standard axioms: {unexpected}"
