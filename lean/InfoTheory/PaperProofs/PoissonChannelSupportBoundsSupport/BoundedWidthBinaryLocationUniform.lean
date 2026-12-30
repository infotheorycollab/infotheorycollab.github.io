import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryLocation
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthCenteredLogOdds

/-!
# Uniform central derivative estimate for the binary Poisson divergence

A forward difference at the central row is an affine Gaussian-odd term plus
a uniformly controlled quadratic remainder. A weight displacement of order
(b^{-1}) adds only the same order to the centered derivative.
-/

open Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private lemma poisson_expectation_bounded {u C : ℝ} {f : ℕ → ℝ} (hu : 0 ≤ u)
    (hf : ∀ n, |f n| ≤ C) :
    Summable (fun n => poissonPmf u n * f n) ∧
      |∑' n, poissonPmf u n * f n| ≤ C := by
  have hs := poissonPmf_hasSum_one hu
  have hdom := hs.mul_right C
  have hle (n : ℕ) : ‖poissonPmf u n * f n‖ ≤ poissonPmf u n * C := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonPmf_nonneg hu n)]
    exact mul_le_mul_of_nonneg_left (hf n) (poissonPmf_nonneg hu n)
  have h := hdom.summable.of_norm_bounded hle
  refine ⟨h, ?_⟩
  calc
    _ ≤ ∑' n, ‖poissonPmf u n * f n‖ := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm h.norm
    _ ≤ ∑' n, poissonPmf u n * C := Summable.tsum_le_tsum hle h.norm hdom.summable
    _ = C := by rw [hdom.tsum_eq, one_mul]

/-- A change in binary weight on the middle half of the probability interval
controls the displacement of its log odds. -/
theorem half_log_binary_weight_ratio_le {p : ℝ} (hp : p ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    |Real.log (p / (1 - p)) / 2| ≤ 4 * |p - 1 / 2| := by
  have hp₀ : 0 < p := by linarith [hp.1]
  have hp₁ : 0 < 1 - p := by linarith [hp.2]
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hp₀ hp₁)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hp₁ hp₀)
  rw [← inv_div, Real.log_inv, inv_div] at h₂
  have hp' : (1 / 4 : ℝ) ≤ 1 - p := by linarith [hp.2]
  have hpos (q : ℝ) (hq : (1 / 4 : ℝ) ≤ q) : 0 < q := by linarith
  have K (q : ℝ) (hq : (1 / 4 : ℝ) ≤ q) :
      2 * |p - 1 / 2| / q ≤ 8 * |p - 1 / 2| := by
    exact (div_le_iff₀ (hpos q hq)).2
      (by nlinarith [mul_nonneg (sub_nonneg.mpr hq) (abs_nonneg (p - 1 / 2))])
  rw [show p / (1 - p) - 1 = (2 * (p - 1 / 2)) / (1 - p) by field_simp [hp₁.ne']; ring] at h₁
  rw [show (1 - p) / p - 1 = -(2 * (p - 1 / 2)) / p by field_simp [hp₀.ne']; ring] at h₂
  have hnum₁ : 2 * (p - 1 / 2) ≤ 2 * |p - 1 / 2| := by linarith [le_abs_self (p - 1 / 2)]
  have hnum₂ : -(2 * (p - 1 / 2)) ≤ 2 * |p - 1 / 2| := by linarith [neg_abs_le (p - 1 / 2)]
  have h₁' := h₁.trans (div_le_div_of_nonneg_right hnum₁ hp₁.le)
  have h₂' := h₂.trans (div_le_div_of_nonneg_right hnum₂ hp₀.le)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  exact abs_le.mpr ⟨by linarith [h₂'.trans (K p hp.1)], by linarith [h₁'.trans (K (1 - p) hp')]⟩

/-- Uniform order-(b^{-1}) bound for the center derivative at a weight within order
(b^{-1}) of equal weights. -/
theorem centered_poisson_binary_gap_derivative_rate {a₀ A D : ℝ} (ha₀ : 0 < a₀)
    (haA : a₀ ≤ A) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b p : ℝ}, a ∈ Icc a₀ A → 2 * A + 2 ≤ b →
      p ∈ Icc (1 / 4 : ℝ) (3 / 4) → |p - 1 / 2| ≤ D / b →
      let r := b + a / 2
      |deriv (fun t => poissonKL ((r + t / 2) ^ 2)
        (twoPointQ (b ^ 2) (2 * b * a + a ^ 2) p)) 0| ≤ C / b := by
  have hA : 0 ≤ A := ha₀.le.trans haA
  obtain ⟨K, hK, hskew⟩ := poisson_centered_endpoint_skew_expectation_le hA
  let C₀ := K / a₀ + 4 * D
  have hC₀ : 0 ≤ C₀ := by unfold C₀; positivity
  refine ⟨2 * A ^ 2 + 2 * A * C₀, by positivity, fun {a b p} ha hb hp hnear => ?_⟩
  let r := b + a / 2
  let P := 2 * b * a + a ^ 2
  let α := twoPointAlpha (b ^ 2) P
  let ρ := Real.log (p / (1 - p)) / 2
  let u := poissonPmf (r ^ 2)
  let w := fun y : ℕ => centeredPoissonHalfLogOdds r a y + ρ
  let ψ := twoPointPsi (b ^ 2) P p
  have ha' : 0 < a := ha₀.trans_le ha.1
  have hb' : 0 < b := by linarith
  have hrb : b ≤ r := by unfold r; linarith
  have hr : 0 < r := hb'.trans_le hrb
  have hrA : 2 * A + 2 ≤ r := hb.trans hrb
  have hp₀ : 0 < p := by linarith [hp.1]
  have hp₁ : p < 1 := by linarith [hp.2]
  have hα : α = 2 * Real.log (1 + a / b) := by
    unfold α P twoPointAlpha
    rw [show 1 + (2 * b * a + a ^ 2) / b ^ 2 = (1 + a / b) ^ 2 by field_simp [hb'.ne']; ring,
      Real.log_pow]
    norm_num
  have hα₀ : 0 ≤ α := by
    rw [hα]
    have h := Real.log_nonneg (le_add_of_nonneg_right (div_nonneg ha'.le hb'.le))
    linarith
  have hα₁ : α ≤ 2 * A / b := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 + a / b by positivity)
    rw [add_sub_cancel_left] at h
    rw [hα]
    calc
      _ ≤ 2 * (a / b) := by linarith
      _ = 2 * a / b := by ring
      _ ≤ _ := by gcongr; exact ha.2
  have hαr : r * α / 2 ≤ 2 * A := by
    have hr' : r ≤ 2 * b := by unfold r; linarith [ha.2]
    calc
      _ ≤ (2 * b) * (2 * A / b) / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul hr' hα₁ hα₀ (by positivity)) (by norm_num)
      _ = _ := by field_simp [hb'.ne']
  have hρ : |ρ| ≤ (4 * D) / b :=
    (half_log_binary_weight_ratio_le hp).trans (by rw [mul_div_assoc]; gcongr)
  have hskew₀ : |∑' y : ℕ, u y * Real.tanh (centeredPoissonHalfLogOdds r a y)| ≤
      (K / a₀) / b := by
    have h := hskew ha'.le ha.2 hrA
    change |∑' y : ℕ, u y * (a * Real.tanh (centeredPoissonHalfLogOdds r a y))| ≤ _ at h
    have heq : (∑' y : ℕ, u y * (a * Real.tanh (centeredPoissonHalfLogOdds r a y))) =
        a * (∑' y : ℕ, u y * Real.tanh (centeredPoissonHalfLogOdds r a y)) := by
      rw [← tsum_mul_left]
      congr 1
      funext y
      ring
    rw [heq, abs_mul, abs_of_pos ha'] at h
    calc
      _ ≤ (K / r) / a := (le_div_iff₀ ha').2 (by linarith)
      _ ≤ (K / r) / a₀ := div_le_div_of_nonneg_left (div_nonneg hK hr.le) ha₀ ha.1
      _ = (K / a₀) / r := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (div_nonneg hK ha₀.le) hb' hrb
  have htsum (z : ℕ → ℝ) : Summable (fun y => u y * Real.tanh (z y)) :=
    (poisson_expectation_bounded (sq_nonneg r) (fun y => (Real.abs_tanh_lt_one (z y)).le)).1
  have hdiff := (poisson_expectation_bounded (sq_nonneg r)
    (f := fun y => Real.tanh (w y) - Real.tanh (centeredPoissonHalfLogOdds r a y))
    (C := |ρ|) (fun y => by
      refine (tanh_abs_sub_le _ _).trans ?_
      unfold w
      rw [add_sub_cancel_left])).2
  have hW : |∑' y : ℕ, u y * Real.tanh (w y)| ≤ C₀ / b := by
    simp_rw [mul_sub] at hdiff
    rw [Summable.tsum_sub (htsum w) (htsum (centeredPoissonHalfLogOdds r a))] at hdiff
    rw [show (∑' y : ℕ, u y * Real.tanh (w y)) =
        ((∑' y : ℕ, u y * Real.tanh (w y)) -
          ∑' y : ℕ, u y * Real.tanh (centeredPoissonHalfLogOdds r a y)) +
          ∑' y : ℕ, u y * Real.tanh (centeredPoissonHalfLogOdds r a y) by ring]
    unfold C₀
    rw [add_div]
    exact (abs_add_le _ _).trans (by linarith)
  let err := fun y : ℕ => ψ (y + 1) - ψ y - α * (1 + Real.tanh (w y)) / 2
  have he (y : ℕ) : |err y| ≤ α ^ 2 / 8 := by
    have hf := binary_log_mixture_forward_difference (x := -P + α * (y : ℝ)) (δ := α) hp₀ hp₁
    have hcenter : -P + α * (y : ℝ) = 2 * centeredPoissonHalfLogOdds r a y := by
      simpa only [zero_sub] using centeredPoissonHalfLogOdds_eq_binaryAlpha ha'.le hb' y
    have hshift : -P + α * (y : ℝ) + α = -P + α * ((y + 1 : ℕ) : ℝ) := by push_cast; ring
    dsimp only at hf
    unfold err ψ twoPointPsi w ρ
    change |Real.log (1 - p + p * Real.exp (-P + α * ((y + 1 : ℕ) : ℝ))) -
      Real.log (1 - p + p * Real.exp (-P + α * (y : ℝ))) -
      α * (1 + Real.tanh (centeredPoissonHalfLogOdds r a y + Real.log (p / (1 - p)) / 2)) / 2| ≤ _
    rw [← hshift, show centeredPoissonHalfLogOdds r a y + Real.log (p / (1 - p)) / 2 =
      (-P + α * (y : ℝ) + Real.log (p / (1 - p))) / 2 by rw [hcenter]; ring]
    exact hf
  have hEs := poisson_expectation_bounded (sq_nonneg r) he
  have hpmf := poissonPmf_hasSum_one (sq_nonneg r)
  have hre : (∑' y, u y * (ψ (y + 1) - ψ y)) =
      (∑' y, u y * err y) + α / 2 + (α / 2) * (∑' y, u y * Real.tanh (w y)) := by
    have heq (y : ℕ) : u y * (ψ (y + 1) - ψ y) =
        (u y * err y + (α / 2) * u y) + (α / 2) * (u y * Real.tanh (w y)) := by unfold err; ring
    simp_rw [heq]
    rw [Summable.tsum_add (hEs.1.add (hpmf.summable.mul_left _)) ((htsum w).mul_left _),
      Summable.tsum_add hEs.1 (hpmf.summable.mul_left _), tsum_mul_left, tsum_mul_left,
      hpmf.tsum_eq, mul_one]
  have hD₀ := (hasDerivAt_centered_poisson_binary_gap_zero ha' hb' hp₀ hp₁).deriv
  change deriv (fun t => poissonKL ((r + t / 2) ^ 2) (twoPointQ (b ^ 2) P p)) 0 =
    r * (Real.log (r ^ 2 / b ^ 2) - ∑' y, u y * (ψ (y + 1) - ψ y)) at hD₀
  change |deriv (fun t => poissonKL ((r + t / 2) ^ 2) (twoPointQ (b ^ 2) P p)) 0| ≤ _
  rw [hD₀, hre]
  have hRearr :
      r * (Real.log (r ^ 2 / b ^ 2) -
        ((∑' y, u y * err y) + α / 2 + (α / 2) * (∑' y, u y * Real.tanh (w y)))) =
      r * (Real.log (r ^ 2 / b ^ 2) - α / 2) -
        (r * (∑' y, u y * err y) + (r * α / 2) * (∑' y, u y * Real.tanh (w y))) := by ring
  rw [hRearr]
  have hpart₁ : |r * (Real.log (r ^ 2 / b ^ 2) - α / 2)| ≤ A ^ 2 / b := by
    rw [abs_mul, abs_of_pos hr]
    have h := centeredPoisson_binaryAlpha_log_offset_le ha'.le hb' (by linarith [ha.2])
    change |Real.log (r ^ 2 / b ^ 2) - α / 2| ≤ a ^ 2 / (2 * r ^ 2) at h
    calc
      _ ≤ r * (a ^ 2 / (2 * r ^ 2)) := mul_le_mul_of_nonneg_left h hr.le
      _ = a ^ 2 / (2 * r) := by field_simp [hr.ne']
      _ ≤ _ := div_le_div₀ (sq_nonneg A) (pow_le_pow_left₀ ha'.le ha.2 2) hb' (by linarith)
  have hpart₂ : |r * (∑' y, u y * err y)| ≤ A ^ 2 / b := by
    rw [abs_mul, abs_of_pos hr]
    calc
      _ ≤ r * (α ^ 2 / 8) := mul_le_mul_of_nonneg_left hEs.2 hr.le
      _ = (r * α / 2) * (α / 4) := by ring
      _ ≤ (2 * A) * ((2 * A / b) / 4) := mul_le_mul hαr (by linarith)
        (by positivity) (by positivity)
      _ = _ := by ring
  have hpart₃ : |(r * α / 2) * (∑' y, u y * Real.tanh (w y))| ≤ (2 * A * C₀) / b := by
    rw [show (2 * A * C₀) / b = (2 * A) * (C₀ / b) by ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ r * α / 2)]
    exact mul_le_mul hαr hW (abs_nonneg _) (by positivity)
  rw [show (2 * A ^ 2 + 2 * A * C₀) / b = A ^ 2 / b + (A ^ 2 / b + 2 * A * C₀ / b) by ring]
  exact (abs_sub _ _).trans (add_le_add hpart₁
    ((abs_add_le _ _).trans (add_le_add hpart₂ hpart₃)))

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.half_log_binary_weight_ratio_le,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centered_poisson_binary_gap_derivative_rate] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
