import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryRootDerivatives
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinarySechTransfer
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthSecondForwardDifference

/-!
# Uniform curvature comparison for the binary Poisson KKT curve

The intensity second derivative is a second forward difference. Its leading
term is the Gaussian sech-squared test, and the remaining terms are uniformly
of order (b^{-1}).
-/

open Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private lemma binary_log_forward_diff_nonneg_le {p x α : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hα : 0 ≤ α) :
    let F := fun y : ℝ => Real.log (1 - p + p * Real.exp y)
    0 ≤ F (x + α) - F x ∧ F (x + α) - F x ≤ α := by
  intro F
  let M := fun y : ℝ => 1 - p + p * Real.exp y
  have hp' : 0 < 1 - p := by linarith
  have hM (y : ℝ) : 0 < M y := add_pos hp' (mul_pos hp₀ (Real.exp_pos _))
  have hlow : M x ≤ M (x + α) := by
    unfold M
    gcongr
    linarith
  have hhi : M (x + α) ≤ Real.exp α * M x := by
    have h := mul_le_mul_of_nonneg_left (Real.one_le_exp hα) hp'.le
    unfold M
    rw [Real.exp_add]
    nlinarith only [h]
  change 0 ≤ Real.log (M (x + α)) - Real.log (M x) ∧
    Real.log (M (x + α)) - Real.log (M x) ≤ α
  rw [← Real.log_div (hM _).ne' (hM _).ne']
  refine ⟨Real.log_nonneg ((one_le_div (hM x)).2 hlow), ?_⟩
  simpa only [Real.log_exp] using
    Real.log_le_log (div_pos (hM (x + α)) (hM x)) ((div_le_iff₀ (hM x)).2 hhi)

private lemma poisson_expectation_abs_of_uniform_bound {u C : ℝ} {F : ℕ → ℝ}
    (hu : 0 ≤ u) (hF : ∀ n, |F n| ≤ C) :
    Summable (fun n => poissonPmf u n * F n) ∧
      |∑' n, poissonPmf u n * F n| ≤ C := by
  have hmajor := (poissonPmf_hasSum_one hu).mul_right C
  have hbd (n : ℕ) : ‖poissonPmf u n * F n‖ ≤ poissonPmf u n * C := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonPmf_nonneg hu n)]
    exact mul_le_mul_of_nonneg_left (hF n) (poissonPmf_nonneg hu n)
  have hS := hmajor.summable.of_norm_bounded hbd
  refine ⟨hS, ?_⟩
  calc
    _ ≤ ∑' n, ‖poissonPmf u n * F n‖ := by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hS.norm
    _ ≤ ∑' n, poissonPmf u n * C := Summable.tsum_le_tsum hbd hS.norm hmajor.summable
    _ = _ := by rw [hmajor.tsum_eq, one_mul]

private lemma logarithm_small_difference {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.log (1 + x) ∧ 0 ≤ x - Real.log (1 + x) ∧ x - Real.log (1 + x) ≤ x ^ 2 := by
  have hx' : 0 < 1 + x := by linarith
  have h₁ := Real.log_le_sub_one_of_pos hx'
  have h₂ := Real.log_le_sub_one_of_pos (inv_pos.mpr hx')
  rw [Real.log_inv, ← one_div] at h₂
  have hline : x - Real.log (1 + x) ≤ x ^ 2 / (1 + x) := by
    have heq : x + (1 / (1 + x) - 1) = x ^ 2 / (1 + x) := by
      field_simp [hx'.ne']
      ring
    linarith [heq]
  refine ⟨Real.log_nonneg (le_add_of_nonneg_right hx), by linarith, ?_⟩
  exact hline.trans (div_le_self (sq_nonneg _) (le_add_of_nonneg_right hx))

private lemma centered_binary_alpha_data {a b A t : ℝ}
    (ha : 0 < a) (haA : a ≤ A) (hb : 2 * A + 2 ≤ b) (ht : |t| ≤ a) :
    let P := 2 * b * a + a ^ 2
    let s := b + a / 2 + t / 2
    let h := twoPointAlpha (b ^ 2) P / 2
    0 ≤ h ∧ h ≤ A / b ∧ b ≤ s ∧ s ≤ 2 * b ∧
      |s ^ 2 * h ^ 2 - a ^ 2| ≤ 6 * A ^ 3 / b := by
  intro P s h
  have hA : 0 ≤ A := ha.le.trans haA
  have hb' : 0 < b := by linarith
  have heq : h = Real.log (1 + a / b) := by
    unfold h P twoPointAlpha
    rw [show 1 + (2 * b * a + a ^ 2) / b ^ 2 = (1 + a / b) ^ 2 by field_simp [hb'.ne']; ring,
      Real.log_pow]
    norm_num
  have ⟨hPos, hmd, hbnd⟩ := logarithm_small_difference (div_nonneg ha.le hb'.le)
  have hh₀ : 0 ≤ h := heq ▸ hPos
  have hh₁ : h ≤ A / b := by
    rw [heq]
    exact (show Real.log (1 + a / b) ≤ a / b by linarith).trans (div_le_div_of_nonneg_right haA hb'.le)
  have hbs : b ≤ s := by unfold s; linarith [(abs_le.mp ht).1]
  have hs : s ≤ 2 * b := by unfold s; linarith [(abs_le.mp ht).2]
  have hsa : s - b ≤ A := by unfold s; linarith [(abs_le.mp ht).2]
  have hbh : |b * h - a| ≤ A ^ 2 / b := by
    rw [heq]
    have hrewrite : b * Real.log (1 + a / b) - a = -b * (a / b - Real.log (1 + a / b)) := by
      field_simp [hb'.ne']
      ring
    rw [hrewrite, abs_mul, abs_neg, abs_of_pos hb', abs_of_nonneg hmd]
    calc
      _ ≤ b * (a / b) ^ 2 := mul_le_mul_of_nonneg_left hbnd hb'.le
      _ = a ^ 2 / b := by field_simp [hb'.ne'] <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ ha.le haA 2) hb'.le
  have hsh : |s * h - a| ≤ 2 * A ^ 2 / b := by
    rw [show s * h - a = (s - b) * h + (b * h - a) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hbs), abs_of_nonneg hh₀]
    have h := mul_le_mul hsa hh₁ hh₀ hA
    have he : 2 * A ^ 2 / b = A * (A / b) + A ^ 2 / b := by ring
    rw [he]
    exact add_le_add h hbh
  refine ⟨hh₀, hh₁, hbs, hs, ?_⟩
  have hshbound : s * h ≤ 2 * A := by
    calc
      _ ≤ (2 * b) * (A / b) := mul_le_mul hs hh₁ hh₀ (by positivity)
      _ = _ := by field_simp [hb'.ne']
  have hshPos : 0 ≤ s * h + a := add_nonneg (mul_nonneg (hb'.le.trans hbs) hh₀) ha.le
  rw [show s ^ 2 * h ^ 2 - a ^ 2 = (s * h - a) * (s * h + a) by ring, abs_mul,
    abs_of_nonneg hshPos]
  calc
    _ ≤ (2 * A ^ 2 / b) * (3 * A) :=
      mul_le_mul hsh (by linarith) hshPos (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- The curvature of the actual binary Poisson KKT divergence converges uniformly
to the Gaussian binary curvature on bounded widths and centered inputs. -/
theorem centered_poisson_binary_curvature_comparison {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b p t : ℝ}, 0 < a → a ≤ A → 2 * A + 2 ≤ b →
      p ∈ Icc (1 / 4 : ℝ) (3 / 4) → |p - 1 / 2| ≤ D / b → |t| ≤ a →
      let r := b + a / 2
      let P := 2 * b * a + a ^ 2
      let f := fun x => poissonKL ((r + x / 2) ^ 2) (twoPointQ (b ^ 2) P p)
      |deriv (deriv f) t - deriv (deriv (symBinaryGaussDiv a)) t| ≤ C / b := by
  obtain ⟨L, hL, hGauss⟩ := centered_poisson_binary_sech_test_transfer hA hD
  let C := 2 * A + 131072 * A ^ 3 + 6 * A ^ 3 + L
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C, hC, fun {a b p t} ha haA hb hp hnear ht => ?_⟩
  intro r P f
  let s := r + t / 2
  let u := s ^ 2
  let α := twoPointAlpha (b ^ 2) P
  let h := α / 2
  let w := fun n : ℕ => centeredPoissonHalfLogOdds r a n + Real.log (p / (1 - p)) / 2
  let q := fun n : ℕ => (Real.cosh (w n))⁻¹ ^ 2
  let ψ := twoPointPsi (b ^ 2) P p
  let Δ := fun n : ℕ => ψ (n + 1) - ψ n
  let E := fun n : ℕ => Δ (n + 1) - Δ n - h ^ 2 * q n
  let μ := Real.log (u / b ^ 2) - ∑' n : ℕ, poissonPmf u n * Δ n
  have hb' : 0 < b := by linarith
  have hp₀ : 0 < p := by linarith [hp.1]
  have hp₁ : p < 1 := by linarith [hp.2]
  have ⟨hh₀, hh₁, hbs, hs, hcoeff⟩ := centered_binary_alpha_data ha haA hb ht
  change 0 ≤ h at hh₀
  change h ≤ A / b at hh₁
  change b ≤ s at hbs
  change s ≤ 2 * b at hs
  change |u * h ^ 2 - a ^ 2| ≤ 6 * A ^ 3 / b at hcoeff
  have hs' : 0 < s := hb'.trans_le hbs
  have hu : 0 ≤ u := sq_nonneg _
  have hαeq : α = 2 * h := by unfold h; ring
  have hα₀ : 0 ≤ α := by rw [hαeq]; positivity
  have hLLR (n : ℕ) : 0 - P + α * (n : ℝ) = 2 * centeredPoissonHalfLogOdds r a n :=
    centeredPoissonHalfLogOdds_eq_binaryAlpha ha.le hb' n
  let F := fun x : ℝ => Real.log (1 - p + p * Real.exp x)
  have hψ (n : ℕ) : ψ n = F (0 - P + α * (n : ℝ)) := by
    unfold F ψ twoPointPsi
    rw [zero_sub]
  have hΔ (n : ℕ) : 0 ≤ Δ n ∧ Δ n ≤ α := by
    have hU := binary_log_forward_diff_nonneg_le (x := 0 - P + α * (n : ℝ)) hp₀ hp₁ hα₀
    change 0 ≤ F (0 - P + α * (n : ℝ) + α) - F (0 - P + α * (n : ℝ)) ∧
      F (0 - P + α * (n : ℝ) + α) - F (0 - P + α * (n : ℝ)) ≤ α at hU
    unfold Δ
    rw [hψ (n + 1), hψ n, show 0 - P + α * ((n + 1 : ℕ) : ℝ) =
      0 - P + α * (n : ℝ) + α by push_cast; ring]
    exact hU
  have hμ : |μ| ≤ 4 * A / b := by
    have hDsum := (poisson_expectation_abs_of_uniform_bound hu (fun n =>
      (abs_of_nonneg (hΔ n).1).symm ▸ (hΔ n).2)).2
    have hlog : 0 ≤ Real.log (u / b ^ 2) ∧ Real.log (u / b ^ 2) ≤ 2 * A / b := by
      have hs₁ : 0 ≤ (a + t) / (2 * b) := div_nonneg (by linarith [(abs_le.mp ht).1]) (by positivity)
      have h := logarithm_small_difference hs₁
      have harg : u / b ^ 2 = (1 + (a + t) / (2 * b)) ^ 2 := by
        unfold u s r
        field_simp [hb'.ne']
        ring
      rw [harg, Real.log_pow]
      push_cast
      refine ⟨by linarith [h.1], ?_⟩
      have hsmall := div_le_div_of_nonneg_right
        (show a + t ≤ 2 * A by linarith [(abs_le.mp ht).2]) (by positivity : 0 ≤ 2 * b)
      have hrewrite : (2 * A) / (2 * b) = A / b := by ring
      rw [hrewrite] at hsmall
      rw [show 2 * A / b = 2 * (A / b) by ring]
      exact mul_le_mul_of_nonneg_left ((sub_nonneg.mp h.2.1).trans hsmall) (by norm_num)
    unfold μ
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hlog.1]
    have hα₁ : α ≤ 2 * A / b := by rw [hαeq, mul_div_assoc]; gcongr
    have heq : 4 * A / b = 2 * A / b + 2 * A / b := by ring
    rw [heq]
    exact add_le_add hlog.2 (hDsum.trans hα₁)
  have hE (n : ℕ) : |E n| ≤ 32768 * (A / b) ^ 3 := by
    have hF := binary_log_mixture_second_forward_difference (x := 0 - P + α * (n : ℝ)) (α := α) hp₀ hp₁
    have hw : (0 - P + α * (n : ℝ) + Real.log (p / (1 - p))) / 2 = w n := by
      rw [hLLR]
      unfold w
      ring
    have hF' : |F (0 - P + α * (n : ℝ) + α + α) -
        2 * F (0 - P + α * (n : ℝ) + α) + F (0 - P + α * (n : ℝ)) - h ^ 2 * q n| ≤
        32768 * |h| ^ 3 := by
      dsimp only at hF
      rw [hw] at hF
      exact hF
    have hf₁ : ψ (n + 1) = F (0 - P + α * (n : ℝ) + α) := by
      rw [hψ (n + 1), show 0 - P + α * ((n + 1 : ℕ) : ℝ) = 0 - P + α * (n : ℝ) + α by push_cast; ring]
    have hf₂ : ψ (n + 1 + 1) = F (0 - P + α * (n : ℝ) + α + α) := by
      rw [hψ (n + 1 + 1), show 0 - P + α * ((n + 1 + 1 : ℕ) : ℝ) =
        0 - P + α * (n : ℝ) + α + α by push_cast; ring]
    have he : E n = F (0 - P + α * (n : ℝ) + α + α) -
        2 * F (0 - P + α * (n : ℝ) + α) + F (0 - P + α * (n : ℝ)) - h ^ 2 * q n := by
      unfold E Δ
      rw [hf₂, hf₁, hψ n]
      ring
    rw [he]
    exact hF'.trans (mul_le_mul_of_nonneg_left
      (by rw [abs_of_nonneg hh₀]; exact pow_le_pow_left₀ hh₀ hh₁ 3) (by norm_num))
  have hEs := poisson_expectation_abs_of_uniform_bound hu hE
  have hqS := poisson_expectation_abs_of_uniform_bound hu (C := 1) (F := q) fun n => by
    unfold q
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (inv_nonneg.mpr (Real.cosh_pos _).le)
      (inv_le_one_of_one_le₀ (Real.one_le_cosh _))
  have hdiffSum : (∑' n : ℕ, poissonPmf u n * (Δ (n + 1) - Δ n)) =
      (∑' n : ℕ, poissonPmf u n * E n) + h ^ 2 * (∑' n : ℕ, poissonPmf u n * q n) := by
    have hpoint (n : ℕ) : poissonPmf u n * (Δ (n + 1) - Δ n) =
        poissonPmf u n * E n + h ^ 2 * (poissonPmf u n * q n) := by unfold E; ring
    simp_rw [hpoint]
    rw [Summable.tsum_add hEs.1 (hqS.1.mul_left _), tsum_mul_left]
  have huE : |u * (∑' n : ℕ, poissonPmf u n * E n)| ≤ 131072 * A ^ 3 / b := by
    rw [abs_mul, abs_of_nonneg hu]
    have hus : u ≤ (2 * b) ^ 2 := pow_le_pow_left₀ hs'.le hs 2
    calc
      _ ≤ (2 * b) ^ 2 * (32768 * (A / b) ^ 3) := mul_le_mul hus hEs.2 (abs_nonneg _) (sq_nonneg _)
      _ = _ := by field_simp [hb'.ne']; ring
  have hcoeffE : |(u * h ^ 2 - a ^ 2) * (∑' n : ℕ, poissonPmf u n * q n)| ≤ 6 * A ^ 3 / b := by
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul hcoeff hqS.2 (abs_nonneg _) (show 0 ≤ 6 * A ^ 3 / b by positivity)
  have hG := hGauss ⟨ha.le, haA⟩ hb hp hnear (ht.trans haA)
  change |(∑' n : ℕ, poissonPmf u n * (a ^ 2 * q n)) -
    gaussSmooth (fun v => a ^ 2 * (Real.cosh (a * v))⁻¹ ^ 2) 1 t| ≤ L / b at hG
  have hGfac : (∑' n : ℕ, poissonPmf u n * (a ^ 2 * q n)) =
      a ^ 2 * (∑' n : ℕ, poissonPmf u n * q n) := by
    rw [← tsum_mul_left]
    congr 1
    funext n
    ring
  rw [hGfac] at hG
  have hD₂ := (centered_poisson_binary_root_derivatives ha hb' hp₀ hp₁ hs').2.deriv
  change deriv (deriv f) t =
    1 + μ / 2 - u * (∑' n : ℕ, poissonPmf u n * (Δ (n + 1) - Δ n)) at hD₂
  rw [hD₂, hdiffSum, symBinaryGaussDiv_second_deriv_eq]
  have heq : 1 + μ / 2 - u * ((∑' n : ℕ, poissonPmf u n * E n) +
      h ^ 2 * (∑' n : ℕ, poissonPmf u n * q n)) -
      (1 - gaussSmooth (fun v => a ^ 2 * (Real.cosh (a * v))⁻¹ ^ 2) 1 t) =
      μ / 2 - (u * (∑' n : ℕ, poissonPmf u n * E n) +
        ((u * h ^ 2 - a ^ 2) * (∑' n : ℕ, poissonPmf u n * q n) +
          (a ^ 2 * (∑' n : ℕ, poissonPmf u n * q n) -
            gaussSmooth (fun v => a ^ 2 * (Real.cosh (a * v))⁻¹ ^ 2) 1 t))) := by ring
  rw [heq]
  have hμ' : |μ / 2| ≤ 2 * A / b := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
      (hμ.trans_eq (by ring))
  rw [show C / b = 2 * A / b + (131072 * A ^ 3 / b + (6 * A ^ 3 / b + L / b)) by unfold C; ring]
  exact (abs_sub _ _).trans (add_le_add hμ' ((abs_add_le _ _).trans
    (add_le_add huE ((abs_add_le _ _).trans (add_le_add hcoeffE hG)))))

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  let thm := ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centered_poisson_binary_curvature_comparison
  let axioms ← Lean.collectAxioms thm
  let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
  unless unexpected.isEmpty do
    throwError "{thm} depends on non-standard axioms: {unexpected}"
