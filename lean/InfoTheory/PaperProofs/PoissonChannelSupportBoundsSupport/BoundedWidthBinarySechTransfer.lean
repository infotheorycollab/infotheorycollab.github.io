import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryLocationUniform
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthSechSquareExpectation

/-!
# Transfer of the binary Poisson curvature test expectation

The binary log-odds error and weight displacement change the sech-squared
expectation by order (b^{-1}), uniformly on bounded centered intervals.
-/

open Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private lemma abs_sech_square_sub_le (x y : ℝ) :
    |(Real.cosh x)⁻¹ ^ 2 - (Real.cosh y)⁻¹ ^ 2| ≤ 2 * |x - y| := by
  have hI (z : ℝ) : (Real.cosh z)⁻¹ ^ 2 = 1 - Real.tanh z ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos z).ne']
    linarith [Real.cosh_sq_sub_sinh_sq z]
  rw [hI, hI, show (1 - Real.tanh x ^ 2) - (1 - Real.tanh y ^ 2) =
    (Real.tanh x - Real.tanh y) * (-(Real.tanh y + Real.tanh x)) by ring, abs_mul, abs_neg]
  have hsum : |Real.tanh y + Real.tanh x| ≤ 2 := (abs_add_le _ _).trans
    (by linarith [(Real.abs_tanh_lt_one y).le, (Real.abs_tanh_lt_one x).le])
  exact (mul_le_mul (tanh_abs_sub_le x y) hsum (abs_nonneg _) (by positivity)).trans_eq
    (mul_comm _ _)

private lemma sech_square_nonneg_and_le_one (x : ℝ) :
    0 ≤ (Real.cosh x)⁻¹ ^ 2 ∧ (Real.cosh x)⁻¹ ^ 2 ≤ 1 :=
  ⟨sq_nonneg _, pow_le_one₀ (inv_nonneg.mpr (Real.cosh_pos x).le)
    (inv_le_one_of_one_le₀ (Real.one_le_cosh x))⟩

private lemma poisson_centered_second_moment_hasSum {u r : ℝ} (hu : 0 ≤ u) (hr : 0 < r) :
    HasSum (fun n : ℕ => poissonPmf u n * (((n : ℝ) - r ^ 2) / r) ^ 2)
      ((u + (u - r ^ 2) ^ 2) / r ^ 2) := by
  have h₀ := poissonPmf_hasSum_one hu
  have h₁ := poissonPmf_hasSum_mean hu
  have h₂ := poissonPmf_hasSum_second hu
  have h := ((h₂.sub (h₁.mul_right (2 * r ^ 2))).add (h₀.mul_right ((r ^ 2) ^ 2))).mul_left (1 / r ^ 2)
  have hconst : (1 / r ^ 2) * ((u ^ 2 + u) - u * (2 * r ^ 2) + 1 * (r ^ 2) ^ 2) =
      (u + (u - r ^ 2) ^ 2) / r ^ 2 := by ring
  rw [hconst] at h
  refine h.congr_fun fun n => ?_
  field_simp [hr.ne']
  ring

private lemma poisson_centered_second_moment_value_le {r A t : ℝ}
    (hA : 0 ≤ A) (hr : 2 * A + 2 ≤ r) (ht : |t| ≤ A) :
    let u := (r + t / 2) ^ 2
    (u + (u - r ^ 2) ^ 2) / r ^ 2 ≤ 2 + (2 * A + 1) ^ 2 := by
  intro u
  have hr' : 0 < r := by linarith
  have hrt : 0 < r + t / 2 := by linarith [(abs_le.mp ht).1]
  have hu₁ : u ≤ 2 * r ^ 2 := by
    unfold u
    have hRt : r + t / 2 ≤ (5 / 4 : ℝ) * r := by linarith [(abs_le.mp ht).2]
    exact (pow_le_pow_left₀ hrt.le hRt 2).trans (by nlinarith [sq_nonneg r])
  have hu₂ : |u - r ^ 2| ≤ (2 * A + 1) * r := by
    have ht₂ : t ^ 2 ≤ A ^ 2 := by
      rw [← sq_abs t]
      exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [show u - r ^ 2 = r * t + t ^ 2 / 4 by unfold u; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hr', abs_of_nonneg (by positivity : 0 ≤ t ^ 2 / 4)]
    have hrt' := mul_le_mul_of_nonneg_left ht hr'.le
    have hA' := mul_le_mul_of_nonneg_left (show A ≤ r by linarith) hA
    nlinarith
  have hs := pow_le_pow_left₀ (abs_nonneg _) hu₂ 2
  rw [sq_abs, mul_pow] at hs
  exact (div_le_iff₀ (sq_pos_of_pos hr')).2 (by linarith)

set_option maxHeartbeats 600000 in
/-- Uniform expectation comparison for the sech-squared term at the actual
binary mixture log odds. -/
theorem centered_poisson_binary_sech_test_transfer {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b p t : ℝ}, a ∈ Icc (0 : ℝ) A → 2 * A + 2 ≤ b →
      p ∈ Icc (1 / 4 : ℝ) (3 / 4) → |p - 1 / 2| ≤ D / b → |t| ≤ A →
      let r := b + a / 2
      let u := (r + t / 2) ^ 2
      let w := fun n : ℕ => centeredPoissonHalfLogOdds r a n + Real.log (p / (1 - p)) / 2
      |(∑' n : ℕ, poissonPmf u n * (a ^ 2 * (Real.cosh (w n))⁻¹ ^ 2)) -
        gaussSmooth (fun v => a ^ 2 * (Real.cosh (a * v))⁻¹ ^ 2) 1 t| ≤ C / b := by
  let B := (A ^ 4 + A ^ 3) + A ^ 3 / 12
  let J := 4 + (2 * A + 1) ^ 2
  let K := 256 * (A + 1) ^ 6 * (A ^ 2 / 4 + A + 1)
  have hB : 0 ≤ B := by unfold B; positivity
  have hJ : 0 ≤ J := by unfold J; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨2 * A ^ 2 * (B * J + 4 * D) + K, by positivity, fun {a b p t} ha hb hp hpnear ht => ?_⟩
  intro r u w
  have hb' : 0 < b := by linarith
  have hbr : b ≤ r := by unfold r; linarith [ha.1]
  have hr' : 0 < r := hb'.trans_le hbr
  have hr : 2 * A + 2 ≤ r := hb.trans hbr
  have hu : 0 ≤ u := sq_nonneg (r + t / 2)
  let v := fun n : ℕ => ((n : ℝ) - r ^ 2) / r
  let ρ := Real.log (p / (1 - p)) / 2
  have hρ : |ρ| ≤ 4 * D / b := (half_log_binary_weight_ratio_le hp).trans (by rw [mul_div_assoc]; gcongr)
  have hmoment := poisson_centered_second_moment_hasSum hu hr'
  have hmomentLe : (u + (u - r ^ 2) ^ 2) / r ^ 2 ≤ 2 + (2 * A + 1) ^ 2 :=
    poisson_centered_second_moment_value_le hA hr ht
  have hprob := poissonPmf_hasSum_one hu
  let f := fun n : ℕ => poissonPmf u n * (a ^ 2 * (Real.cosh (w n))⁻¹ ^ 2)
  let g := fun n : ℕ => poissonPmf u n * (a ^ 2 * (Real.cosh (a * v n))⁻¹ ^ 2)
  have hS (x : ℕ → ℝ) : Summable (fun n => poissonPmf u n * (a ^ 2 * (Real.cosh (x n))⁻¹ ^ 2)) := by
    refine (hprob.summable.mul_right (a ^ 2)).of_norm_bounded fun n => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (poissonPmf_nonneg hu n)
      (mul_nonneg (sq_nonneg a) (sq_nonneg _)))]
    have h := mul_le_mul_of_nonneg_left (sech_square_nonneg_and_le_one (x n)).2 (sq_nonneg a)
    exact mul_le_mul_of_nonneg_left (by simpa only [mul_one] using h) (poissonPmf_nonneg hu n)
  have hf : Summable f := hS w
  have hg : Summable g := hS fun n => a * v n
  let E := fun n : ℕ => (2 * A ^ 2) * ((B / b) * (2 + v n ^ 2) + 4 * D / b)
  have hpt (n : ℕ) : |f n - g n| ≤ poissonPmf u n * E n := by
    have hv : |v n| ≤ 1 + v n ^ 2 := by nlinarith [sq_nonneg (|v n| - 1 / 2), sq_abs (v n)]
    have hLLR : |centeredPoissonHalfLogOdds r a n - a * v n| ≤ (B / b) * (2 + v n ^ 2) := by
      have h := halfLogOdds_first_order hA ha.1 ha.2 hr n
      change |centeredPoissonHalfLogOdds r a n - a * v n| ≤ B * (1 + |v n|) / r at h
      calc
        _ ≤ B * (1 + |v n|) / r := h
        _ ≤ B * (1 + |v n|) / b := div_le_div_of_nonneg_left (by positivity) hb' hbr
        _ = (B / b) * (1 + |v n|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hB hb'.le)
    have hw : |w n - a * v n| ≤ (B / b) * (2 + v n ^ 2) + 4 * D / b := by
      rw [show w n - a * v n = (centeredPoissonHalfLogOdds r a n - a * v n) + ρ by unfold w ρ; ring]
      exact (abs_add_le _ _).trans (add_le_add hLLR hρ)
    have hEq : f n - g n = poissonPmf u n * (a ^ 2 *
        ((Real.cosh (w n))⁻¹ ^ 2 - (Real.cosh (a * v n))⁻¹ ^ 2)) := by unfold f g; ring
    rw [hEq, abs_mul, abs_mul, abs_of_nonneg (poissonPmf_nonneg hu n),
      abs_of_nonneg (sq_nonneg a)]
    apply mul_le_mul_of_nonneg_left _ (poissonPmf_nonneg hu n)
    calc
      _ ≤ A ^ 2 * (2 * ((B / b) * (2 + v n ^ 2) + 4 * D / b)) :=
        mul_le_mul (pow_le_pow_left₀ ha.1 ha.2 2)
          ((abs_sech_square_sub_le _ _).trans (mul_le_mul_of_nonneg_left hw (by norm_num)))
          (abs_nonneg _) (sq_nonneg A)
      _ = E n := by unfold E; ring
  have hEs : HasSum (fun n => poissonPmf u n * E n)
      ((2 * A ^ 2) * ((B / b) * (2 + ((u + (u - r ^ 2) ^ 2) / r ^ 2)) + 4 * D / b)) := by
    have hh := (((hprob.mul_left 2).add hmoment).mul_left (B / b)).add (hprob.mul_left (4 * D / b))
    have h := hh.mul_left (2 * A ^ 2)
    simp only [mul_one] at h
    refine h.congr_fun fun n => ?_
    unfold E v
    ring
  have hEbd : (2 * A ^ 2) * ((B / b) * (2 + ((u + (u - r ^ 2) ^ 2) / r ^ 2)) + 4 * D / b) ≤
      (2 * A ^ 2 * (B * J + 4 * D)) / b := by
    have hl : 2 + ((u + (u - r ^ 2) ^ 2) / r ^ 2) ≤ J := by unfold J; linarith
    calc
      _ ≤ (2 * A ^ 2) * ((B / b) * J + 4 * D / b) := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hl (div_nonneg hB hb'.le)) le_rfl) (by positivity)
      _ = _ := by ring
  have hfg : |(∑' n, f n) - (∑' n, g n)| ≤ (2 * A ^ 2 * (B * J + 4 * D)) / b := by
    rw [← hf.tsum_sub hg]
    calc
      _ ≤ ∑' n, |f n - g n| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hf.sub hg).norm
      _ ≤ ∑' n, poissonPmf u n * E n := Summable.tsum_le_tsum hpt (hf.sub hg).abs hEs.summable
      _ ≤ _ := hEs.tsum_eq ▸ hEbd
  have hgs := poisson_gauss_scaled_sech_sq_first_order hA ha.1 ha.2 ht hr
  change |(∑' n, g n) - gaussSmooth (fun v => a ^ 2 * (Real.cosh (a * v))⁻¹ ^ 2) 1 t| ≤ K / r at hgs
  have hg' := hgs.trans (div_le_div_of_nonneg_left hK hb' hbr)
  rw [add_div]
  exact (abs_sub_le _ _ _).trans (add_le_add hfg hg')

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  let thm := ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centered_poisson_binary_sech_test_transfer
  let axioms ← Lean.collectAxioms thm
  let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
  unless unexpected.isEmpty do
    throwError "{thm} depends on non-standard axioms: {unexpected}"
