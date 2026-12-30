import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryRootDerivatives
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthCenteredLogOdds
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthPoissonScoreIdentity

/-! # The Poisson posterior mean from the testing derivative -/

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private lemma abs_log_one_add_sub_le_sq {x : ℝ} (hx : 0 ≤ x) :
    |Real.log (1 + x) - x| ≤ x ^ 2 := by
  have hx' : 0 < 1 + x := by linarith
  have hup : Real.log (1 + x) ≤ x := by
    have h := Real.log_le_sub_one_of_pos hx'
    linarith
  have hlow := Real.le_log_one_add_of_nonneg hx
  rw [abs_of_nonpos (sub_nonpos.mpr hup), neg_sub]
  have hbd : x - 2 * x / (x + 2) ≤ x ^ 2 := by
    have he : x - 2 * x / (x + 2) = x ^ 2 / (x + 2) := by field_simp; ring
    rw [he]
    exact div_le_self (sq_nonneg _) (by linarith)
  exact (sub_le_sub_left hlow _).trans hbd

private lemma abs_log_cosh_first_diff_le (x h : ℝ) (hh : 0 ≤ h) :
    |Real.log (Real.cosh (x + h)) - Real.log (Real.cosh x) - h * Real.tanh x| ≤ h ^ 2 := by
  let f := fun y : ℝ => Real.log (Real.cosh y) - y * Real.tanh x
  let I := Set.Icc x (x + h)
  have hd (t : ℝ) : HasDerivAt f (Real.tanh t - Real.tanh x) t := by
    have hC := ((Real.hasDerivAt_cosh t).log (Real.cosh_pos t).ne').congr_deriv
      (Real.tanh_eq_sinh_div_cosh t).symm
    have hD := hC.sub ((hasDerivAt_id t).mul_const (Real.tanh x))
    simp only [id_eq, one_mul] at hD
    exact hD
  have hb (t : ℝ) (ht : t ∈ I) : ‖Real.tanh t - Real.tanh x‖ ≤ h := by
    rw [Real.norm_eq_abs]
    exact (tanh_abs_sub_le t x).trans (by rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2])
  have hx : x ∈ I := ⟨le_rfl, by linarith⟩
  have hxh : x + h ∈ I := ⟨by linarith, le_rfl⟩
  have hE := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (s := I) (C := h) (fun t ht => (hd t).hasDerivWithinAt)
    hb (convex_Icc _ _) hx hxh
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hh] at hE
  rw [show Real.log (Real.cosh (x + h)) - Real.log (Real.cosh x) - h * Real.tanh x =
    f (x + h) - f x by unfold f; ring]
  exact hE.trans_eq (by ring)

private lemma binary_log_cosh_rep {p x : ℝ} (hp : 0 < p) (hp' : p < 1) :
    let w := (x + Real.log (p / (1 - p))) / 2
    Real.log (1 - p + p * Real.exp x) =
      Real.log (2 * (1 - p)) + w + Real.log (Real.cosh w) := by
  intro w
  have hq : 0 < 1 - p := by linarith
  have he : Real.exp (2 * w) = Real.exp x * (p / (1 - p)) := by
    rw [show 2 * w = x + Real.log (p / (1 - p)) by unfold w; ring,
      Real.exp_add, Real.exp_log (div_pos hp hq)]
  have h₁ : Real.exp w * Real.exp w = Real.exp (2 * w) := by
    rw [← Real.exp_add, show w + w = 2 * w by ring]
  have h₂ : Real.exp w * Real.exp (-w) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hprod : (2 * (1 - p)) * Real.exp w * Real.cosh w = 1 - p + p * Real.exp x := by
    rw [Real.cosh_eq]
    have hw : (2 * (1 - p)) * Real.exp w * ((Real.exp w + Real.exp (-w)) / 2) =
        (1 - p) * (Real.exp w * Real.exp w + Real.exp w * Real.exp (-w)) := by ring
    rw [hw, h₁, h₂, he]
    field_simp [hq.ne']
    ring
  rw [← hprod, Real.log_mul (by positivity) (Real.cosh_pos _).ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]

private lemma binary_log_first_diff {p x α : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hα : 0 ≤ α) :
    let F := fun v : ℝ => Real.log (1 - p + p * Real.exp v)
    let w := (x + Real.log (p / (1 - p))) / 2
    let h := α / 2
    |F (x + α) - F x - h * (1 + Real.tanh w)| ≤ h ^ 2 := by
  intro F w h
  have hw : (x + α + Real.log (p / (1 - p))) / 2 = w + h := by unfold w h; ring
  have heq : F (x + α) - F x - h * (1 + Real.tanh w) =
      Real.log (Real.cosh (w + h)) - Real.log (Real.cosh w) - h * Real.tanh w := by
    unfold F
    rw [binary_log_cosh_rep hp₀ hp₁, binary_log_cosh_rep hp₀ hp₁, hw]
    change (Real.log (2 * (1 - p)) + (w + h) + Real.log (Real.cosh (w + h))) -
      (Real.log (2 * (1 - p)) + w + Real.log (Real.cosh w)) - h * (1 + Real.tanh w) = _
    ring
  rw [heq]
  exact abs_log_cosh_first_diff_le w h (div_nonneg hα (by norm_num))

/-- The logarithmic Poisson coefficients have uniform first-order approximations
in the centered amplitude coordinate. -/
theorem centered_poisson_binary_testing_coefficients {A a b t : ℝ}
    (ha : 0 < a) (haA : a ≤ A) (hb : 2 * A + 2 ≤ b) (ht : |t| ≤ a) :
    let P := 2 * b * a + a ^ 2
    let r := b + a / 2
    let s := r + t / 2
    let u := s ^ 2
    let h := twoPointAlpha (b ^ 2) P / 2
    0 ≤ h ∧ h ≤ A / b ∧ b ≤ s ∧ s ≤ 2 * b ∧
      |s * h - a| ≤ 2 * A ^ 2 / b ∧
      |s * Real.log (u / b ^ 2) - s * h - t| ≤ 7 * A ^ 2 / b := by
  intro P r s u h
  let z := (a + t) / (2 * b)
  have hb' : 0 < b := by linarith
  have hA : 0 ≤ A := ha.le.trans haA
  have hs₁ : b ≤ s := by unfold s r; linarith [(abs_le.mp ht).1]
  have hs₂ : s ≤ 2 * b := by unfold s r; linarith [(abs_le.mp ht).2]
  have hs₃ : s - b ≤ A := by unfold s r; linarith [(abs_le.mp ht).2]
  have hh : h = Real.log (1 + a / b) := by
    unfold h P twoPointAlpha
    rw [show 1 + (2 * b * a + a ^ 2) / b ^ 2 = (1 + a / b) ^ 2 by field_simp [hb'.ne']; ring,
      Real.log_pow]
    norm_num
  have hh₀ : 0 ≤ h := hh ▸ Real.log_nonneg (le_add_of_nonneg_right (div_nonneg ha.le hb'.le))
  have hh₁ : h ≤ A / b := by
    have h' := Real.log_le_sub_one_of_pos (show 0 < 1 + a / b by positivity)
    rw [hh]
    exact (by linarith : Real.log (1 + a / b) ≤ a / b).trans
      (div_le_div_of_nonneg_right haA hb'.le)
  have hz₀ : 0 ≤ z := div_nonneg (by linarith [(abs_le.mp ht).1]) (by positivity)
  have hz₁ : z ≤ A / b := by
    unfold z
    rw [show A / b = (2 * A) / (2 * b) by ring]
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp ht).2]) (by positivity)
  have hlog : Real.log (u / b ^ 2) = 2 * Real.log (1 + z) := by
    have harg : u / b ^ 2 = (1 + z) ^ 2 := by unfold u s z r; field_simp [hb'.ne']; ring
    rw [harg, Real.log_pow]
    norm_num
  have habw : |b * h - a| ≤ A ^ 2 / b := calc
    _ = b * |h - a / b| := by rw [show b * h - a = b * (h - a / b) by
        field_simp [hb'.ne'] <;> ring, abs_mul, abs_of_pos hb']
    _ ≤ b * (a / b) ^ 2 := by
      rw [hh]
      exact mul_le_mul_of_nonneg_left (abs_log_one_add_sub_le_sq (div_nonneg ha.le hb'.le)) hb'.le
    _ = a ^ 2 / b := by field_simp [hb'.ne'] <;> ring
    _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ ha.le haA 2) hb'.le
  have hsw : |s * h - a| ≤ 2 * A ^ 2 / b := by
    rw [show s * h - a = (s - b) * h + (b * h - a) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs₁), abs_of_nonneg hh₀,
      show 2 * A ^ 2 / b = A * (A / b) + A ^ 2 / b by ring]
    exact add_le_add (mul_le_mul hs₃ hh₁ hh₀ hA) habw
  have hZ : |2 * s * (Real.log (1 + z) - z)| ≤ 4 * A ^ 2 / b := calc
    _ ≤ (4 * b) * (A / b) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hb'.le.trans hs₁))]
      exact mul_le_mul (by linarith) ((abs_log_one_add_sub_le_sq hz₀).trans
        (pow_le_pow_left₀ hz₀ hz₁ 2)) (abs_nonneg _) (by positivity)
    _ = _ := by field_simp [hb'.ne'] <;> ring
  have hT : |(s - b) / b * t| ≤ A ^ 2 / b := by
    rw [abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hs₁) hb'.le)]
    exact (mul_le_mul (div_le_div_of_nonneg_right hs₃ hb'.le) (ht.trans haA)
      (abs_nonneg _) (div_nonneg hA hb'.le)).trans_eq (by ring)
  have hsa : |s * (h - a / b)| ≤ 2 * A ^ 2 / b := calc
    _ ≤ (2 * b) * (A / b) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (hb'.le.trans hs₁), hh]
      exact mul_le_mul hs₂ ((abs_log_one_add_sub_le_sq (div_nonneg ha.le hb'.le)).trans
        (pow_le_pow_left₀ (div_nonneg ha.le hb'.le) (div_le_div_of_nonneg_right haA hb'.le) 2))
        (abs_nonneg _) (by positivity)
    _ = _ := by field_simp [hb'.ne'] <;> ring
  have hlogbd : |s * Real.log (u / b ^ 2) - s * h - t| ≤ 7 * A ^ 2 / b := by
    have heq : s * Real.log (u / b ^ 2) - s * h - t =
        2 * s * (Real.log (1 + z) - z) + ((s - b) / b * t - s * (h - a / b)) := by
      rw [hlog]
      unfold z
      field_simp [hb'.ne']
      ring
    rw [heq]
    exact ((abs_add_le _ _).trans (add_le_add hZ ((abs_sub _ _).trans
      (add_le_add hT hsa)))).trans_eq (by ring)
  exact ⟨hh₀, hh₁, hs₁, hs₂, hsw, hlogbd⟩

/-- The mean posterior sign, after multiplying by the width, is determined by
the testing derivative up to a uniform error of order (b⁻¹). -/
theorem centered_poisson_binary_posterior_mean_estimate {A a b p t : ℝ}
    (ha : 0 < a) (haA : a ≤ A) (hb : 2 * A + 2 ≤ b)
    (hp₀ : 0 < p) (hp₁ : p < 1) (ht : |t| ≤ a) :
    let P := 2 * b * a + a ^ 2
    let r := b + a / 2
    let u := (r + t / 2) ^ 2
    let f := fun x => poissonKL ((r + x / 2) ^ 2) (twoPointQ (b ^ 2) P p)
    let w := fun n => centeredPoissonHalfLogOdds r a n + Real.log (p / (1 - p)) / 2
    |a * (∑' n : ℕ, poissonPmf u n * Real.tanh (w n)) - (t - deriv f t)| ≤
      11 * A ^ 2 / b := by
  intro P r u f w
  let s := r + t / 2
  let α := twoPointAlpha (b ^ 2) P
  let h := α / 2
  have hb' : 0 < b := by linarith
  obtain ⟨hh₀, hh₁, hs₁, hs₂, hsw, hlogbd⟩ := centered_poisson_binary_testing_coefficients ha haA hb ht
  have hs : 0 < s := hb'.trans_le hs₁
  have hu : 0 ≤ u := sq_nonneg s
  let ψ := twoPointPsi (b ^ 2) P p
  let Δ := fun n : ℕ => ψ (n + 1) - ψ n
  let K := fun n : ℕ => Real.tanh (w n)
  let E := fun n : ℕ => Δ n - h * (1 + K n)
  have hE (n : ℕ) : |E n| ≤ h ^ 2 := by
    let x := 0 - P + α * (n : ℝ)
    let G := fun v : ℝ => Real.log (1 - p + p * Real.exp v)
    have hLLR : x = 2 * centeredPoissonHalfLogOdds r a n :=
      centeredPoissonHalfLogOdds_eq_binaryAlpha ha.le hb' n
    have hw : (x + Real.log (p / (1 - p))) / 2 = w n := by rw [hLLR]; unfold w; ring
    have hψ : ψ n = G x := by unfold ψ twoPointPsi G x; rw [zero_sub]
    have hψ' : ψ (n + 1) = G (x + α) := by
      unfold ψ twoPointPsi G x α
      push_cast
      rw [zero_sub, mul_add, mul_one, ← add_assoc]
    have ht := binary_log_first_diff (x := x) hp₀ hp₁ (show 0 ≤ α by
      unfold α twoPointAlpha
      exact Real.log_nonneg (le_add_of_nonneg_right (by unfold P; positivity)))
    change |G (x + α) - G x - h * (1 + Real.tanh ((x + Real.log (p / (1 - p))) / 2))| ≤
      h ^ 2 at ht
    rw [hw, ← hψ, ← hψ'] at ht
    exact ht
  have hEs := poisson_sum_abs_le_const hu hE
  have hKs := poisson_sum_abs_le_const hu (F := K) (fun n => (Real.abs_tanh_lt_one _).le)
  have hΔ : (∑' n, poissonPmf u n * Δ n) =
      (∑' n, poissonPmf u n * E n) + h * (1 + (∑' n, poissonPmf u n * K n)) := by
    have he (n : ℕ) : poissonPmf u n * Δ n = poissonPmf u n * E n +
        h * (poissonPmf u n + poissonPmf u n * K n) := by unfold E; ring
    have hs := poissonPmf_hasSum_one hu
    simp_rw [he]
    rw [Summable.tsum_add hEs.1 ((hs.summable.add hKs.1).mul_left _), tsum_mul_left,
      Summable.tsum_add hs.summable hKs.1, hs.tsum_eq]
  have hder := (centered_poisson_binary_root_derivatives ha hb' hp₀ hp₁ hs).1.deriv
  change deriv f t = s * (Real.log (u / b ^ 2) - ∑' n, poissonPmf u n * Δ n) at hder
  change |a * (∑' n, poissonPmf u n * K n) - (t - deriv f t)| ≤ _
  rw [hder, hΔ]
  have he : a * (∑' n, poissonPmf u n * K n) -
      (t - s * (Real.log (u / b ^ 2) -
        ((∑' n, poissonPmf u n * E n) + h * (1 + ∑' n, poissonPmf u n * K n)))) =
      (s * Real.log (u / b ^ 2) - s * h - t) -
        ((s * h - a) * (∑' n, poissonPmf u n * K n) + s * (∑' n, poissonPmf u n * E n)) := by ring
  have hK : |(s * h - a) * (∑' n, poissonPmf u n * K n)| ≤ 2 * A ^ 2 / b := by
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul hsw hKs.2 (abs_nonneg _)
      (show 0 ≤ 2 * A ^ 2 / b by positivity)
  have hE' : |s * (∑' n, poissonPmf u n * E n)| ≤ 2 * A ^ 2 / b := calc
    _ ≤ (2 * b) * (A / b) ^ 2 := by
      rw [abs_mul, abs_of_pos hs]
      exact mul_le_mul hs₂ (hEs.2.trans (pow_le_pow_left₀ hh₀ hh₁ 2)) (abs_nonneg _) (by positivity)
    _ = _ := by field_simp [hb'.ne'] <;> ring
  rw [he]
  exact ((abs_sub _ _).trans (add_le_add hlogbd ((abs_add_le _ _).trans (add_le_add hK hE')))).trans_eq
    (by ring)

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centered_poisson_binary_testing_coefficients,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centered_poisson_binary_posterior_mean_estimate] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
