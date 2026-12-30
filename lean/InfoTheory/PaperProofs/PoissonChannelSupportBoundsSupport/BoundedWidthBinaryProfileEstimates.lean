import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryProfileDerivative
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryWeightLipschitz
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryWidthComparison
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthPoissonRowLipschitz
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthGaussianContrastSlope

/-! # Quantitative derivatives along the stationary binary branch -/

open Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

theorem central_critical_location_bound {f : ℝ → ℝ} {t δ c : ℝ}
    (hc : 0 < c) (hδ : 0 ≤ δ) (ht : t ∈ Icc (-δ) δ) (hzero : deriv f t = 0)
    (hdd : ∀ x ∈ Icc (-δ) δ, HasDerivAt (deriv f) (deriv (deriv f) x) x ∧
      deriv (deriv f) x ≤ -c) :
    c * |t| ≤ |deriv f 0| := by
  let F := fun x => deriv f x + c * x
  have hD (x : ℝ) (hx : x ∈ Icc (-δ) δ) :
      HasDerivAt F (deriv (deriv f) x + c) x := by
    have h := (hdd x hx).1.add ((hasDerivAt_id x).const_mul c)
    simpa only [mul_one, Pi.add_def, id_eq] using h
  have hmono : AntitoneOn F (Icc (-δ) δ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx => (hD x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hD x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hx' := interior_subset hx
    rw [(hD x hx').deriv]
    linarith only [(hdd x hx').2]
  have h₀ : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith only [hδ], hδ⟩
  rcases le_total 0 t with ht' | ht'
  · have h := hmono h₀ ht ht'
    change deriv f t + c * t ≤ deriv f 0 + c * 0 at h
    rw [hzero, zero_add, mul_zero, add_zero] at h
    rw [abs_of_nonneg ht']
    exact h.trans (le_abs_self _)
  · have h := hmono ht h₀ ht'
    change deriv f 0 + c * 0 ≤ deriv f t + c * t at h
    rw [hzero, zero_add, mul_zero, add_zero] at h
    rw [abs_of_nonpos ht']
    nlinarith only [h, neg_abs_le (deriv f 0)]

private lemma centered_binary_critical_skew_bound {a₀ A D c : ℝ}
    (ha₀ : 0 < a₀) (haA : a₀ ≤ A) (hD : 0 ≤ D) (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {a b p t δ : ℝ}, a ∈ Icc a₀ A → 2 * A + 2 ≤ b →
      p ∈ Icc (1 / 4 : ℝ) (3 / 4) → |p - 1 / 2| ≤ D / b →
      0 ≤ δ → t ∈ Icc (-δ) δ → |t| ≤ a →
      let f := centeredBinaryTestingDiv b a p
      let P := 2 * b * a + a ^ 2
      let r := b + a / 2
      deriv f t = 0 →
      (∀ x ∈ Icc (-δ) δ, HasDerivAt (deriv f) (deriv (deriv f) x) x ∧
        deriv (deriv f) x ≤ -c) →
      |∑' n, poissonPmf ((r + t / 2) ^ 2) n * poissonBinaryRowSkew (b ^ 2) P n| ≤ K / b := by
  have hA := ha₀.le.trans haA
  obtain ⟨L, hL, hcenter⟩ := centered_poisson_binary_gap_derivative_rate ha₀ haA hD
  obtain ⟨M, hM, hskew⟩ := poisson_centered_endpoint_skew_expectation_le hA
  let K := L / c + M / a₀
  refine ⟨K, by unfold K; positivity, fun {a b p t δ} ha hb hp hpnear hδ ht htest => ?_⟩
  intro f P r hstat hdd
  have ha' : 0 < a := ha₀.trans_le ha.1
  have hb' : 0 < b := by linarith only [hb, hA]
  have hbr : b ≤ r := by unfold r; linarith only [ha']
  have hr : 0 < r := hb'.trans_le hbr
  have hrt : 0 < r + t / 2 := by unfold r; linarith only [hb', (abs_le.mp htest).1]
  have htBound : |t| ≤ L / c / b := by
    have h := (central_critical_location_bound hc hδ ht hstat hdd).trans (hcenter ha hb hp hpnear)
    have h' : |t| ≤ (L / b) / c := (le_div_iff₀ hc).2 (by simpa only [mul_comm] using h)
    exact h'.trans_eq (by ring)
  let τ := poissonBinaryRowSkew (b ^ 2) P
  have hτ (n : ℕ) : τ n = Real.tanh (centeredPoissonHalfLogOdds r a n) := by
    have hP : 0 < P := by unfold P; positivity
    have hl : 0 < b ^ 2 := sq_pos_of_pos hb'
    have h := poissonBinaryUpperPosterior_tanh (lo := b ^ 2) (P := P) (p := 1 / 2)
      (by norm_num) (by norm_num) n
    have hEq := centeredPoissonHalfLogOdds_eq_binaryAlpha ha'.le hb' n
    change 0 - P + twoPointAlpha (b ^ 2) P * (n : ℝ) = 2 * centeredPoissonHalfLogOdds r a n at hEq
    rw [zero_sub] at hEq
    rw [hEq, show (1 / 2 : ℝ) / (1 - 1 / 2) = 1 by norm_num, Real.log_one, add_zero,
      mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
    rw [poissonBinaryUpperPosterior_eq hl hP (by norm_num) (by norm_num) n] at h
    have hpos := add_pos (poissonPmf_pos hl n) (poissonPmf_pos (add_pos hl hP) n)
    have he : 2 * ((1 / 2 : ℝ) * poissonPmf (b ^ 2 + P) n / twoPointQ (b ^ 2) P (1 / 2) n) -
        1 = τ n := by
      unfold twoPointQ τ poissonBinaryRowSkew
      let u := poissonPmf (b ^ 2) n
      let v := poissonPmf (b ^ 2 + P) n
      change 2 * (1 / 2 * v / ((1 - 1 / 2) * u + 1 / 2 * v)) - 1 = (v - u) / (u + v)
      have hsum : 0 < u + v := hpos
      rw [show (1 - 1 / 2) * u + 1 / 2 * v = (u + v) / 2 by ring, div_div_eq_mul_div]
      field_simp [hsum.ne'] <;> ring
    linarith only [he, h]
  have hTest (n : ℕ) : |τ n| ≤ 1 := by rw [hτ]; exact (Real.abs_tanh_lt_one _).le
  have hmove := poissonPmf_bounded_expectation_abs_sub_le (sq_nonneg (r + t / 2)) (sq_nonneg r) hTest
  rw [Real.sqrt_sq hrt.le, Real.sqrt_sq hr.le,
    show r + t / 2 - r = t / 2 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hmove
  have hmove' : |(∑' n, poissonPmf ((r + t / 2) ^ 2) n * τ n) -
      (∑' n, poissonPmf (r ^ 2) n * τ n)| ≤ |t| := hmove.trans_eq (by ring)
  have h0 := hskew ha'.le ha.2 (hb.trans hbr)
  have hF : (∑' n, poissonPmf (r ^ 2) n * (a * Real.tanh (centeredPoissonHalfLogOdds r a n))) =
      a * (∑' n, poissonPmf (r ^ 2) n * τ n) := by
    rw [← tsum_mul_left]
    simp_rw [hτ]
    exact tsum_congr fun n => by ring
  rw [hF, abs_mul, abs_of_pos ha'] at h0
  have hM' : |∑' n, poissonPmf (r ^ 2) n * τ n| ≤ (M / a₀) / b := calc
    _ ≤ (M / r) / a := (le_div_iff₀ ha').mpr (by simpa only [mul_comm] using h0)
    _ ≤ (M / r) / a₀ := div_le_div_of_nonneg_left (div_nonneg hM hr.le) ha₀ ha.1
    _ = (M / a₀) / r := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (div_nonneg hM ha₀.le) hb' hbr
  have hsplit : (∑' n, poissonPmf ((r + t / 2) ^ 2) n * τ n) =
      ((∑' n, poissonPmf ((r + t / 2) ^ 2) n * τ n) -
        (∑' n, poissonPmf (r ^ 2) n * τ n)) + (∑' n, poissonPmf (r ^ 2) n * τ n) := by ring
  conv_lhs => rw [hsplit]
  exact ((abs_add_le _ _).trans (add_le_add (hmove'.trans htBound) hM')).trans_eq (by unfold K; ring)

set_option maxHeartbeats 1000000 in
/-- The optimized Poisson contrast derivative is uniformly close to the
corresponding fixed-testing Gaussian contrast derivative. The only needed
bound on the derivative of the stationary weight is uniform boundedness. -/
theorem centered_poisson_binary_critical_profile_slope_comparison {a₀ A D c M : ℝ}
    (ha₀ : 0 < a₀) (haA : a₀ ≤ A) (hD : 0 ≤ D) (hc : 0 < c) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {a b δ p' t' : ℝ} {p t : ℝ → ℝ}, a ∈ Icc a₀ A → 2 * A + 2 ≤ b →
      p a ∈ Icc (1 / 4 : ℝ) (3 / 4) → |p a - 1 / 2| ≤ D / b →
      HasDerivAt p p' a → |p'| ≤ M → HasDerivAt t t' a →
      0 ≤ δ → t a ∈ Icc (-δ) δ → -a < t a → t a < a →
      let f := centeredBinaryTestingDiv b a (p a)
      deriv f (t a) = 0 →
      (∀ x ∈ Icc (-δ) δ, HasDerivAt (deriv f) (deriv (deriv f) x) x ∧
        deriv (deriv f) x ≤ -c) →
      let g := fun x => poissonBinaryRowContrast (b ^ 2) (2 * b * x + x ^ 2)
        ((b + x / 2 + t x / 2) ^ 2) (p x)
      DifferentiableAt ℝ g a ∧ |deriv g a - symBinaryGaussContrastWidthSlope a (t a)| ≤ K / b := by
  have hA := ha₀.le.trans haA
  obtain ⟨W, hW, hwidth⟩ := centered_poisson_binary_width_derivative_comparison ha₀ haA hD
  obtain ⟨S, V, hS, _, hcurve⟩ := centered_poisson_binary_curve_comparison ha₀ haA hD
  obtain ⟨B, hB, hskew⟩ := centered_binary_critical_skew_bound ha₀ haA hD hc
  let K := 2 * W + S + (2 * B + 16 * D) * M
  refine ⟨K, by unfold K; positivity, fun {a b δ p' t' p t} ha hb hp hpnear hpD hp' htD
    hδ ht htl htr => ?_⟩
  intro f hstat hdd g
  have ha' := ha₀.trans_le ha.1
  have hb' : 0 < b := by linarith only [hb, hA]
  have hp₀ : 0 < p a := by linarith only [hp.1]
  have hp₁ : p a < 1 := by linarith only [hp.2]
  have htest : |t a| ≤ a := abs_le.mpr ⟨htl.le, htr.le⟩
  let P := 2 * b * a + a ^ 2
  let u := (b + a / 2 + t a / 2) ^ 2
  let F := fun v => poissonBinaryRowContrast (b ^ 2) P u v
  have hP : 0 < P := by unfold P; positivity
  have hu₀ : b ^ 2 ≤ u := pow_le_pow_left₀ hb'.le (by linarith only [htl]) 2
  have hu₁ : u ≤ b ^ 2 + P := by
    rw [show b ^ 2 + P = (b + a) ^ 2 by unfold P; ring]
    exact pow_le_pow_left₀ (by linarith only [hb', htl]) (by linarith only [htr]) 2
  have hEd := (poisson_binary_row_contrast_weight_derivative_bound (sq_pos_of_pos hb') hP hu₀ hu₁ hp).2
  have hσ := hskew ha hb hp hpnear hδ ht htest hstat hdd
  have hPbound : |deriv F (p a)| ≤ (2 * B + 16 * D) / b := by
    refine hEd.trans ?_
    rw [show (2 * B + 16 * D) / b = 2 * (B / b) + 16 * (D / b) by ring]
    exact add_le_add (mul_le_mul_of_nonneg_left hσ (by norm_num))
      (mul_le_mul_of_nonneg_left hpnear (by norm_num))
  let w := fun x => deriv (fun y => centeredBinaryTestingDiv b y (p a) x) a
  let wg := fun x => deriv (fun y => symBinaryGaussDiv y x) a
  let s := deriv f
  let sg := deriv (symBinaryGaussDiv a)
  have hw (x : ℝ) (hx : |x| ≤ a) : |w x - wg x| ≤ W / b :=
    hwidth ha hb hp hpnear hx
  have hs (x : ℝ) (hx : x ∈ Icc (-a) a) : |s x - sg x| ≤ S / b :=
    (hcurve ha hb hp hpnear x hx).1
  have hwt := hw (t a) htest
  have hwa := hw a (by rw [abs_of_nonneg ha'.le])
  have hwna := hw (-a) (by rw [abs_neg, abs_of_nonneg ha'.le])
  have hsa := hs a ⟨by linarith only [ha'], le_rfl⟩
  have hsna := hs (-a) ⟨le_rfl, by linarith only [ha']⟩
  have hDg := centeredBinaryCriticalContrast_hasDerivAt_path hb' ha' hp₀ hp₁ htl htr hpD htD hstat
  refine ⟨hDg.differentiableAt, ?_⟩
  rw [hDg.deriv]
  change |(w (t a) - (w a + w (-a) + s a - s (-a)) / 2 + p' * deriv F (p a)) -
    (wg (t a) - (wg a + wg (-a) + sg a - sg (-a)) / 2)| ≤ K / b
  have hEq : (w (t a) - (w a + w (-a) + s a - s (-a)) / 2 + p' * deriv F (p a)) -
      (wg (t a) - (wg a + wg (-a) + sg a - sg (-a)) / 2) =
      (w (t a) - wg (t a)) -
        ((w a - wg a) + (w (-a) - wg (-a)) + (s a - sg a) - (s (-a) - sg (-a))) / 2 +
        p' * deriv F (p a) := by ring
  have hsum :
      |((w a - wg a) + (w (-a) - wg (-a)) + (s a - sg a) - (s (-a) - sg (-a))) / 2| ≤
        (W + S) / b := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h := (abs_sub _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hwa hwna)) hsa)) hsna)
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2 (h.trans_eq (by ring))
  have hpc : |p' * deriv F (p a)| ≤ ((2 * B + 16 * D) * M) / b := calc
    _ ≤ M * ((2 * B + 16 * D) / b) := by
      rw [abs_mul]
      exact mul_le_mul hp' hPbound (abs_nonneg _) hM
    _ = _ := by ring
  rw [hEq]
  exact ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hwt hsum)) hpc)).trans_eq
    (by unfold K; ring)

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.central_critical_location_bound,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centered_poisson_binary_critical_profile_slope_comparison] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
