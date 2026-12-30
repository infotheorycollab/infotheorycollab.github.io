import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.OptimalKKT
import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.HighSNRCapacity

/-!
# Item 6: Theorem 7 (Sharpened High-SNR Capacity Expansion for Actual `C(P)`)

Closes Handover Item 6 using the sharper Bregman-identity proof (which gives
`0 ≤ R'(U) - 1 ≤ λ / (1 - λ)` directly from `∫ F U = 0`, `∫ t F U = λ T`, and `L(λ) ≥ 0`,
needing neither Theorem 5 nor tail splitting) and deduces both eq. (40) (`O(e^{-L/2})` / `O(P^{-1/2})`)
and eq. (41) (`log L - 1 - γ + (log L + d + 1)/L + O((log L)^2 / L^2)`) of Theorem 7 for the
actual channel capacity `rayleighCapacity P`.
-/

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity

/-! ### High-SNR Multiplier Parametrization `P(λ)`, `J(λ)`, `R(U)` -/

/-- `C'(P) → 0` as `P → ∞` (since `0 < C'(P) ≤ C(P)/P ≤ log(1+P)/P → 0`). -/
theorem deriv_rayleighCapacity_tendsto_zero (opt : CitedOptimalLaw) :
    Tendsto (deriv rayleighCapacity) atTop (𝓝 0) := by
  refine squeeze_zero' (g := fun P : ℝ => Real.log (1 + P) / P)
    (eventually_atTop.mpr ⟨1, fun P hP =>
      (deriv_rayleighCapacity_pos opt (by linarith)).le⟩)
    (eventually_atTop.mpr ⟨1, fun P hP => ?_⟩) ?_
  · have hP_pos : 0 < P := by linarith
    have htan := rayleighCapacity_le_tangent opt hP_pos le_rfl
    rw [rayleighCapacity_zero] at htan
    have hlog := rayleighCapacity_le_log_B hP_pos.le
    have hle : deriv rayleighCapacity P * P ≤ Real.log (1 + P) := by linarith
    exact (le_div_iff₀ hP_pos).mpr hle
  · -- log(1 + P) / P → 0 as P → ∞
    have h1 : Tendsto (fun P : ℝ => Real.log (1 + P) / (1 + P)) atTop (𝓝 0) := by
      have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      simp only [pow_one, one_mul, add_zero] at h
      exact h.comp (tendsto_const_nhds.add_atTop tendsto_id)
    have h2 : Tendsto (fun P : ℝ => (1 + P) / P) atTop (𝓝 1) := by
      have heq : (fun P : ℝ => (1 + P) / P) =ᶠ[atTop] fun P => P⁻¹ + 1 := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
        field_simp [hP.ne']
      rw [tendsto_congr' heq]
      simpa using tendsto_inv_atTop_zero.add (tendsto_const_nhds (x := (1 : ℝ)))
    have hmul := h1.mul h2
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
    field_simp [hP.ne', (show 1 + P ≠ 0 by linarith)]

/-- Every `λ ∈ (0, C'(1))` is attained by a unique `P > 1` with `C'(P) = λ`. -/
theorem existsUnique_power_of_multiplier (opt : CitedOptimalLaw)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < deriv rayleighCapacity 1) :
    ∃! P : ℝ, 0 < P ∧ deriv rayleighCapacity P = lam := by
  obtain ⟨P_hi, hP_hi_ge, hP_hi_lt⟩ : ∃ P_hi ≥ (1 : ℝ), deriv rayleighCapacity P_hi < lam := by
    have hev := (deriv_rayleighCapacity_tendsto_zero opt).eventually (gt_mem_nhds hlam0)
    rw [eventually_atTop] at hev
    obtain ⟨M, hM⟩ := hev
    exact ⟨max M 1, le_max_right _ _, hM (max M 1) (le_max_left _ _)⟩
  have hcont : ContinuousOn (deriv rayleighCapacity) (Icc 1 P_hi) :=
    (continuousOn_deriv_rayleighCapacity opt).mono fun x hx => lt_of_lt_of_le zero_lt_one hx.1
  obtain ⟨P, hP_mem, hP_eq⟩ := intermediate_value_Icc' hP_hi_ge hcont ⟨hP_hi_lt.le, hlam1.le⟩
  have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one hP_mem.1
  refine ⟨P, ⟨hP_pos, hP_eq⟩, fun P' ⟨hP'_pos, hP'_eq⟩ => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd (hP'_eq.trans hP_eq.symm)
      (ne_of_gt (deriv_rayleighCapacity_strictAntiOn opt hP'_pos hP_pos hlt))
  · exact absurd (hP'_eq.trans hP_eq.symm)
      (ne_of_lt (deriv_rayleighCapacity_strictAntiOn opt hP_pos hP'_pos hgt))

/-- Upper multiplier threshold `λ_* = min (1/2) (C'(1)) > 0`. -/
noncomputable def highSnrLamMax (opt : CitedOptimalLaw) : ℝ :=
  min (1 / 2) (deriv rayleighCapacity 1)

lemma highSnrLamMax_pos (opt : CitedOptimalLaw) : 0 < highSnrLamMax opt :=
  lt_min (by norm_num) (deriv_rayleighCapacity_pos opt one_pos)

lemma highSnrLamMax_le_half (opt : CitedOptimalLaw) : highSnrLamMax opt ≤ 1 / 2 :=
  min_le_left _ _

lemma highSnrLamMax_le_deriv_one (opt : CitedOptimalLaw) :
    highSnrLamMax opt ≤ deriv rayleighCapacity 1 :=
  min_le_right _ _

/-- Inverse power map `P(λ)` on `(0, λ_*)`, returning the unique `P > 0` with `C'(P) = λ`. -/
noncomputable def powerOfLam (opt : CitedOptimalLaw) (lam : ℝ) : ℝ :=
  if h : 0 < lam ∧ lam < deriv rayleighCapacity 1 then
    (existsUnique_power_of_multiplier opt h.1 h.2).choose
  else 1

lemma powerOfLam_spec (opt : CitedOptimalLaw) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < deriv rayleighCapacity 1) :
    0 < powerOfLam opt lam ∧ deriv rayleighCapacity (powerOfLam opt lam) = lam := by
  unfold powerOfLam
  rw [dif_pos ⟨hlam0, hlam1⟩]
  exact (existsUnique_power_of_multiplier opt hlam0 hlam1).choose_spec.1

lemma powerOfLam_deriv_eq (opt : CitedOptimalLaw) {P : ℝ} (hP : 0 < P)
    (hlt : deriv rayleighCapacity P < deriv rayleighCapacity 1) :
    powerOfLam opt (deriv rayleighCapacity P) = P := by
  have hpos := deriv_rayleighCapacity_pos opt hP
  unfold powerOfLam
  rw [dif_pos ⟨hpos, hlt⟩]
  exact ((existsUnique_power_of_multiplier opt hpos hlt).choose_spec.2 P ⟨hP, rfl⟩).symm

lemma powerOfLam_strictAntiOn (opt : CitedOptimalLaw) :
    StrictAntiOn (powerOfLam opt) (Ioo 0 (deriv rayleighCapacity 1)) := by
  intro l₁ hl₁ l₂ hl₂ hlt
  obtain ⟨hP₁, hE₁⟩ := powerOfLam_spec opt hl₁.1 hl₁.2
  obtain ⟨hP₂, hE₂⟩ := powerOfLam_spec opt hl₂.1 hl₂.2
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with heq | hgt
  · rw [heq, hE₂] at hE₁; linarith
  · have h_anti : deriv rayleighCapacity (powerOfLam opt l₂) < deriv rayleighCapacity (powerOfLam opt l₁) :=
      deriv_rayleighCapacity_strictAntiOn opt hP₁ hP₂ hgt
    rw [hE₁, hE₂] at h_anti; linarith

lemma powerOfLam_continuousAt (opt : CitedOptimalLaw) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < deriv rayleighCapacity 1) :
    ContinuousAt (powerOfLam opt) lam := by
  obtain ⟨hP, hE⟩ := powerOfLam_spec opt hlam0 hlam1
  rw [Metric.continuousAt_iff]
  intro ε hε
  let P_lo := max (powerOfLam opt lam - ε / 2) (powerOfLam opt lam / 2)
  let P_hi := powerOfLam opt lam + ε / 2
  have hPlo_pos : 0 < P_lo := lt_of_lt_of_le (half_pos hP) (le_max_right _ _)
  have hPlo_lt : P_lo < powerOfLam opt lam := max_lt (by linarith) (half_lt_self hP)
  have hPhi_pos : 0 < P_hi := by dsimp [P_hi]; linarith
  have hPhi_gt : powerOfLam opt lam < P_hi := by dsimp [P_hi]; linarith
  have hl_hi : lam < deriv rayleighCapacity P_lo := by
    rw [← hE]; exact deriv_rayleighCapacity_strictAntiOn opt hPlo_pos hP hPlo_lt
  have hl_lo : deriv rayleighCapacity P_hi < lam := by
    rw [← hE]; exact deriv_rayleighCapacity_strictAntiOn opt hP hPhi_pos hPhi_gt
  let δ := min (min (deriv rayleighCapacity P_lo - lam) (lam - deriv rayleighCapacity P_hi))
    (min lam (deriv rayleighCapacity 1 - lam))
  have hδ : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (lt_min hlam0 (by linarith))
  refine ⟨δ, hδ, fun l' hl' => ?_⟩
  rw [Real.dist_eq, abs_lt] at hl' ⊢
  have hl'0 : 0 < l' := by have : δ ≤ lam := le_trans (min_le_right _ _) (min_le_left _ _); linarith
  have hl'1 : l' < deriv rayleighCapacity 1 := by
    have : δ ≤ deriv rayleighCapacity 1 - lam := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  obtain ⟨hP', hE'⟩ := powerOfLam_spec opt hl'0 hl'1
  have hl'_lt : l' < deriv rayleighCapacity P_lo := by
    have : δ ≤ deriv rayleighCapacity P_lo - lam := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  have hl'_gt : deriv rayleighCapacity P_hi < l' := by
    have : δ ≤ lam - deriv rayleighCapacity P_hi := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith
  have h1 : P_lo < powerOfLam opt l' := by
    by_contra h; push Not at h
    rcases eq_or_lt_of_le h with heq | hlt
    · rw [heq] at hE'; linarith
    · have h_anti : deriv rayleighCapacity P_lo < deriv rayleighCapacity (powerOfLam opt l') :=
        deriv_rayleighCapacity_strictAntiOn opt hP' hPlo_pos hlt
      rw [hE'] at h_anti; linarith
  have h2 : powerOfLam opt l' < P_hi := by
    by_contra h; push Not at h
    rcases eq_or_lt_of_le h with heq | hlt
    · rw [← heq] at hE'; linarith
    · have h_anti : deriv rayleighCapacity (powerOfLam opt l') < deriv rayleighCapacity P_hi :=
        deriv_rayleighCapacity_strictAntiOn opt hPhi_pos hP' hlt
      rw [hE'] at h_anti; linarith
  have hPlo_ge : powerOfLam opt lam - ε / 2 ≤ P_lo := le_max_left _ _
  have hPhi_eq : P_hi = powerOfLam opt lam + ε / 2 := rfl
  constructor <;> linarith

/-- Dual potential `J(λ) = C(P(λ)) - λ (1 + P(λ))` as a function of `λ`. -/
noncomputable def dualJOfLam (opt : CitedOptimalLaw) (lam : ℝ) : ℝ :=
  optDualJ opt (powerOfLam opt lam)

/-- `J'(λ) = -(1 + P(λ))` on `(0, C'(1))`. -/
theorem hasDerivAt_dualJOfLam (opt : CitedOptimalLaw) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < deriv rayleighCapacity 1) :
    HasDerivAt (dualJOfLam opt) (-(1 + powerOfLam opt lam)) lam := by
  obtain ⟨hP, hE⟩ := powerOfLam_spec opt hlam0 hlam1
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hcont := powerOfLam_continuousAt opt hlam0 hlam1
  -- Squeeze slope between -(1 + P(lam + t)) and -(1 + P(lam))!
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hev := (Metric.continuousAt_iff.mp hcont) ε hε
  obtain ⟨δ₁, hδ₁, hδ₁_prop⟩ := hev
  let δ := min δ₁ (min lam (deriv rayleighCapacity 1 - lam))
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hlam0 (by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun t ht ht0 => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_lt] at ht
  have hl'0 : 0 < lam + t := by have : δ ≤ lam := le_trans (min_le_right _ _) (min_le_left _ _); linarith
  have hl'1 : lam + t < deriv rayleighCapacity 1 := by
    have : δ ≤ deriv rayleighCapacity 1 - lam := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  obtain ⟨hP', hE'⟩ := powerOfLam_spec opt hl'0 hl'1
  have htan1 := rayleighCapacity_le_tangent opt hP hP'.le
  have htan2 := rayleighCapacity_le_tangent opt hP' hP.le
  rw [hE] at htan1; rw [hE'] at htan2
  -- From htan1 and htan2:
  -- J(lam + t) - J(lam) ≤ -t * (1 + P(lam + t)) and J(lam + t) - J(lam) ≥ -t * (1 + P(lam))
  have hdiff_le : dualJOfLam opt (lam + t) - dualJOfLam opt lam ≤ -t * (1 + powerOfLam opt (lam + t)) := by
    dsimp [dualJOfLam, optDualJ]; rw [hE, hE']; linarith [htan1]
  have hdiff_ge : -t * (1 + powerOfLam opt lam) ≤ dualJOfLam opt (lam + t) - dualJOfLam opt lam := by
    dsimp [dualJOfLam, optDualJ]; rw [hE, hE']; linarith [htan2]
  have hclose : |powerOfLam opt (lam + t) - powerOfLam opt lam| < ε := by
    have hball : dist (lam + t) lam < δ₁ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_lt]
      have : δ ≤ δ₁ := min_le_left _ _
      constructor <;> linarith
    simpa [Real.dist_eq] using hδ₁_prop hball
  rw [Real.dist_eq, smul_eq_mul, inv_mul_eq_div]
  rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
  · have h1 : -(1 + powerOfLam opt (lam + t)) ≤ (dualJOfLam opt (lam + t) - dualJOfLam opt lam) / t := by
      rw [le_div_iff_of_neg ht_neg]; nlinarith
    have h2 : (dualJOfLam opt (lam + t) - dualJOfLam opt lam) / t ≤ -(1 + powerOfLam opt lam) := by
      rw [div_le_iff_of_neg ht_neg]; nlinarith
    rw [abs_lt] at hclose ⊢; constructor <;> linarith
  · have h1 : -(1 + powerOfLam opt lam) ≤ (dualJOfLam opt (lam + t) - dualJOfLam opt lam) / t := by
      rw [le_div_iff₀ ht_pos]; nlinarith
    have h2 : (dualJOfLam opt (lam + t) - dualJOfLam opt lam) / t ≤ -(1 + powerOfLam opt (lam + t)) := by
      rw [div_le_iff₀ ht_pos]; nlinarith
    rw [abs_lt] at hclose ⊢; constructor <;> linarith

/-- `R(U) = exp(h + J(e^{-U}))` as a function of `U = log(1/λ)`. -/
noncomputable def ROfU (opt : CitedOptimalLaw) (U : ℝ) : ℝ :=
  Real.exp (rayleighH + dualJOfLam opt (Real.exp (-U)))

lemma hasDerivAt_ROfU (opt : CitedOptimalLaw) {U : ℝ}
    (hU : Real.log (deriv rayleighCapacity 1)⁻¹ < U) :
    HasDerivAt (ROfU opt)
      (ROfU opt U * Real.exp (-U) * (1 + powerOfLam opt (Real.exp (-U)))) U := by
  have hlam0 : 0 < Real.exp (-U) := Real.exp_pos _
  have hlam1 : Real.exp (-U) < deriv rayleighCapacity 1 := by
    have h1 := Real.exp_lt_exp.mpr (neg_lt_neg hU)
    rw [Real.exp_neg (Real.log (deriv rayleighCapacity 1)⁻¹),
      Real.exp_log (inv_pos.mpr (deriv_rayleighCapacity_pos opt one_pos)), inv_inv] at h1
    exact h1
  have h1 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-U)) U := by
    have h0 : HasDerivAt (fun u : ℝ => -u) (-1) U := (hasDerivAt_id U).neg
    convert h0.exp using 1; ring
  have h2 : HasDerivAt (fun u : ℝ => dualJOfLam opt (Real.exp (-u)))
      (-(1 + powerOfLam opt (Real.exp (-U))) * (-Real.exp (-U))) U := by
    simpa [Function.comp_def] using (hasDerivAt_dualJOfLam opt hlam0 hlam1).comp U h1
  have h3 : HasDerivAt (fun u : ℝ => rayleighH + dualJOfLam opt (Real.exp (-u)))
      (-(1 + powerOfLam opt (Real.exp (-U))) * (-Real.exp (-U))) U :=
    h2.const_add rayleighH
  have h4 := h3.exp
  unfold ROfU
  convert h4 using 1
  ring

/-! ### The Two Bregman Identities and Sharp Derivative Bound `0 ≤ R'(U) - 1 ≤ λ / (1 - λ)` -/

/-- **Identity 1:** At any optimal law `μ_P` (`P > 0`), `∫₀^∞ F(t) U(t) dt = 0`. -/
lemma integral_F_mul_U_eq_zero (opt : CitedOptimalLaw) {P : ℝ} (hP : 0 < P) :
    ∫ t in Ioi (0 : ℝ),
      exponentialMixture (optCoeffs opt hP) (opt.law P hP).r t *
        contactIntegrand (optCoeffs opt hP) (opt.law P hP).r (deriv rayleighCapacity P) t = 0 := by
  have : NeZero (opt.card P) := ⟨(opt.card_pos hP).ne'⟩
  let a := optCoeffs opt hP
  let r := (opt.law P hP).r
  let lam := deriv rayleighCapacity P
  have heq : (fun t => exponentialMixture a r t * contactIntegrand a r lam t) =
      fun t => ∑ i, a i * (Real.exp (-r i * t) * contactIntegrand a r lam t) := by
    ext t; unfold exponentialMixture; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [heq, integral_finsetSum _ fun i _ =>
    (integrable_exp_contactIntegrand (optCoeffs_pos opt hP) lam ((opt.law P hP).hr_pos i)).const_mul _]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_const_mul]
  have hzero := (optimal_contactLaplace_kkt opt hP).2.1 i
  change a i * contactLaplace a r lam (r i) = 0
  rw [hzero, mul_zero]

/-- Helper: `deriv (contactLaplace a r lam) z = -∫₀^∞ t e^{-zt} U(t) dt` for `z > 0`. -/
lemma deriv_contactLaplace_eq_neg_integral {m : ℕ} [NeZero m] {a r : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (lam : ℝ) {z : ℝ} (hz : 0 < z) :
    deriv (contactLaplace a r lam) z =
      -(∫ t in Ioi (0 : ℝ), t * Real.exp (-z * t) * contactIntegrand a r lam t) := by
  have h := iteratedDeriv_laplace (V := contactIntegrand a r lam)
    (fun w hw => integrable_exp_contactIntegrand ha lam hw) 1 hz
  rw [iteratedDeriv_one] at h
  unfold contactLaplace
  rw [h]; simp only [pow_one, neg_mul, one_mul, integral_neg]

private lemma tendsto_t_F_U_atTop {m : ℕ} [NeZero m] {a r : Fin m → ℝ}
    (ha_pos : ∀ i, 0 < a i) (hr_pos : ∀ i, 0 < r i) (lam : ℝ) :
    Tendsto (fun t => t * exponentialMixture a r t * contactIntegrand a r lam t) atTop (𝓝 0) := by
  let F := exponentialMixture a r
  let U := contactIntegrand a r lam
  obtain ⟨r_min, _, hr_min⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  have hr_min_pos : 0 < r r_min := hr_pos r_min
  have hF_le : ∀ t ≥ 0, F t ≤ (∑ i, a i) * Real.exp (-r r_min * t) := fun t ht => by
    dsimp [F]; unfold exponentialMixture; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [hr_min i (Finset.mem_univ i)])) (ha_pos i).le
  have hF_ge : ∀ t ≥ 0, a r_min * Real.exp (-r r_min * t) ≤ F t := fun t _ => by
    dsimp [F]; unfold exponentialMixture
    exact Finset.single_le_sum (f := fun i => a i * Real.exp (-r i * t))
      (fun i _ => mul_nonneg (ha_pos i).le (Real.exp_nonneg _)) (Finset.mem_univ r_min)
  let C0 := |Real.log (a r_min)| + |Real.log (∑ i, a i)| + r r_min + |lam| + 1
  have hdom : Tendsto (fun t : ℝ => (∑ i, a i) * C0 * ((t + t ^ 2) * Real.exp (-r r_min * t))) atTop (𝓝 0) := by
    have hpow : ∀ k : ℕ, Tendsto (fun t : ℝ => t ^ k * Real.exp (-r r_min * t)) atTop (𝓝 0) := fun k => by
      have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
        (tendsto_id.const_mul_atTop hr_min_pos)
      have hs := h.const_mul (r r_min ^ k)⁻¹
      rw [mul_zero] at hs
      refine hs.congr fun t => ?_
      dsimp; rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hr_min_pos.ne'), one_mul, neg_mul]
    have h12 := (hpow 1).add (hpow 2)
    simp only [pow_one, add_zero] at h12
    simpa [add_mul] using h12.const_mul ((∑ i, a i) * C0)
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht0 : 0 < t := by linarith
  have hlogt : |Real.log t| ≤ t := by
    rw [abs_of_nonneg (Real.log_nonneg ht)]; exact Real.log_le_self ht0.le
  have hlogF_lo : Real.log (a r_min) - r r_min * t ≤ Real.log (F t) := by
    have h1 := Real.log_le_log (mul_pos (ha_pos r_min) (Real.exp_pos _)) (hF_ge t ht0.le)
    rw [Real.log_mul (ha_pos r_min).ne' (Real.exp_pos _).ne', Real.log_exp] at h1; linarith
  have hlogF_hi : Real.log (F t) ≤ Real.log (∑ i, a i) := by
    have hsum_pos : 0 < ∑ i, a i := Finset.sum_pos (fun i _ => ha_pos i) Finset.univ_nonempty
    have hle : F t ≤ ∑ i, a i := by
      calc F t ≤ (∑ i, a i) * Real.exp (-r r_min * t) := hF_le t ht0.le
        _ ≤ (∑ i, a i) * 1 := mul_le_mul_of_nonneg_left
            (Real.exp_le_one_iff.mpr (by nlinarith [hr_min_pos])) hsum_pos.le
        _ = ∑ i, a i := mul_one _
    exact Real.log_le_log (exponentialMixture_pos ha_pos t) hle
  have hU_abs : |U t| ≤ C0 * (1 + t) := by
    dsimp [U]; unfold contactIntegrand
    rw [Real.log_mul ht0.ne' (exponentialMixture_pos ha_pos t).ne']
    have hlogF_abs : |Real.log (F t)| ≤ |Real.log (a r_min)| + |Real.log (∑ i, a i)| + r r_min * t := by
      rw [abs_le]; constructor
      · linarith [neg_abs_le (Real.log (a r_min)), abs_nonneg (Real.log (∑ i, a i))]
      · linarith [le_abs_self (Real.log (∑ i, a i)), abs_nonneg (Real.log (a r_min)),
          mul_nonneg hr_min_pos.le ht0.le]
    have h1 : |Real.log t + Real.log (F t) + lam * t| ≤ |Real.log t| + |Real.log (F t)| + |lam| * t := by
      calc |Real.log t + Real.log (F t) + lam * t|
          ≤ |Real.log t + Real.log (F t)| + |lam * t| := abs_add_le _ _
        _ ≤ |Real.log t| + |Real.log (F t)| + |lam| * t := by
            rw [abs_mul, abs_of_pos ht0]; linarith [abs_add_le (Real.log t) (Real.log (F t))]
    dsimp [C0]
    nlinarith [abs_nonneg (Real.log (a r_min)), abs_nonneg (Real.log (∑ i, a i)), abs_nonneg lam]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos ht0, abs_of_pos (exponentialMixture_pos ha_pos t)]
  calc t * F t * |U t|
      ≤ t * ((∑ i, a i) * Real.exp (-r r_min * t)) * (C0 * (1 + t)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (hF_le t ht0.le) ht0.le) hU_abs (abs_nonneg _) ?_
        exact mul_nonneg ht0.le (mul_nonneg (Finset.sum_nonneg fun i _ => (ha_pos i).le) (Real.exp_nonneg _))
    _ = (∑ i, a i) * C0 * ((t + t ^ 2) * Real.exp (-r r_min * t)) := by ring

/-- **Identity 2:** At any optimal law `μ_P` (`P > 0`),
`∫₀^∞ t F(t) U(t) dt = λ * (1 + P) * M(P)`. -/
lemma integral_t_F_mul_U_eq_lam_T (opt : CitedOptimalLaw) {P : ℝ} (hP : 0 < P) :
    ∫ t in Ioi (0 : ℝ),
      t * exponentialMixture (optCoeffs opt hP) (opt.law P hP).r t *
        contactIntegrand (optCoeffs opt hP) (opt.law P hP).r (deriv rayleighCapacity P) t =
      deriv rayleighCapacity P * ((1 + P) * optScaleM opt P) := by
  have : NeZero (opt.card P) := ⟨(opt.card_pos hP).ne'⟩
  let a := optCoeffs opt hP
  let r := (opt.law P hP).r
  let lam := deriv rayleighCapacity P
  let F := exponentialMixture a r
  let F' : ℝ → ℝ := fun t => ∑ i, (-r i * a i) * Real.exp (-r i * t)
  let U := contactIntegrand a r lam
  have ha_pos := optCoeffs_pos opt hP
  have hr_pos := (opt.law P hP).hr_pos
  have hct := (optimal_contactLaplace_kkt opt hP).2.2
  have hr0 : r ⟨0, opt.card_pos hP⟩ = 1 := (opt.law P hP).hr_zero_atom (opt.card_pos hP)
  -- Integrability of t * e^{-z t} * U(t) for any z > 0
  have hint_tU : ∀ {z : ℝ}, 0 < z →
      IntegrableOn (fun t => t * Real.exp (-z * t) * U t) (Ioi (0 : ℝ)) := by
    intro z hz
    have hhalf := integrable_exp_contactIntegrand (r := r) ha_pos lam (half_pos hz)
    have hmeas : AEStronglyMeasurable (fun t => t * Real.exp (-z * t) * U t) (volume.restrict (Ioi (0 : ℝ))) := by
      have h1 : AEStronglyMeasurable (fun t => t * Real.exp (-(z / 2) * t)) (volume.restrict (Ioi (0 : ℝ))) := by fun_prop
      have heq : (fun t => t * Real.exp (-z * t) * U t) =
          fun t => (t * Real.exp (-(z / 2) * t)) * (Real.exp (-(z / 2) * t) * U t) := by
        ext t; rw [show -z * t = -(z / 2) * t + -(z / 2) * t by ring, Real.exp_add]; ring
      rw [heq]; exact h1.mul hhalf.aestronglyMeasurable
    have hbdd : ∀ t > 0, t * Real.exp (-(z / 2) * t) ≤ (z / 2)⁻¹ := by
      intro t ht
      have h1 := Real.add_one_le_exp ((z / 2) * t)
      have h2 : (z / 2) * t ≤ Real.exp ((z / 2) * t) := by linarith
      have h3 : t * Real.exp (-(z / 2) * t) = ((z / 2) * t) / ((z / 2) * Real.exp ((z / 2) * t)) := by
        rw [show -(z / 2) * t = -((z / 2) * t) by ring, Real.exp_neg]
        field_simp [(half_pos hz).ne', (Real.exp_pos _).ne']
      rw [h3, div_le_iff₀ (mul_pos (half_pos hz) (Real.exp_pos _))]
      have hmul := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (half_pos hz).le)
      rw [← mul_assoc, inv_mul_cancel₀ (half_pos hz).ne', one_mul] at hmul
      nlinarith [half_pos hz]
    refine (hhalf.norm.const_mul (z / 2)⁻¹).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hsplit : t * Real.exp (-z * t) * U t =
        (t * Real.exp (-(z / 2) * t)) * (Real.exp (-(z / 2) * t) * U t) := by
      rw [show -z * t = -(z / 2) * t + -(z / 2) * t by ring, Real.exp_add]; ring
    rw [hsplit, norm_mul, Real.norm_of_nonneg (mul_nonneg ht.le (Real.exp_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hbdd t ht) (norm_nonneg _)
  -- Step A: ∫ t F U = -∫ t F' U (both equal -a_0 L'(1) and +a_0 L'(1) respectively, using r_0 = 1 and L'(r_i) = 0 for i ≥ 1)
  have hF_eq_neg_F' : (∫ t in Ioi (0 : ℝ), t * F t * U t) = -(∫ t in Ioi (0 : ℝ), t * F' t * U t) := by
    have h1 : (∫ t in Ioi (0 : ℝ), t * F t * U t) =
        ∑ i, a i * (-(deriv (contactLaplace a r lam) (r i))) := by
      have heq : (fun t => t * F t * U t) = fun t => ∑ i, a i * (t * Real.exp (-r i * t) * U t) := by
        ext t; dsimp [F]; unfold exponentialMixture; rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [heq, integral_finsetSum _ fun i _ => (hint_tU (hr_pos i)).const_mul _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul, deriv_contactLaplace_eq_neg_integral ha_pos lam (hr_pos i), neg_neg]
    have h2 : (∫ t in Ioi (0 : ℝ), t * F' t * U t) =
        ∑ i, (-r i * a i) * (-(deriv (contactLaplace a r lam) (r i))) := by
      have heq : (fun t => t * F' t * U t) = fun t => ∑ i, (-r i * a i) * (t * Real.exp (-r i * t) * U t) := by
        ext t; dsimp [F']; rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [heq, integral_finsetSum _ fun i _ => (hint_tU (hr_pos i)).const_mul _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul, deriv_contactLaplace_eq_neg_integral ha_pos lam (hr_pos i), neg_neg]
    rw [h1, h2, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.1 = 0
    · have hi0 : i = ⟨0, opt.card_pos hP⟩ := Fin.ext hi
      rw [hi0, hr0]; ring
    · have hder0 : deriv (contactLaplace a r lam) (r i) = 0 := hct.2.1 i (Nat.pos_of_ne_zero hi)
      rw [hder0]; ring
  -- Step B: ∫ (t F U)' = 0 on (0, ∞) via FTC (integral_Ioi_of_hasDerivAt_of_tendsto')
  have hderiv_tFU : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun s => s * F s * U s)
        (F t * U t + t * F' t * U t + (F t + t * F' t + lam * (t * F t))) t := by
    intro t ht
    have hF_pos : 0 < F t := exponentialMixture_pos ha_pos t
    have hF_d : HasDerivAt F (F' t) t := by
      dsimp [F, F']; unfold exponentialMixture
      refine HasDerivAt.fun_sum fun i _ => ?_
      have he : HasDerivAt (fun s => Real.exp (-r i * s)) (-r i * Real.exp (-r i * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-r i)).exp
      convert he.const_mul (a i) using 1; ring
    have htF_d : HasDerivAt (fun s => s * F s) (F t + t * F' t) t := by
      convert (hasDerivAt_id t).mul hF_d using 1
      · ext s; rfl
      · simp only [id_eq]; ring
    have hU_d : HasDerivAt U ((F t + t * F' t) / (t * F t) + lam) t := by
      dsimp [U]; unfold contactIntegrand
      exact (htF_d.log (mul_pos ht hF_pos).ne').add (by simpa using (hasDerivAt_id t).const_mul lam)
    convert htF_d.mul hU_d using 1
    have ht_ne : t ≠ 0 := (Set.mem_Ioi.mp ht).ne'
    field_simp [ht_ne, hF_pos.ne']
  -- Integrability of each piece of the derivative
  have hint_FU : IntegrableOn (fun t => F t * U t) (Ioi (0 : ℝ)) := by
    have heq : (fun t => F t * U t) = fun t => ∑ i, a i * (Real.exp (-r i * t) * U t) := by
      ext t; dsimp [F]; unfold exponentialMixture; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [heq]; exact integrable_finsetSum _ fun i _ =>
      (integrable_exp_contactIntegrand ha_pos lam (hr_pos i)).const_mul _
  have hint_tF'U : IntegrableOn (fun t => t * F' t * U t) (Ioi (0 : ℝ)) := by
    have heq : (fun t => t * F' t * U t) = fun t => ∑ i, (-r i * a i) * (t * Real.exp (-r i * t) * U t) := by
      ext t; dsimp [F']; rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [heq]; exact integrable_finsetSum _ fun i _ => (hint_tU (hr_pos i)).const_mul _
  have hint_F : IntegrableOn F (Ioi (0 : ℝ)) := by
    dsimp [F]; unfold exponentialMixture
    exact integrable_finsetSum _ fun i _ => (integrable_exp_rate (hr_pos i)).const_mul _
  have hint_tF' : IntegrableOn (fun t => t * F' t) (Ioi (0 : ℝ)) := by
    have heq : (fun t => t * F' t) = fun t => ∑ i, (-r i * a i) * (Real.exp (-r i * t) * t) := by
      ext t; dsimp [F']; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [heq]; exact integrable_finsetSum _ fun i _ => (integrable_time_exp_rate (hr_pos i)).const_mul _
  have hint_tF : IntegrableOn (fun t => t * F t) (Ioi (0 : ℝ)) := by
    have heq : (fun t => t * F t) = fun t => ∑ i, a i * (Real.exp (-r i * t) * t) := by
      ext t; dsimp [F]; unfold exponentialMixture; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [heq]; exact integrable_finsetSum _ fun i _ => (integrable_time_exp_rate (hr_pos i)).const_mul _
  -- Boundary limits: t F(t) U(t) → 0 as t ↓ 0 and as t → ∞
  have hlim0 : Tendsto (fun t => t * F t * U t) (𝓝[>] 0) (𝓝 0) := by
    have hF0 : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) :=
      (by unfold F exponentialMixture; fun_prop : Continuous F).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hF0_pos : 0 < F 0 := exponentialMixture_pos ha_pos 0
    have h1 : Tendsto (fun t => t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.rpow_one, mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero one_pos
    have h2 : Tendsto (fun t => t * F t * Real.log (F t)) (𝓝[>] 0) (𝓝 0) := by
      have ht0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (ht0.mul hF0).mul ((Real.continuousAt_log hF0_pos.ne').tendsto.comp hF0)
    have h3 : Tendsto (fun t => lam * t ^ 2 * F t) (𝓝[>] 0) (𝓝 0) := by
      have ht0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using ((tendsto_const_nhds.mul (ht0.pow 2)).mul hF0)
    have hsum : Tendsto (fun t => F t * (t * Real.log t) + t * F t * Real.log (F t) + lam * t ^ 2 * F t)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using ((hF0.mul h1).add h2).add h3
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    dsimp [U]; unfold contactIntegrand
    rw [Real.log_mul ht'.ne' (exponentialMixture_pos ha_pos t).ne']; ring
  have hlimInf : Tendsto (fun t => t * F t * U t) atTop (𝓝 0) :=
    tendsto_t_F_U_atTop (a := a) (r := r) ha_pos hr_pos lam
  let g_deriv : ℝ → ℝ := fun t => F t * U t + t * F' t * U t + (F t + t * F' t + lam * (t * F t))
  have hg_int : IntegrableOn g_deriv (Ioi (0 : ℝ)) :=
    (hint_FU.add hint_tF'U).add ((hint_F.add hint_tF').add (hint_tF.const_mul lam))
  have hftc_eps : ∀ ε > 0, ∫ t in Ioi ε, g_deriv t = -(ε * F ε * U ε) := by
    intro ε hε
    have h := integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun t ht => hderiv_tFU t (lt_of_lt_of_le hε ht))
      (hg_int.mono_set (Ioi_subset_Ioi hε.le)) hlimInf
    simpa using h
  have hftc : ∫ t in Ioi (0 : ℝ), g_deriv t = 0 := by
    -- Take ε_n = 1/(n+1) ↓ 0; ∫_{Ioi ε_n} g_deriv → ∫_{Ioi 0} g_deriv by DCT, and -(ε_n F U) → 0!
    let ε_seq : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
    have hε_pos : ∀ n, 0 < ε_seq n := fun n => inv_pos.mpr (by positivity)
    have hε_tend : Tendsto ε_seq atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (Eventually.of_forall hε_pos)
    have hrhs_tend : Tendsto (fun n => -(ε_seq n * F (ε_seq n) * U (ε_seq n))) atTop (𝓝 0) := by
      simpa using (hlim0.comp hε_tend).neg
    have hlhs_tend : Tendsto (fun n => ∫ t in Ioi (ε_seq n), g_deriv t) atTop
        (𝓝 (∫ t in Ioi (0 : ℝ), g_deriv t)) := by
      have hcongr : ∀ n, ∫ t in Ioi (ε_seq n), g_deriv t =
          ∫ t in Ioi (0 : ℝ), Set.indicator (Ioi (ε_seq n)) g_deriv t := fun n => by
        rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr (Ioi_subset_Ioi (hε_pos n).le)]
      simp_rw [hcongr]
      refine tendsto_integral_of_dominated_convergence (fun t => ‖g_deriv t‖)
        (fun n => (hg_int.aestronglyMeasurable.indicator measurableSet_Ioi))
        hg_int.norm
        (fun n => by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
          exact norm_indicator_le_norm_self g_deriv t)
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      have hev : ∀ᶠ n in atTop, ε_seq n < t :=
        (hε_tend.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds ht')
      exact tendsto_const_nhds.congr' (hev.mono fun n hn => (Set.indicator_of_mem hn g_deriv).symm)
    have hEq : (fun n => ∫ t in Ioi (ε_seq n), g_deriv t) = fun n => -(ε_seq n * F (ε_seq n) * U (ε_seq n)) :=
      funext fun n => hftc_eps (ε_seq n) (hε_pos n)
    rw [hEq] at hlhs_tend
    exact tendsto_nhds_unique hlhs_tend hrhs_tend
  dsimp only [g_deriv] at hftc
  -- Evaluate the linear pieces: ∫ F + ∫ t F' = 0, ∫ F U = 0, ∫ t F = (1 + P) * M
  have hint_F_add_tF' : (∫ t in Ioi (0 : ℝ), F t) + (∫ t in Ioi (0 : ℝ), t * F' t) = 0 := by
    have hF_val : ∫ t in Ioi (0 : ℝ), F t = ∑ i, a i * (r i)⁻¹ := by
      dsimp [F]; unfold exponentialMixture
      rw [integral_finsetSum _ fun i _ => (integrable_exp_rate (hr_pos i)).const_mul _]
      refine Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, integral_exp_rate (hr_pos i)]
    have htF'_val : ∫ t in Ioi (0 : ℝ), t * F' t = -(∑ i, a i * (r i)⁻¹) := by
      have heq : (fun t => t * F' t) = fun t => ∑ i, (-r i * a i) * (Real.exp (-r i * t) * t) := by
        ext t; dsimp [F']; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [heq, integral_finsetSum _ fun i _ => (integrable_time_exp_rate (hr_pos i)).const_mul _,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul, integral_time_exp_rate (hr_pos i)]
      dsimp [r]; field_simp [(hr_pos i).ne']
    rw [hF_val, htF'_val, add_neg_cancel]
  have hint_tF_val : ∫ t in Ioi (0 : ℝ), t * F t = (1 + P) * optScaleM opt P := by
    have heq : (fun t => t * F t) = fun t => optScaleM opt P * (finiteOutputPdf (opt.law P hP).toFiniteRateInput t * t) := by
      ext t; dsimp [F, a, r]; unfold optCoeffs exponentialMixture finiteOutputPdf expChannelPdf
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [heq, integral_const_mul, integral_t_mul_finiteOutputPdf, optimal_meanPower_eq opt hP]; ring
  have h12 : IntegrableOn (fun t => F t * U t + t * F' t * U t) (Ioi (0 : ℝ)) := hint_FU.add hint_tF'U
  have h34 : IntegrableOn (fun t => F t + t * F' t) (Ioi (0 : ℝ)) := hint_F.add hint_tF'
  have h345 : IntegrableOn (fun t => F t + t * F' t + lam * (t * F t)) (Ioi (0 : ℝ)) :=
    h34.add (hint_tF.const_mul lam)
  rw [integral_add h12 h345, integral_add hint_FU hint_tF'U, integral_add h34 (hint_tF.const_mul lam),
    integral_add hint_F hint_tF', integral_const_mul, integral_F_mul_U_eq_zero opt hP,
    hint_F_add_tF', hint_tF_val] at hftc
  linarith

/-- **Sharp Derivative Bound (`0 ≤ R'(U) - 1 ≤ λ / (1 - λ)`):**
For every `P > 0` with `0 < λ = C'(P) < 1`, letting `T = (1 + P) * M(P)`:
`1 ≤ λ * T` and `λ * T ≤ 1 / (1 - λ)`, hence `0 ≤ λ * T - 1 ≤ λ / (1 - λ)`. -/
theorem sharp_lam_T_bounds (opt : CitedOptimalLaw) {P : ℝ} (hP : 0 < P)
    (hlam1 : deriv rayleighCapacity P < 1) :
    let lam := deriv rayleighCapacity P
    let T := (1 + P) * optScaleM opt P
    0 ≤ lam * T - 1 ∧ lam * T - 1 ≤ lam / (1 - lam) := by
  intro lam T
  have : NeZero (opt.card P) := ⟨(opt.card_pos hP).ne'⟩
  have hlam0 : 0 < lam := deriv_rayleighCapacity_pos opt hP
  let a := optCoeffs opt hP
  let r := (opt.law P hP).r
  let F := exponentialMixture a r
  let U := contactIntegrand a r lam
  have ha_pos := optCoeffs_pos opt hP
  have hr_pos := (opt.law P hP).hr_pos
  have hint_tFU : IntegrableOn (fun t => t * F t * U t) (Ioi (0 : ℝ)) := by
    have heq : (fun t => t * F t * U t) = fun t => ∑ i, a i * (t * Real.exp (-r i * t) * U t) := by
      ext t; dsimp [F]; unfold exponentialMixture; rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [heq]
    refine integrable_finsetSum _ fun i _ => ?_
    have hhalf := integrable_exp_contactIntegrand (r := r) ha_pos lam (half_pos (hr_pos i))
    have hmeas : AEStronglyMeasurable (fun t => t * Real.exp (-r i * t) * U t) (volume.restrict (Ioi (0 : ℝ))) := by
      have h1 : AEStronglyMeasurable (fun t => t * Real.exp (-(r i / 2) * t)) (volume.restrict (Ioi (0 : ℝ))) := by fun_prop
      have heq' : (fun t => t * Real.exp (-r i * t) * U t) =
          fun t => (t * Real.exp (-(r i / 2) * t)) * (Real.exp (-(r i / 2) * t) * U t) := by
        ext t; rw [show -r i * t = -(r i / 2) * t + -(r i / 2) * t by ring, Real.exp_add]; ring
      rw [heq']; exact h1.mul hhalf.aestronglyMeasurable
    refine ((hhalf.norm.const_mul (r i / 2)⁻¹).mono' hmeas ?_).const_mul (a i)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hsplit : t * Real.exp (-r i * t) * U t =
        (t * Real.exp (-(r i / 2) * t)) * (Real.exp (-(r i / 2) * t) * U t) := by
      rw [show -r i * t = -(r i / 2) * t + -(r i / 2) * t by ring, Real.exp_add]; ring
    rw [hsplit, norm_mul, Real.norm_of_nonneg (mul_nonneg ht.le (Real.exp_nonneg _))]
    have hle : t * Real.exp (-(r i / 2) * t) ≤ (r i / 2)⁻¹ := by
      have h1 : (r i / 2) * t ≤ Real.exp ((r i / 2) * t) := by linarith [Real.add_one_le_exp ((r i / 2) * t)]
      have h3 : t * Real.exp (-(r i / 2) * t) = ((r i / 2) * t) / ((r i / 2) * Real.exp ((r i / 2) * t)) := by
        have hri_ne : r i ≠ 0 := (hr_pos i).ne'
        rw [show -(r i / 2) * t = -((r i / 2) * t) by ring, Real.exp_neg]
        field_simp [hri_ne, (Real.exp_pos _).ne']
      rw [h3, div_le_iff₀ (mul_pos (half_pos (hr_pos i)) (Real.exp_pos _))]
      have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (half_pos (hr_pos i)).le)
      rw [← mul_assoc, inv_mul_cancel₀ (half_pos (hr_pos i)).ne', one_mul] at hmul
      nlinarith [half_pos (hr_pos i)]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  have hint_tF : IntegrableOn (fun t => t * F t) (Ioi (0 : ℝ)) := by
    have heq : (fun t => t * F t) = fun t => ∑ i, a i * (Real.exp (-r i * t) * t) := by
      ext t; dsimp [F]; unfold exponentialMixture; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [heq]; exact integrable_finsetSum _ fun i _ => (integrable_time_exp_rate (hr_pos i)).const_mul _
  have hint_tF_val : ∫ t in Ioi (0 : ℝ), t * F t = T := by
    have heq : (fun t => t * F t) = fun t => optScaleM opt P * (finiteOutputPdf (opt.law P hP).toFiniteRateInput t * t) := by
      ext t; dsimp [F, a, r]; unfold optCoeffs exponentialMixture finiteOutputPdf expChannelPdf
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [heq, integral_const_mul, integral_t_mul_finiteOutputPdf, optimal_meanPower_eq opt hP]; dsimp [T]; ring
  have hint_exp : IntegrableOn (fun t => Real.exp (-lam * t)) (Ioi (0 : ℝ)) := integrable_exp_rate hlam0
  have hint_eU : IntegrableOn (fun t => Real.exp (-lam * t) * U t) (Ioi (0 : ℝ)) :=
    integrable_exp_contactIntegrand ha_pos lam hlam0
  -- Bregman 1: ∫ e^{-lam t} (y - 1 - log y) dt = T - 1/lam - L(lam) ≥ 0
  have hB1 : 0 ≤ T - lam⁻¹ - contactLaplace a r lam lam := by
    have hnn : 0 ≤ ∫ t in Ioi (0 : ℝ), (t * F t - Real.exp (-lam * t) - Real.exp (-lam * t) * U t) := by
      refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
      let y := t * Real.exp (lam * t) * F t
      have hy : 0 < y := mul_pos (mul_pos ht (Real.exp_pos _)) (exponentialMixture_pos ha_pos t)
      have hlog_y : Real.log y = U t := by
        dsimp [y, U]; unfold contactIntegrand
        rw [show t * Real.exp (lam * t) * F t = (t * F t) * Real.exp (lam * t) by ring,
          Real.log_mul (mul_pos ht (exponentialMixture_pos ha_pos t)).ne' (Real.exp_pos _).ne',
          Real.log_exp]
      have hineq : 0 ≤ y - 1 - Real.log y := by linarith [Real.log_le_sub_one_of_pos hy]
      have hmul := mul_nonneg (Real.exp_nonneg (-lam * t)) hineq
      have heq : Real.exp (-lam * t) * (y - 1 - Real.log y) =
          t * F t - Real.exp (-lam * t) - Real.exp (-lam * t) * U t := by
        rw [hlog_y]; dsimp [y]
        have hcan : Real.exp (-lam * t) * Real.exp (lam * t) = 1 := by
          rw [← Real.exp_add]; simp
        calc Real.exp (-lam * t) * (t * Real.exp (lam * t) * F t - 1 - U t)
            = t * F t * (Real.exp (-lam * t) * Real.exp (lam * t)) - Real.exp (-lam * t) - Real.exp (-lam * t) * U t := by ring
          _ = t * F t - Real.exp (-lam * t) - Real.exp (-lam * t) * U t := by rw [hcan, mul_one]
      linarith
    have h12 : IntegrableOn (fun t => t * F t - Real.exp (-lam * t)) (Ioi (0 : ℝ)) := hint_tF.sub hint_exp
    rw [integral_sub h12 hint_eU, integral_sub hint_tF hint_exp, hint_tF_val,
      integral_exp_rate hlam0] at hnn
    exact hnn
  -- Bregman 2: ∫ e^{-lam t} (y log y - y + 1) dt = lam * T - T + 1/lam ≥ 0
  have hB2 : 0 ≤ lam * T - T + lam⁻¹ := by
    have hnn : 0 ≤ ∫ t in Ioi (0 : ℝ), (t * F t * U t - t * F t + Real.exp (-lam * t)) := by
      refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
      let y := t * Real.exp (lam * t) * F t
      have hy : 0 < y := mul_pos (mul_pos ht (Real.exp_pos _)) (exponentialMixture_pos ha_pos t)
      have hlog_y : Real.log y = U t := by
        dsimp [y, U]; unfold contactIntegrand
        rw [show t * Real.exp (lam * t) * F t = (t * F t) * Real.exp (lam * t) by ring,
          Real.log_mul (mul_pos ht (exponentialMixture_pos ha_pos t)).ne' (Real.exp_pos _).ne',
          Real.log_exp]
      have hineq : 0 ≤ y * Real.log y - y + 1 := by
        have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
        rw [Real.log_inv] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 hy.le
        rw [mul_sub, mul_inv_cancel₀ hy.ne', mul_one] at h2
        linarith
      have hmul := mul_nonneg (Real.exp_nonneg (-lam * t)) hineq
      have heq : Real.exp (-lam * t) * (y * Real.log y - y + 1) =
          t * F t * U t - t * F t + Real.exp (-lam * t) := by
        rw [hlog_y]; dsimp [y]
        have hcan : Real.exp (-lam * t) * Real.exp (lam * t) = 1 := by
          rw [← Real.exp_add]; simp
        calc Real.exp (-lam * t) * (t * Real.exp (lam * t) * F t * U t - t * Real.exp (lam * t) * F t + 1)
            = t * F t * U t * (Real.exp (-lam * t) * Real.exp (lam * t)) -
              t * F t * (Real.exp (-lam * t) * Real.exp (lam * t)) + Real.exp (-lam * t) := by ring
          _ = t * F t * U t - t * F t + Real.exp (-lam * t) := by rw [hcan, mul_one, mul_one]
      linarith
    have h12 : IntegrableOn (fun t => t * F t * U t - t * F t) (Ioi (0 : ℝ)) := hint_tFU.sub hint_tF
    rw [integral_add h12 hint_exp, integral_sub hint_tFU hint_tF,
      integral_t_F_mul_U_eq_lam_T opt hP, hint_tF_val, integral_exp_rate hlam0] at hnn
    exact hnn
  have hL_nn : 0 ≤ contactLaplace a r lam lam :=
    (optimal_contactLaplace_kkt opt hP).1 lam ⟨hlam0, hlam1.le⟩
  have hlo : 1 ≤ lam * T := by
    have h1 : lam⁻¹ ≤ T := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hlam0.le
    rwa [mul_inv_cancel₀ hlam0.ne'] at h2
  have hhi : lam * T - 1 ≤ lam / (1 - lam) := by
    rw [le_div_iff₀ (by linarith : 0 < 1 - lam)]
    have hmul := mul_le_mul_of_nonneg_left hB2 hlam0.le
    rw [mul_zero, mul_add, mul_sub, mul_inv_cancel₀ hlam0.ne'] at hmul
    nlinarith
  exact ⟨by linarith, hhi⟩

/-- Helper for Theorem 7 eq. (41): derives the `O((log L)^2 / L^2)` log-series expansion from
the `O(e^{-L/2})` implicit-`V` expansion and `V - log V = L + d`. -/
private lemma cap_log_series_from_V {C L V d C₁ : ℝ}
    (hL_ge16 : 16 ≤ L) (hL_ged : 4 * |d| + 16 ≤ L)
    (hV_gt1 : 1 < V) (hV_ge_Lhalf : L / 2 ≤ V) (hV_eq : V - Real.log V = L + d)
    (hC₁ : 0 ≤ C₁)
    (hC1_bound1 : |C - (Real.log V - rayleighH + 1 / V)| ≤ C₁ * Real.exp (-L / 2)) :
    |C - (Real.log L - rayleighH + (Real.log L + d + 1) / L)| ≤
      (C₁ + 64 * (|d| + 2) ^ 2) * (Real.log L) ^ 2 / L ^ 2 := by
  have hL_pos : 0 < L := by linarith
  have hlogL_ge2 : 2 ≤ Real.log L := by
    have hexp1_le4 : Real.exp 1 ≤ 4 := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have h2 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
        have : Real.exp (-1) = Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) := by
          rw [← Real.exp_add]; norm_num
        nlinarith
      rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos 1)] at h2
      linarith
    have : Real.exp 2 ≤ L := by
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) this
  have hlogL_pos : 0 < Real.log L := by linarith
  have hV_le_3L : V ≤ 3 * L := by
    have hlogV : Real.log V ≤ V / 2 := by
      have h1 : Real.log (V / 2) ≤ V / 2 - 1 := Real.log_le_sub_one_of_pos (by linarith)
      rw [Real.log_div (by linarith : V ≠ 0) (by norm_num)] at h1
      have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have : d ≤ |d| := le_abs_self d
    linarith
  have hlog3L : Real.log (3 * L) ≤ 2 * Real.log L := by
    rw [Real.log_mul (by norm_num) hL_pos.ne']
    have hlog3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hVL_abs : |V - L| ≤ (|d| + 2) * Real.log L := by
    have h1 : V - L = Real.log V + d := by linarith
    rw [h1]
    have hlogV_nn : 0 ≤ Real.log V := Real.log_nonneg hV_gt1.le
    have hlogV_le : Real.log V ≤ Real.log (3 * L) := Real.log_le_log (by linarith) hV_le_3L
    calc |Real.log V + d| ≤ |Real.log V| + |d| := abs_add_le _ _
      _ = Real.log V + |d| := by rw [abs_of_nonneg hlogV_nn]
      _ ≤ 2 * Real.log L + |d| := by linarith
      _ ≤ (|d| + 2) * Real.log L := by nlinarith [abs_nonneg d]
  let u := (V - L) / L
  have hu_gt : -(1 / 2 : ℝ) ≤ u := by
    dsimp [u]; rw [le_div_iff₀ hL_pos]; linarith
  have h1u_pos : 0 < 1 + u := by linarith
  have hlog1u_eq : Real.log V - Real.log L = Real.log (1 + u) := by
    rw [← Real.log_div (by linarith : V ≠ 0) hL_pos.ne']
    congr 1; dsimp [u]; field_simp [hL_pos.ne']; ring
  have hlog1u_err : |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
    have hhi : Real.log (1 + u) - u ≤ 0 := by linarith [Real.log_le_sub_one_of_pos h1u_pos]
    have hlo : -(2 * u ^ 2) ≤ Real.log (1 + u) - u := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u_pos)
      rw [Real.log_inv] at h1
      have h2 : u / (1 + u) ≤ Real.log (1 + u) := by
        have : (1 + u)⁻¹ - 1 = -(u / (1 + u)) := by field_simp [h1u_pos.ne']; ring
        linarith
      have h3 : u - u / (1 + u) = u ^ 2 / (1 + u) := by field_simp [h1u_pos.ne']; ring
      have h4 : u ^ 2 / (1 + u) ≤ 2 * u ^ 2 := by
        rw [div_le_iff₀ h1u_pos]; nlinarith [sq_nonneg u]
      linarith
    rw [abs_le]; constructor <;> linarith [sq_nonneg u]
  have hlogV_logL_abs : |Real.log V - Real.log L| ≤ 2 * |u| := by
    rw [hlog1u_eq]
    have h1 : Real.log (1 + u) ≤ u := by linarith [Real.log_le_sub_one_of_pos h1u_pos]
    have h2 : u / (1 + u) ≤ Real.log (1 + u) := by
      have h' := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u_pos)
      rw [Real.log_inv] at h'
      have : (1 + u)⁻¹ - 1 = -(u / (1 + u)) := by field_simp [h1u_pos.ne']; ring
      linarith
    have h3 : -(2 * |u|) ≤ u / (1 + u) := by
      rw [le_div_iff₀ h1u_pos]
      rcases le_or_gt 0 u with hu0 | hu0
      · rw [abs_of_nonneg hu0]; nlinarith
      · rw [abs_of_neg hu0]; nlinarith
    rw [abs_le]; constructor <;> linarith [le_abs_self u, abs_nonneg u]
  have hu_abs : |u| ≤ (|d| + 2) * Real.log L / L := by
    dsimp [u]; rw [abs_div, abs_of_pos hL_pos]
    exact div_le_div_of_nonneg_right hVL_abs hL_pos.le
  have hinv_err : |1 / V - 1 / L| ≤ 2 * |u| / L := by
    have hV_ne : V ≠ 0 := by linarith
    have heq : 1 / V - 1 / L = -(V - L) / (V * L) := by field_simp [hL_pos.ne', hV_ne]; ring
    rw [heq, abs_div, abs_neg, abs_of_pos (mul_pos (by linarith) hL_pos)]
    have h1 : |V - L| / (V * L) ≤ |V - L| / ((L / 2) * L) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (mul_le_mul_of_nonneg_right hV_ge_Lhalf hL_pos.le)
    have h2 : |V - L| / ((L / 2) * L) = 2 * |u| / L := by
      dsimp [u]; rw [abs_div, abs_of_pos hL_pos]; field_simp [hL_pos.ne']
    linarith
  have hexp_le_logsq : Real.exp (-L / 2) ≤ (Real.log L) ^ 2 / L ^ 2 := by
    have hpow3 : (L / 2) ^ 3 / 6 ≤ Real.exp (L / 2) := by
      have h := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ L / 2) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
      norm_num at h; nlinarith
    have hge : L ^ 2 / (Real.log L) ^ 2 ≤ Real.exp (L / 2) := by
      have h1 : L ^ 2 / (Real.log L) ^ 2 ≤ L ^ 2 / 4 :=
        div_le_div_of_nonneg_left (sq_nonneg L) (by norm_num) (by nlinarith)
      have h2 : L ^ 2 / 4 ≤ (L / 2) ^ 3 / 6 := by nlinarith
      linarith
    rw [show -L / 2 = -(L / 2) by ring, Real.exp_neg]
    rw [inv_le_comm₀ (Real.exp_pos _) (div_pos (sq_pos_of_pos hlogL_pos) (sq_pos_of_pos hL_pos)),
      inv_div]
    exact hge
  have hsplit : C - (Real.log L - rayleighH + (Real.log L + d + 1) / L) =
      (C - (Real.log V - rayleighH + 1 / V)) +
      (Real.log (1 + u) - u) +
      (Real.log V - Real.log L) / L +
      (1 / V - 1 / L) := by
    have hVL : V - L = Real.log V + d := by linarith
    rw [← hlog1u_eq]; dsimp [u]; rw [hVL]; ring
  rw [hsplit]
  have htri : |(C - (Real.log V - rayleighH + 1 / V)) +
        (Real.log (1 + u) - u) + (Real.log V - Real.log L) / L + (1 / V - 1 / L)| ≤
      |C - (Real.log V - rayleighH + 1 / V)| +
        |Real.log (1 + u) - u| + |(Real.log V - Real.log L) / L| + |1 / V - 1 / L| := by
    have h1 := abs_add_le ((C - (Real.log V - rayleighH + 1 / V)) + (Real.log (1 + u) - u) +
      (Real.log V - Real.log L) / L) (1 / V - 1 / L)
    have h2 := abs_add_le ((C - (Real.log V - rayleighH + 1 / V)) + (Real.log (1 + u) - u))
      ((Real.log V - Real.log L) / L)
    have h3 := abs_add_le (C - (Real.log V - rayleighH + 1 / V)) (Real.log (1 + u) - u)
    linarith
  have hterm1 : |C - (Real.log V - rayleighH + 1 / V)| ≤ C₁ * (Real.log L) ^ 2 / L ^ 2 := by
    have := hC1_bound1.trans (mul_le_mul_of_nonneg_left hexp_le_logsq hC₁)
    rwa [← mul_div_assoc] at this
  have hterm2 : |Real.log (1 + u) - u| ≤ 2 * (|d| + 2) ^ 2 * (Real.log L) ^ 2 / L ^ 2 := by
    have husq : u ^ 2 ≤ ((|d| + 2) * Real.log L / L) ^ 2 := by
      rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg u) hu_abs 2
    have : 2 * ((|d| + 2) * Real.log L / L) ^ 2 = 2 * (|d| + 2) ^ 2 * (Real.log L) ^ 2 / L ^ 2 := by ring
    linarith
  have hlogL_le_sq : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith [hlogL_ge2]
  have hterm3 : |(Real.log V - Real.log L) / L| ≤ 2 * (|d| + 2) * (Real.log L) ^ 2 / L ^ 2 := by
    rw [abs_div, abs_of_pos hL_pos]
    have h1 : |Real.log V - Real.log L| / L ≤ 2 * |u| / L :=
      div_le_div_of_nonneg_right hlogV_logL_abs hL_pos.le
    have h2 : 2 * |u| / L ≤ 2 * ((|d| + 2) * Real.log L / L) / L :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu_abs (by norm_num)) hL_pos.le
    have h3 : 2 * ((|d| + 2) * Real.log L / L) / L = 2 * (|d| + 2) * Real.log L / L ^ 2 := by ring
    have h4 : 2 * (|d| + 2) * Real.log L / L ^ 2 ≤ 2 * (|d| + 2) * (Real.log L) ^ 2 / L ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogL_le_sq (by positivity)) (sq_nonneg L)
    linarith
  have hterm4 : |1 / V - 1 / L| ≤ 2 * (|d| + 2) * (Real.log L) ^ 2 / L ^ 2 := by
    have h2 : 2 * |u| / L ≤ 2 * ((|d| + 2) * Real.log L / L) / L :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu_abs (by norm_num)) hL_pos.le
    have h3 : 2 * ((|d| + 2) * Real.log L / L) / L = 2 * (|d| + 2) * Real.log L / L ^ 2 := by ring
    have h4 : 2 * (|d| + 2) * Real.log L / L ^ 2 ≤ 2 * (|d| + 2) * (Real.log L) ^ 2 / L ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogL_le_sq (by positivity)) (sq_nonneg L)
    linarith
  have hsum_coeff : C₁ + 2 * (|d| + 2) ^ 2 + 2 * (|d| + 2) + 2 * (|d| + 2) ≤ C₁ + 64 * (|d| + 2) ^ 2 := by
    nlinarith [abs_nonneg d]
  have hmul_pos : 0 ≤ (Real.log L) ^ 2 / L ^ 2 := by positivity
  calc |C - (Real.log V - rayleighH + 1 / V) + (Real.log (1 + u) - u) +
        (Real.log V - Real.log L) / L + (1 / V - 1 / L)|
      ≤ C₁ * (Real.log L) ^ 2 / L ^ 2 + 2 * (|d| + 2) ^ 2 * (Real.log L) ^ 2 / L ^ 2 +
          2 * (|d| + 2) * (Real.log L) ^ 2 / L ^ 2 + 2 * (|d| + 2) * (Real.log L) ^ 2 / L ^ 2 := by linarith
    _ = (C₁ + 2 * (|d| + 2) ^ 2 + 2 * (|d| + 2) + 2 * (|d| + 2)) * ((Real.log L) ^ 2 / L ^ 2) := by ring
    _ ≤ (C₁ + 64 * (|d| + 2) ^ 2) * ((Real.log L) ^ 2 / L ^ 2) := mul_le_mul_of_nonneg_right hsum_coeff hmul_pos
    _ = (C₁ + 64 * (|d| + 2) ^ 2) * (Real.log L) ^ 2 / L ^ 2 := by ring

/-! ### Full Theorem 7: Both eq. (40) (`O(e^{-L/2})` / `O(P^{-1/2})`) and eq. (41) -/

/-- **Theorem 7 (Sharpened High-SNR Capacity Expansion for Actual `C(P)`):**
There exists a finite constant `d ∈ ℝ` such that, letting `V > 1` be the unique root larger
than `1` of `V - log V = L + d` for sufficiently large `L = log(1 + P)`:
1. `|C(P) - (log V - 1 - γ + 1 / V)| ≤ C₁ * e^{-L/2}` (eq. (40), `O(e^{-L/2}) = O(P^{-1/2})`);
2. `|C(P) - (log L - 1 - γ + (log L + d + 1) / L)| ≤ C₂ * (log L)^2 / L^2` (eq. (41)). -/
theorem theorem_7_capacity_expansion_actual (opt : CitedOptimalLaw) :
    ∃ d : ℝ, ∃ C₁ > 0, ∃ C₂ > 0, ∃ P₀ > 1,
      ∀ P ≥ P₀,
        let L := Real.log (1 + P)
        ∃ V > 1, V - Real.log V = L + d ∧
          |rayleighCapacity P - (Real.log V - rayleighH + 1 / V)| ≤ C₁ * Real.exp (-L / 2) ∧
          |rayleighCapacity P - (Real.log V - rayleighH + 1 / V)| ≤ C₁ * P ^ (-(1 / 2 : ℝ)) ∧
          |rayleighCapacity P - (Real.log L - rayleighH + (Real.log L + d + 1) / L)| ≤
            C₂ * (Real.log L) ^ 2 / L ^ 2 := by
  let U₀ : ℝ := max (Real.log (highSnrLamMax opt)⁻¹ + 1) 2
  have hU₀_ge2 : 2 ≤ U₀ := le_max_right _ _
  have hU₀_ge1 : 1 ≤ U₀ := by linarith
  have hU_valid : ∀ U ≥ U₀,
      Real.log (deriv rayleighCapacity 1)⁻¹ < U ∧ Real.exp (-U) < highSnrLamMax opt := by
    intro U hU
    have hgt : Real.log (highSnrLamMax opt)⁻¹ < U := by
      have : Real.log (highSnrLamMax opt)⁻¹ + 1 ≤ U₀ := le_max_left _ _
      linarith
    have hexp : Real.exp (-U) < highSnrLamMax opt := by
      have h1 := Real.exp_lt_exp.mpr (neg_lt_neg hgt)
      rw [Real.exp_neg (Real.log (highSnrLamMax opt)⁻¹),
        Real.exp_log (inv_pos.mpr (highSnrLamMax_pos opt)), inv_inv] at h1
      exact h1
    have hlog_le : Real.log (deriv rayleighCapacity 1)⁻¹ ≤ Real.log (highSnrLamMax opt)⁻¹ :=
      Real.log_le_log (inv_pos.mpr (deriv_rayleighCapacity_pos opt one_pos))
        (inv_anti₀ (highSnrLamMax_pos opt) (highSnrLamMax_le_deriv_one opt))
    exact ⟨lt_of_le_of_lt hlog_le hgt, hexp⟩
  -- For all U ≥ U₀, R'(U) satisfies 0 ≤ R'(U) - 1 ≤ 2 e^{-U} ≤ 2 U^{3/2} e^{-U/2}
  have hR_deriv : ∀ U ≥ U₀, HasDerivAt (ROfU opt) (deriv (ROfU opt) U) U ∧
      0 ≤ deriv (ROfU opt) U - 1 ∧
      deriv (ROfU opt) U - 1 ≤ 2 * Real.exp (-U) ∧
      |deriv (ROfU opt) U - 1| ≤ 2 * U ^ (3 / 2 : ℝ) * Real.exp (-U / 2) := by
    intro U hU
    obtain ⟨hU_gt, hexp_lt⟩ := hU_valid U hU
    have hd := hasDerivAt_ROfU opt hU_gt
    have hdeq : deriv (ROfU opt) U = ROfU opt U * Real.exp (-U) * (1 + powerOfLam opt (Real.exp (-U))) := hd.deriv
    have hlam_pos : 0 < Real.exp (-U) := Real.exp_pos _
    have hlam_lt1 : Real.exp (-U) < deriv rayleighCapacity 1 :=
      lt_of_lt_of_le hexp_lt (highSnrLamMax_le_deriv_one opt)
    have hlam_half : Real.exp (-U) < 1 / 2 := lt_of_lt_of_le hexp_lt (highSnrLamMax_le_half opt)
    obtain ⟨hP_pos, hP_eq⟩ := powerOfLam_spec opt hlam_pos hlam_lt1
    have hbounds := sharp_lam_T_bounds opt hP_pos (by rw [hP_eq]; linarith)
    have hR_eq : ROfU opt U = optScaleM opt (powerOfLam opt (Real.exp (-U))) := rfl
    have hprod_eq : deriv (ROfU opt) U = deriv rayleighCapacity (powerOfLam opt (Real.exp (-U))) *
        ((1 + powerOfLam opt (Real.exp (-U))) * optScaleM opt (powerOfLam opt (Real.exp (-U)))) := by
      rw [hdeq, hP_eq, hR_eq]; ring
    dsimp only at hbounds
    rw [← hprod_eq] at hbounds
    have h2e : deriv (ROfU opt) U - 1 ≤ 2 * Real.exp (-U) := by
      have h1 : deriv rayleighCapacity (powerOfLam opt (Real.exp (-U))) /
          (1 - deriv rayleighCapacity (powerOfLam opt (Real.exp (-U)))) ≤ 2 * Real.exp (-U) := by
        rw [hP_eq, div_le_iff₀ (by linarith)]
        nlinarith [Real.exp_pos (-U)]
      exact hbounds.2.trans h1
    have hU32 : 1 ≤ U ^ (3 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hexp_le : Real.exp (-U) ≤ Real.exp (-U / 2) := Real.exp_le_exp.mpr (by linarith)
    have habs : |deriv (ROfU opt) U - 1| ≤ 2 * U ^ (3 / 2 : ℝ) * Real.exp (-U / 2) := by
      rw [abs_of_nonneg hbounds.1]
      calc deriv (ROfU opt) U - 1 ≤ 2 * Real.exp (-U) := h2e
        _ ≤ 2 * (U ^ (3 / 2 : ℝ) * Real.exp (-U / 2)) := by
            nlinarith [mul_le_mul hU32 hexp_le (Real.exp_nonneg _) (by linarith)]
        _ = 2 * U ^ (3 / 2 : ℝ) * Real.exp (-U / 2) := by ring
    exact ⟨hdeq ▸ hd, hbounds.1, h2e, habs⟩
  -- Direct sharper integration: 0 ≤ R'(u) - 1 ≤ 2 e^{-u} gives monotone bounded R(U) - U → d
  -- with 0 ≤ d - (R(U) - U) ≤ 2 e^{-U}!
  have hD_mono : ∀ U ≥ U₀, ∀ T ≥ U, 0 ≤ (ROfU opt T - T) - (ROfU opt U - U) ∧
      (ROfU opt T - T) - (ROfU opt U - U) ≤ 2 * Real.exp (-U) := by
    intro U hU T hUT
    have hderiv_D : ∀ u ∈ Icc U T,
        HasDerivAt (fun x => ROfU opt x - x) (deriv (ROfU opt) u - 1) u := fun u hu =>
      ((hR_deriv u (le_trans hU hu.1)).1).sub (hasDerivAt_id u)
    have hlo : 0 ≤ (ROfU opt T - T) - (ROfU opt U - U) := by
      rcases eq_or_lt_of_le hUT with rfl | hlt
      · simp
      · have hcont : ContinuousOn (fun x => ROfU opt x - x) (Icc U T) := fun u hu =>
          (hderiv_D u hu).continuousAt.continuousWithinAt
        have hdiff : DifferentiableOn ℝ (fun x => ROfU opt x - x) (Ioo U T) := fun u hu =>
          (hderiv_D u ⟨hu.1.le, hu.2.le⟩).differentiableAt.differentiableWithinAt
        obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope (fun x => ROfU opt x - x) hlt hcont hdiff
        have hcd : deriv (fun x => ROfU opt x - x) c = deriv (ROfU opt) c - 1 :=
          (hderiv_D c ⟨hc.1.le, hc.2.le⟩).deriv
        rw [hcd] at hce
        have hnn : 0 ≤ deriv (ROfU opt) c - 1 := (hR_deriv c (le_trans hU hc.1.le)).2.1
        rw [hce] at hnn
        have := mul_nonneg hnn (sub_pos.mpr hlt).le
        rwa [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at this
    have hhi : (ROfU opt T - T) - (ROfU opt U - U) ≤ 2 * Real.exp (-U) := by
      let g : ℝ → ℝ := fun x => (ROfU opt x - x) + 2 * Real.exp (-x)
      have hg_deriv : ∀ u ∈ Icc U T, HasDerivAt g (deriv (ROfU opt) u - 1 - 2 * Real.exp (-u)) u := fun u hu => by
        have h1 := hderiv_D u hu
        have h2 : HasDerivAt (fun x : ℝ => 2 * Real.exp (-x)) (-2 * Real.exp (-u)) u := by
          have h0 : HasDerivAt (fun x : ℝ => -x) (-1) u := (hasDerivAt_id u).neg
          convert (h0.exp).const_mul (2 : ℝ) using 1; ring
        convert h1.add h2 using 1; ring
      have hg_le : g T ≤ g U := by
        rcases eq_or_lt_of_le hUT with rfl | hlt
        · exact le_rfl
        · have hcont : ContinuousOn g (Icc U T) := fun u hu => (hg_deriv u hu).continuousAt.continuousWithinAt
          have hdiff : DifferentiableOn ℝ g (Ioo U T) := fun u hu =>
            (hg_deriv u ⟨hu.1.le, hu.2.le⟩).differentiableAt.differentiableWithinAt
          obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope g hlt hcont hdiff
          have hcd : deriv g c = deriv (ROfU opt) c - 1 - 2 * Real.exp (-c) :=
            (hg_deriv c ⟨hc.1.le, hc.2.le⟩).deriv
          rw [hcd] at hce
          have hnp : deriv (ROfU opt) c - 1 - 2 * Real.exp (-c) ≤ 0 := by
            linarith [(hR_deriv c (le_trans hU hc.1.le)).2.2.1]
          rw [hce] at hnp
          have := mul_nonpos_of_nonpos_of_nonneg hnp (sub_pos.mpr hlt).le
          rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at this
          linarith
      dsimp [g] at hg_le
      linarith [Real.exp_pos (-T)]
    exact ⟨hlo, hhi⟩
  let d : ℝ := sSup ((fun U => ROfU opt U - U) '' Ici U₀)
  have hD_bdd : BddAbove ((fun U => ROfU opt U - U) '' Ici U₀) := by
    refine ⟨ROfU opt U₀ - U₀ + 2 * Real.exp (-U₀), ?_⟩
    rintro _ ⟨T, hT, rfl⟩
    linarith [(hD_mono U₀ le_rfl T hT).2]
  have hD_ne : ((fun U => ROfU opt U - U) '' Ici U₀).Nonempty := ⟨ROfU opt U₀ - U₀, U₀, Set.mem_Ici.mpr le_rfl, rfl⟩
  have hd_sharp : ∀ U ≥ U₀, 0 ≤ d - (ROfU opt U - U) ∧ d - (ROfU opt U - U) ≤ 2 * Real.exp (-U) := by
    intro U hU
    refine ⟨sub_nonneg.mpr (le_csSup hD_bdd ⟨U, hU, rfl⟩), ?_⟩
    have hd_le : d ≤ ROfU opt U - U + 2 * Real.exp (-U) := by
      refine csSup_le hD_ne ?_
      rintro _ ⟨T, hT, rfl⟩
      rcases le_total T U with hle | hge
      · linarith [(hD_mono T hT U hle).1, Real.exp_pos (-U)]
      · linarith [(hD_mono U hU T hge).2]
    linarith
  -- Choose P₀ large enough
  have hU_tend : Tendsto (fun P => Real.log (deriv rayleighCapacity P)⁻¹) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (deriv_rayleighCapacity_tendsto_zero opt)
        (eventually_atTop.mpr ⟨1, fun P hP => deriv_rayleighCapacity_pos opt (by linarith)⟩)))
  have hL_tend : Tendsto (fun P => Real.log (1 + P)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_const_nhds.add_atTop tendsto_id)
  have hev_all : ∀ᶠ P in atTop,
      1 < P ∧
      16 ≤ Real.log (1 + P) ∧
      4 * |d| + 16 ≤ Real.log (1 + P) ∧
      U₀ ≤ Real.log (deriv rayleighCapacity P)⁻¹ ∧
      max 32 (4 * |d| + 32) ≤ Real.log (deriv rayleighCapacity P)⁻¹ ∧
      deriv rayleighCapacity P < deriv rayleighCapacity 1 := by
    refine (eventually_gt_atTop (1 : ℝ)).and
      ((hL_tend.eventually_ge_atTop 16).and
      ((hL_tend.eventually_ge_atTop (4 * |d| + 16)).and
      ((hU_tend.eventually_ge_atTop U₀).and
      ((hU_tend.eventually_ge_atTop (max 32 (4 * |d| + 32))).and
      ((deriv_rayleighCapacity_tendsto_zero opt).eventually
        (gt_mem_nhds (deriv_rayleighCapacity_pos opt one_pos)))))))
  obtain ⟨P₀_raw, hP₀_raw⟩ := hev_all.exists_forall_of_atTop
  let P₀ := max P₀_raw 2
  have hP₀_gt1 : 1 < P₀ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  let K₁ : ℝ := 4
  let K₂ : ℝ := 2
  let C₁ : ℝ := (6 * K₁ + 2 * K₂) * Real.sqrt 2
  let C₂ : ℝ := C₁ + 64 * (|d| + 2) ^ 2
  refine ⟨d, C₁, by positivity, C₂, by positivity, P₀, hP₀_gt1, fun P hP => ?_⟩
  have hspec := hP₀_raw P (le_trans (le_max_left _ _) hP)
  obtain ⟨hP_gt1, hL_ge16, hL_ged, hU_geU0, hU_ge32d, hlam_lt1⟩ := hspec
  have hP_pos : 0 < P := lt_trans zero_lt_one hP_gt1
  let L := Real.log (1 + P)
  let lam := deriv rayleighCapacity P
  have hlam_pos : 0 < lam := deriv_rayleighCapacity_pos opt hP_pos
  let U := Real.log lam⁻¹
  have hU_ge32 : 32 ≤ U := le_trans (le_max_left _ _) hU_ge32d
  have hU_ged : 4 * |d| + 32 ≤ U := le_trans (le_max_right _ _) hU_ge32d
  have hexp_negU : Real.exp (-U) = lam := by
    dsimp [U]; rw [Real.exp_neg, Real.exp_log (inv_pos.mpr hlam_pos), inv_inv]
  have hP_of_lam : powerOfLam opt lam = P := powerOfLam_deriv_eq opt hP_pos hlam_lt1
  let R := ROfU opt U
  let R' := deriv (ROfU opt) U
  have hR_def : R = optScaleM opt P := by dsimp [R, ROfU, dualJOfLam]; rw [hexp_negU, hP_of_lam]; rfl
  have hR_pos : 0 < R := by rw [hR_def]; exact Real.exp_pos _
  have hR'_eq : R' = R * lam * (1 + P) := by
    have hd := (hasDerivAt_ROfU opt (hU_valid U hU_geU0).1).deriv
    rw [hexp_negU, hP_of_lam] at hd
    exact hd
  have hR'_bounds := hR_deriv U hU_geU0
  have hR'_ge1 : 1 ≤ R' := by linarith [hR'_bounds.2.1]
  have hR'_le2 : R' ≤ 2 := by
    have hexp_le : Real.exp (-U) ≤ 1 / 2 := by
      have h1 : Real.exp (-U) < highSnrLamMax opt := (hU_valid U hU_geU0).2
      exact (lt_of_lt_of_le h1 (highSnrLamMax_le_half opt)).le
    linarith [hR'_bounds.2.2.1]
  have hR'_pos : 0 < R' := by linarith
  have hC_eq : rayleighCapacity P = Real.log R - rayleighH + R' / R := by
    have hlogR : Real.log R = rayleighH + optDualJ opt P := by
      rw [hR_def]; unfold optScaleM; rw [Real.log_exp]
    have hfrac : R' / R = lam * (1 + P) := by rw [hR'_eq]; field_simp [hR_pos.ne']
    rw [hlogR, hfrac]; unfold optDualJ; ring
  have hL_eq : L = U - Real.log R + Real.log R' := by
    have h1 : 1 + P = R' / (R * lam) := by rw [hR'_eq]; field_simp [hR_pos.ne', hlam_pos.ne']
    dsimp [L]
    rw [h1, Real.log_div hR'_pos.ne' (mul_pos hR_pos hlam_pos).ne',
      Real.log_mul hR_pos.ne' hlam_pos.ne']
    have hU_eq : U = -Real.log lam := by dsimp [U]; rw [Real.log_inv]
    linarith
  -- Sharp bounds on R and L vs U
  obtain ⟨hd_lo, hd_hi⟩ := hd_sharp U hU_geU0
  have hexp_U_le : Real.exp (-U) ≤ 1 / 32 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos U) (by norm_num)]
    linarith [Real.add_one_le_exp U]
  have hR_ge_halfU : U / 2 ≤ R := by
    have : -|d| ≤ d := neg_abs_le d
    linarith
  have hR_le_2U : R ≤ 2 * U := by
    have : d ≤ |d| := le_abs_self d
    linarith
  have hR_ge2 : 2 ≤ R := by linarith
  -- Show L ≤ U (since log R ≥ log 16 ≥ 2 and log R' ≤ R' - 1 ≤ 2/32 < 1)
  have hlogR'_le : Real.log R' ≤ 2 * Real.exp (-U) := by
    have h1 : Real.log R' ≤ R' - 1 := Real.log_le_sub_one_of_pos hR'_pos
    linarith [hR'_bounds.2.2.1]
  have hlogR'_nn : 0 ≤ Real.log R' := Real.log_nonneg hR'_ge1
  have hL_le_U : L ≤ U := by
    have hlogR_ge : 1 ≤ Real.log R := by
      have hexp1_le4 : Real.exp 1 ≤ 4 := by
        have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        have h2 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
          have : Real.exp (-1) = Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) := by
            rw [← Real.exp_add]; norm_num
          nlinarith
        rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos 1)] at h2
        linarith
      have : Real.exp 1 ≤ R := by linarith
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) this
    linarith
  -- Show R ≥ L / 2 (since R ≥ U / 2 ≥ L / 2)
  have hR_ge_halfL : L / 2 ≤ R := by linarith
  -- Therefore e^{-U} ≤ e^{-L} ≤ e^{-L/2} ≤ L * e^{-L/2}!
  have hexpU_le_expL : Real.exp (-U) ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith)
  have hexpL_le_half : Real.exp (-L) ≤ Real.exp (-L / 2) := Real.exp_le_exp.mpr (by linarith)
  have hexpU_le_Lhalf : Real.exp (-U) ≤ L * Real.exp (-L / 2) := by
    have h1 : Real.exp (-U) ≤ Real.exp (-L / 2) := hexpU_le_expL.trans hexpL_le_half
    nlinarith [Real.exp_pos (-L / 2)]
  -- Check hypotheses of sharpened_high_snr_capacity_expansion!
  have hLd_gt1 : 1 < L + d := by
    have : -|d| ≤ d := neg_abs_le d; linarith
  obtain ⟨V, ⟨hV_gt1, hV_eq⟩, _⟩ := existsUnique_v_sub_log_v hLd_gt1
  have hV_ge2 : 2 ≤ V := by
    by_contra hlt; push Not at hlt
    have hlogV_nn : 0 ≤ Real.log V := Real.log_nonneg hV_gt1.le
    have : -|d| ≤ d := neg_abs_le d
    linarith
  have hV_ge_halfL : L / 2 ≤ V := by
    have hlogV_nn : 0 ≤ Real.log V := Real.log_nonneg hV_gt1.le
    have : -|d| ≤ d := neg_abs_le d
    linarith
  have hR_logR_err : |(R - Real.log R) - (L + d)| ≤ K₁ * L * Real.exp (-L / 2) := by
    have hdiff : (R - Real.log R) - (L + d) = -(d - (R - U)) - Real.log R' := by linarith
    rw [hdiff]
    have habs : |-(d - (R - U)) - Real.log R'| ≤ |d - (R - U)| + |Real.log R'| := by
      calc |-(d - (R - U)) - Real.log R'|
          = |-(d - (R - U)) + (-Real.log R')| := by ring_nf
        _ ≤ |-(d - (R - U))| + |-Real.log R'| := abs_add_le _ _
        _ = |d - (R - U)| + |Real.log R'| := by rw [abs_neg, abs_neg]
    rw [abs_of_nonneg hd_lo, abs_of_nonneg hlogR'_nn] at habs
    dsimp [K₁]; linarith
  have hR'_err : |R' - 1| ≤ K₂ * L * Real.exp (-L / 2) := by
    rw [abs_of_nonneg hR'_bounds.2.1]
    dsimp [K₂]; linarith [hR'_bounds.2.2.1]
  have hthm := sharpened_high_snr_capacity_expansion (by linarith : 4 ≤ L) hR_ge_halfL hV_ge_halfL
    hV_eq (by positivity) (by positivity) hR_logR_err hR'_err
  rw [← hC_eq] at hthm
  have hC1_bound1 : |rayleighCapacity P - (Real.log V - rayleighH + 1 / V)| ≤ C₁ * Real.exp (-L / 2) := by
    have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hK_nn : 0 ≤ 6 * K₁ + 2 * K₂ := by positivity
    dsimp [C₁]
    exact hthm.2.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK_nn hsqrt) (Real.exp_nonneg _))
  have hC1_bound2 : |rayleighCapacity P - (Real.log V - rayleighH + 1 / V)| ≤ C₁ * P ^ (-(1 / 2 : ℝ)) := by
    -- e^{-L/2} = (1 + P)^{-1/2} ≤ P^{-1/2}
    have hexp_eq : Real.exp (-L / 2) = (1 + P) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_def_of_pos (by linarith : 0 < 1 + P)]
      dsimp [L]; congr 1; ring
    have hrpow_le : (1 + P) ^ (-(1 / 2 : ℝ)) ≤ P ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hP_pos (by linarith) (by norm_num)
    exact hC1_bound1.trans (mul_le_mul_of_nonneg_left (hexp_eq ▸ hrpow_le) (by positivity))
  -- Now deduce eq. (41) via `cap_log_series_from_V`
  have hseries : |rayleighCapacity P - (Real.log L - rayleighH + (Real.log L + d + 1) / L)| ≤
      C₂ * (Real.log L) ^ 2 / L ^ 2 :=
    cap_log_series_from_V hL_ge16 hL_ged hV_gt1 hV_ge_halfL hV_eq (by positivity) hC1_bound1
  exact ⟨V, hV_gt1, hV_eq, hC1_bound1, hC1_bound2, hseries⟩

end InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity
