import InfoTheory.PaperProofs.ObliviousTransferCapacityBscSupport.RaoPrabhakaranExact

/-!
# Low-Noise Asymptotics of the Rao–Prabhakaran Tension Bound (Theorem 4(b) & Analytic Part of 4(c))

Formalizes:
- Theorem 4(b) (`delta_upper_bound_small`, `delta_div_sq_tendsto`):
  `Δ(p) ≤ 7.1 p²` on `(0, 0.01]` and `Δ(p) / p² → log₂ e = 1 / ln 2` as `p ↓ 0`.
- Analytic part of Theorem 4(c) (`half_binaryEntropy_lt_rpBound_small`):
  `½ h(2p) < RP(p)` on `(0, 0.01]`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.ObliviousTransferCapacityBsc

/-- Upper bound `h(u) - a u ≤ log₂(1 + 2^{-a}) ≤ 2^{-a} / ln 2` for `u ∈ [0, 1]` and `a > 0`. -/
lemma binaryEntropy_sub_linear_le {u a : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (ha : 0 < a) :
    binaryEntropy u - a * u ≤ (2 : ℝ) ^ (-a) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set r : ℝ := (2 : ℝ) ^ (-a)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  set θ : ℝ := r / (1 + r)
  have hθ_pos : 0 < θ := div_pos hr_pos (by linarith)
  have hθ_lt1 : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h1mθ : 1 - θ = 1 / (1 + r) := by
    dsimp only [θ]; field_simp [ne_of_gt (by linarith : 0 < 1 + r)]; ring
  have hderiv_eq : log2 ((1 - θ) / θ) = a := by
    have hdiv : (1 - θ) / θ = r⁻¹ := by
      rw [h1mθ]; dsimp only [θ]; field_simp [ne_of_gt hr_pos, ne_of_gt (by linarith : 0 < 1 + r)]
    rw [hdiv]; unfold log2; dsimp only [r]
    rw [Real.log_inv, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    field_simp [ne_of_gt hlog2]
  have htang := binaryEntropy_le_tangent hθ_pos hθ_lt1 hu0 hu1
  rw [hderiv_eq] at htang
  have hval : binaryEntropy θ - a * θ = log2 (1 + r) := by
    unfold binaryEntropy negPLogP log2
    rw [if_neg (not_le.mpr hθ_pos), if_neg (not_le.mpr (by linarith : 0 < 1 - θ))]
    have hlog_r : Real.log r = -a * Real.log 2 := Real.log_rpow (by norm_num : (0 : ℝ) < 2) _
    have hlog_θ : Real.log θ = Real.log r - Real.log (1 + r) :=
      Real.log_div (ne_of_gt hr_pos) (ne_of_gt (by linarith))
    have hlog_1mθ : Real.log (1 - θ) = -Real.log (1 + r) := by
      rw [h1mθ, one_div, Real.log_inv]
    rw [hlog_θ, hlog_1mθ, hlog_r]
    field_simp [ne_of_gt hlog2]; ring
  have hlog_le : log2 (1 + r) ≤ r / Real.log 2 := by
    unfold log2
    exact div_le_div_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + r)])
      (le_of_lt hlog2)
  linarith

/-- Elementary lower bound `u log₂(1/u) + u(1-u)/ln 2 ≤ h(u)` on `(0, 1)`. -/
lemma binaryEntropy_lower_elem {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    u * log2 (1 / u) + u * (1 - u) / Real.log 2 ≤ binaryEntropy u := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold binaryEntropy negPLogP log2
  rw [if_neg (not_le.mpr hu0), if_neg (not_le.mpr (by linarith : 0 < 1 - u))]
  rw [one_div, Real.log_inv]
  have hln : Real.log (1 - u) ≤ -u := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - u)]
  have h1 : u * (1 - u) / Real.log 2 ≤ -(1 - u) * (Real.log (1 - u) / Real.log 2) := by
    have : u * (1 - u) ≤ -(1 - u) * Real.log (1 - u) := by nlinarith
    have := div_le_div_of_nonneg_right this (le_of_lt hlog2)
    linarith [mul_div_assoc (-(1 - u)) (Real.log (1 - u)) (Real.log 2)]
  have h2 : -u * (Real.log u / Real.log 2) = u * (-Real.log u / Real.log 2) := by ring
  linarith

/-- Elementary upper bound `h(u) ≤ u (log₂(1/u) + 1/ln 2)` on `(0, 1)`. -/
lemma binaryEntropy_upper_elem {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    binaryEntropy u ≤ u * (log2 (1 / u) + 1 / Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1mu : 0 < 1 - u := by linarith
  unfold binaryEntropy negPLogP log2
  rw [if_neg (not_le.mpr hu0), if_neg (not_le.mpr h1mu)]
  rw [one_div, Real.log_inv]
  have hln : -Real.log (1 - u) ≤ u / (1 - u) := by
    have h := Real.log_le_sub_one_of_pos (div_pos one_pos h1mu)
    have hlog : Real.log (1 / (1 - u)) = -Real.log (1 - u) := by rw [one_div, Real.log_inv]
    rw [hlog] at h
    have : 1 / (1 - u) - 1 = u / (1 - u) := by field_simp [ne_of_gt h1mu]; ring
    linarith
  have h1 : -(1 - u) * (Real.log (1 - u) / Real.log 2) ≤ u / Real.log 2 := by
    have hmul : (1 - u) * (-Real.log (1 - u)) ≤ u := by
      have := mul_le_mul_of_nonneg_left hln (le_of_lt h1mu)
      rwa [mul_div_cancel₀ _ (ne_of_gt h1mu)] at this
    have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hlog2)
    have heq : -(1 - u) * (Real.log (1 - u) / Real.log 2) = (1 - u) * (-Real.log (1 - u)) / Real.log 2 := by ring
    linarith
  have h2 : -u * (Real.log u / Real.log 2) = u * (-Real.log u / Real.log 2) := by ring
  have h3 : u * (-Real.log u / Real.log 2 + 1 / Real.log 2) = u * (-Real.log u / Real.log 2) + u / Real.log 2 := by ring
  linarith

/-- `u ↦ h(u) / u` is antitone on `(0, 1]`. -/
lemma binaryEntropy_div_antitone : AntitoneOn (fun u => binaryEntropy u / u) (Set.Ioc 0 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) ?_ ?_ ?_
  · exact (continuousOn_binaryEntropy.mono Set.Ioc_subset_Icc_self).div continuousOn_id
      (fun u hu => ne_of_gt hu.1)
  · intro u hu; rw [interior_Ioc] at hu
    exact ((hasDerivAt_binaryEntropy hu.1 hu.2).div (hasDerivAt_id u) (ne_of_gt hu.1)).differentiableAt.differentiableWithinAt
  · intro u hu; rw [interior_Ioc] at hu
    have hd : HasDerivAt (fun t => binaryEntropy t / t)
        ((log2 ((1 - u) / u) * u - binaryEntropy u * 1) / u ^ 2) u :=
      (hasDerivAt_binaryEntropy hu.1 hu.2).div (hasDerivAt_id u) (ne_of_gt hu.1)
    rw [hd.deriv]
    have h1mu : 0 < 1 - u := by linarith [hu.2]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hsimp : (log2 ((1 - u) / u) * u - binaryEntropy u * 1) / u ^ 2 =
        Real.log (1 - u) / (Real.log 2 * u ^ 2) := by
      unfold binaryEntropy negPLogP log2
      rw [if_neg (not_le.mpr hu.1), if_neg (not_le.mpr h1mu),
          Real.log_div (ne_of_gt h1mu) (ne_of_gt hu.1)]
      field_simp [ne_of_gt hu.1, ne_of_gt hlog2]; ring
    rw [hsimp]
    exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (le_of_lt h1mu) (by linarith [hu.1]))
      (by positivity)

/-- Concavity lower secant bound: for `0 < a ≤ b ≤ c < 1`,
    `(b - a) * log₂((1 - c) / c) ≤ h(b) - h(a)`. -/
lemma binaryEntropy_sub_ge_mul_deriv {a b c : ℝ} (ha0 : 0 < a) (hab : a ≤ b)
    (hbc : b ≤ c) (hc1 : c < 1) :
    (b - a) * log2 ((1 - c) / c) ≤ binaryEntropy b - binaryEntropy a := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmono : MonotoneOn (fun u => binaryEntropy u - u * log2 ((1 - c) / c)) (Set.Icc a c) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a c) ?_ ?_ ?_
    · exact (continuousOn_binaryEntropy.mono (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)).sub
        (continuousOn_id.mul continuousOn_const)
    · intro u hu; rw [interior_Icc] at hu
      have hlin : HasDerivAt (fun t : ℝ => t * log2 ((1 - c) / c)) (log2 ((1 - c) / c)) u := by
        have h := (hasDerivAt_id u).mul_const (log2 ((1 - c) / c))
        have hfn : (fun t : ℝ => id t * log2 ((1 - c) / c)) = (fun t : ℝ => t * log2 ((1 - c) / c)) := rfl
        rw [hfn] at h; convert h using 1; ring
      exact ((hasDerivAt_binaryEntropy (by linarith [hu.1]) (by linarith [hu.2])).sub hlin).differentiableAt.differentiableWithinAt
    · intro u hu; rw [interior_Icc] at hu
      have hlin : HasDerivAt (fun t : ℝ => t * log2 ((1 - c) / c)) (log2 ((1 - c) / c)) u := by
        have h := (hasDerivAt_id u).mul_const (log2 ((1 - c) / c))
        have hfn : (fun t : ℝ => id t * log2 ((1 - c) / c)) = (fun t : ℝ => t * log2 ((1 - c) / c)) := rfl
        rw [hfn] at h; convert h using 1; ring
      have hsub : HasDerivAt (fun t : ℝ => binaryEntropy t - t * log2 ((1 - c) / c))
          (log2 ((1 - u) / u) - log2 ((1 - c) / c)) u :=
        (hasDerivAt_binaryEntropy (by linarith [hu.1]) (by linarith [hu.2])).sub hlin
      rw [hsub.deriv]
      unfold log2
      have hle : (1 - c) / c ≤ (1 - u) / u := by
        rw [div_le_div_iff₀ (by linarith) (by linarith [hu.1])]; nlinarith [hu.2]
      have := div_le_div_of_nonneg_right
        (Real.log_le_log (div_pos (by linarith) (by linarith)) hle) (le_of_lt hlog2_pos)
      linarith
  have hle := hmono ⟨le_rfl, le_trans hab hbc⟩ ⟨hab, hbc⟩ hab
  linarith

/-- Region (II) and (III) combined: for `p ∈ (0, 0.01]` and `θ ∈ [p, 1/2]`, `ψ_p(θ) ≤ 0`. -/
lemma psi_nonpos_of_ge_p {p θ : ℝ} (hp0 : 0 < p) (hp01 : p ≤ 0.01)
    (hθp : p ≤ θ) (hθhalf : θ ≤ 1 / 2) : psi p θ ≤ 0 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (0.6931 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  by_cases h3p : 3 * p ≤ θ
  · -- Region (II): θ ≥ 3p ⇒ h(θ) ≥ h(3p) > 2 h(p), and h(θ ★ p) ≥ h(θ)
    have hconv_ge : θ ≤ binaryConv θ p := by unfold binaryConv; nlinarith
    have hconv_le : binaryConv θ p ≤ 1 / 2 := by unfold binaryConv; nlinarith
    have hh_conv : binaryEntropy θ ≤ binaryEntropy (binaryConv θ p) :=
      binaryEntropy_mono_Icc ⟨by linarith, hθhalf⟩ ⟨by linarith, hconv_le⟩ hconv_ge
    have hh_3p_le : binaryEntropy (3 * p) ≤ binaryEntropy θ :=
      binaryEntropy_mono_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, hθhalf⟩ h3p
    have hlb3 := binaryEntropy_lower_elem (by linarith : 0 < 3 * p) (by linarith)
    have hub1 := binaryEntropy_upper_elem hp0 (by linarith)
    have hlog_ratio : 1 < log2 (1 / (27 * p)) := by
      unfold log2; rw [lt_div_iff₀ hlog2_pos, one_mul]
      exact Real.log_lt_log (by norm_num) (by rw [lt_div_iff₀ (by positivity : 0 < 27 * p)]; linarith)
    have hdiff : 2 * binaryEntropy p ≤ binaryEntropy (3 * p) := by
      have hlog_id : 3 * log2 (1 / (3 * p)) - 2 * log2 (1 / p) = log2 (1 / (27 * p)) := by
        unfold log2
        rw [one_div, one_div, one_div, Real.log_inv, Real.log_inv, Real.log_inv,
            Real.log_mul (by norm_num) (ne_of_gt hp0),
            Real.log_mul (by norm_num) (ne_of_gt hp0)]
        have h27 : Real.log 27 = 3 * Real.log 3 := by
          have : (27 : ℝ) = 3 ^ (3 : ℕ) := by norm_num
          rw [this, Real.log_pow]; push_cast; ring
        rw [h27]; ring
      have h3 : 3 * p * log2 (1 / (3 * p)) - 2 * (p * log2 (1 / p)) = p * log2 (1 / (27 * p)) := by
        linarith [congrArg (p * ·) hlog_id]
      have h4 : 3 * p * (1 - 3 * p) / Real.log 2 - 2 * (p * (1 / Real.log 2)) =
          p * ((1 - 9 * p) / Real.log 2) := by ring
      have h5 : p * (log2 (1 / (27 * p)) + (1 - 9 * p) / Real.log 2) =
          p * log2 (1 / (27 * p)) + p * ((1 - 9 * p) / Real.log 2) := by ring
      have h6 : p * (log2 (1 / p) + 1 / Real.log 2) = p * log2 (1 / p) + p * (1 / Real.log 2) := by ring
      have h1 : p * (log2 (1 / (27 * p)) + (1 - 9 * p) / Real.log 2) ≤
          binaryEntropy (3 * p) - 2 * binaryEntropy p := by linarith
      have hpos : 0 < p * (log2 (1 / (27 * p)) + (1 - 9 * p) / Real.log 2) :=
        mul_pos hp0 (add_pos (by linarith [hlog_ratio]) (div_pos (by linarith [hp01]) hlog2_pos))
      linarith
    unfold psi; linarith
  · -- Region (III): p ≤ θ < 3p
    have hθ_lt3p : θ < 3 * p := lt_of_not_ge h3p
    have hθ_pos : 0 < θ := by linarith
    have hconv_le4p : binaryConv θ p ≤ 4 * p := by unfold binaryConv; nlinarith
    have hconv_gep : p ≤ binaryConv θ p := by unfold binaryConv; nlinarith
    have hdiff_ge := binaryEntropy_sub_ge_mul_deriv hp0 hconv_gep hconv_le4p (by linarith)
    have hconv_sub : binaryConv θ p - p = θ * (1 - 2 * p) := by unfold binaryConv; ring
    rw [hconv_sub] at hdiff_ge
    have hdiv_le : binaryEntropy θ / θ ≤ log2 (1 / p) + 1 / Real.log 2 := by
      have h1 := binaryEntropy_div_antitone ⟨hp0, by linarith⟩ ⟨hθ_pos, by linarith⟩ hθp
      have h2 := binaryEntropy_upper_elem hp0 (by linarith)
      have h3 : binaryEntropy p / p ≤ log2 (1 / p) + 1 / Real.log 2 := by
        rw [div_le_iff₀ hp0]; linarith
      linarith
    have hlog100 : (6 : ℝ) ≤ log2 (1 / p) := by
      unfold log2; rw [le_div_iff₀ hlog2_pos]
      have h64 : (64 : ℝ) ≤ 1 / p := by rw [le_div_iff₀ hp0]; linarith
      have : Real.log 64 = 6 * Real.log 2 := by
        have : (64 : ℝ) = 2 ^ (6 : ℕ) := by norm_num
        rw [this, Real.log_pow]; push_cast; ring
      linarith [Real.log_le_log (by norm_num) h64]
    have hlog96 : -log2 (1 - 4 * p) ≤ (1 / 24 : ℝ) / Real.log 2 := by
      unfold log2; rw [← neg_div]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hlog2_pos)
      have h2 : -Real.log (1 - 4 * p) ≤ -Real.log (24 / 25) :=
        neg_le_neg (Real.log_le_log (by norm_num) (by linarith))
      have h3 : -Real.log (24 / 25 : ℝ) = Real.log (25 / 24) := by rw [← Real.log_inv]; norm_num
      have h4 : Real.log (25 / 24 : ℝ) ≤ 1 / 24 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 25 / 24)]
      linarith
    have hlog_split : log2 ((1 - 4 * p) / (4 * p)) = log2 (1 - 4 * p) - 2 + log2 (1 / p) := by
      unfold log2
      rw [Real.log_div (ne_of_gt (by linarith)) (ne_of_gt (by linarith)),
          Real.log_mul (by norm_num) (ne_of_gt hp0), one_div, Real.log_inv]
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
        rw [this, Real.log_pow]; push_cast; ring
      rw [h4]; field_simp [ne_of_gt hlog2_pos]; ring
    have hneg : log2 (1 / p) + 1 / Real.log 2 - 2 * (1 - 2 * p) * log2 ((1 - 4 * p) / (4 * p)) ≤ 0 := by
      rw [hlog_split]
      have h1 : 1 / Real.log 2 < 1.443 := by rw [div_lt_iff₀ hlog2_pos]; linarith
      have h2 : -log2 (1 - 4 * p) < 0.061 := by
        have : (1 / 24 : ℝ) / Real.log 2 < 0.061 := by rw [div_lt_iff₀ hlog2_pos]; linarith
        linarith
      have h6 : 0 ≤ -log2 (1 - 4 * p) := by
        unfold log2; rw [← neg_div]
        exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))) (le_of_lt hlog2_pos)
      nlinarith
    have hθ_psi : psi p θ ≤ θ * (log2 (1 / p) + 1 / Real.log 2 -
        2 * (1 - 2 * p) * log2 ((1 - 4 * p) / (4 * p))) := by
      have hθ_h : binaryEntropy θ ≤ θ * (log2 (1 / p) + 1 / Real.log 2) := by
        rwa [div_le_iff₀ hθ_pos, mul_comm] at hdiv_le
      unfold psi; linarith
    exact le_trans hθ_psi (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hθ_pos) hneg)

/-- **Theorem 4(b) (Part 2)**: For every `p ∈ (0, 0.01]`, `Δ(p) ≤ 7.1 * p²`. -/
theorem delta_upper_bound_small {p : ℝ} (hp0 : 0 < p) (hp01 : p ≤ 0.01) :
    Delta p ≤ 7.1 * p ^ 2 := by
  have hp0' : 0 ≤ p := le_of_lt hp0
  have hp1' : p ≤ 1 := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (0.6931 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < (0.6932 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  obtain ⟨θ, ⟨hθ0, hθhalf⟩, hθeq⟩ := exists_psi_eq_delta hp0' hp1'
  rw [← hθeq]
  by_cases hθp : p ≤ θ
  · exact le_trans (psi_nonpos_of_ge_p hp0 hp01 hθp hθhalf) (by positivity)
  · have hθ_lt : θ < p := lt_of_not_ge hθp
    have hconv_le2p : binaryConv θ p ≤ 2 * p := by unfold binaryConv; nlinarith
    have hconv_gep : p ≤ binaryConv θ p := by unfold binaryConv; nlinarith
    have hdiff_ge := binaryEntropy_sub_ge_mul_deriv hp0 hconv_gep hconv_le2p (by linarith)
    have hconv_sub : binaryConv θ p - p = θ * (1 - 2 * p) := by unfold binaryConv; ring
    rw [hconv_sub] at hdiff_ge
    set a' : ℝ := 2 * (1 - 2 * p) * log2 ((1 - 2 * p) / (2 * p))
    have ha'_pos : 0 < a' := by
      refine mul_pos (by linarith) ?_
      unfold log2
      exact div_pos (Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))) hlog2_pos
    have hpsi_le : psi p θ ≤ (2 : ℝ) ^ (-a') / Real.log 2 := by
      have h1 : psi p θ ≤ binaryEntropy θ - a' * θ := by unfold psi; dsimp only [a']; linarith
      exact le_trans h1 (binaryEntropy_sub_linear_le hθ0 (by linarith) ha'_pos)
    have hpow_eq : (2 : ℝ) ^ (-a') = ((2 * p) / (1 - 2 * p)) ^ 2 *
        Real.exp (4 * p * Real.log ((1 - 2 * p) / (2 * p))) := by
      dsimp only [a']
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      unfold log2
      have h1 : Real.log 2 * -(2 * (1 - 2 * p) * (Real.log ((1 - 2 * p) / (2 * p)) / Real.log 2)) =
          2 * Real.log ((2 * p) / (1 - 2 * p)) + 4 * p * Real.log ((1 - 2 * p) / (2 * p)) := by
        rw [Real.log_div (ne_of_gt (by linarith)) (ne_of_gt (by linarith)),
            Real.log_div (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]
        field_simp [ne_of_gt hlog2_pos]; ring
      rw [h1, Real.exp_add]
      congr 1
      rw [mul_comm (2 : ℝ), ← Real.rpow_def_of_pos (div_pos (by linarith) (by linarith))]
      norm_cast
    have harg_le : 4 * p * Real.log ((1 - 2 * p) / (2 * p)) ≤ 0.1577 := by
      have hlog1 : Real.log ((1 - 2 * p) / (2 * p)) ≤ Real.log (1 / (2 * p)) :=
        Real.log_le_log (div_pos (by linarith) (by linarith))
          (div_le_div_of_nonneg_right (by linarith) (by linarith))
      have hmono : MonotoneOn (fun u : ℝ => u * Real.log (1 / (2 * u))) (Set.Ioc 0 0.01) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 0.01) ?_ ?_ ?_
        · exact continuousOn_id.mul (ContinuousOn.log
            (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
              (fun u hu => by change 2 * u ≠ 0; exact ne_of_gt (by linarith [hu.1])))
            (fun u hu => ne_of_gt (div_pos one_pos (by linarith [hu.1]))))
        · intro u hu; rw [interior_Ioc] at hu
          have hd : HasDerivAt (fun t : ℝ => Real.log (1 / (2 * t))) (-1 / u) u := by
            have heq : ∀ᶠ t in nhds u, Real.log (1 / (2 * t)) = -Real.log 2 - Real.log t := by
              filter_upwards [Ioi_mem_nhds hu.1] with t ht
              rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt ht)]; ring
            have h := (hasDerivAt_const u (-Real.log 2)).sub (Real.hasDerivAt_log (ne_of_gt hu.1))
            have hfn : ((fun _ : ℝ => -Real.log 2) - Real.log) = (fun t => -Real.log 2 - Real.log t) := rfl
            rw [hfn] at h
            convert h.congr_of_eventuallyEq heq using 1; ring
          exact ((hasDerivAt_id u).mul hd).differentiableAt.differentiableWithinAt
        · intro u hu; rw [interior_Ioc] at hu
          have hd : HasDerivAt (fun t : ℝ => Real.log (1 / (2 * t))) (-1 / u) u := by
            have heq : ∀ᶠ t in nhds u, Real.log (1 / (2 * t)) = -Real.log 2 - Real.log t := by
              filter_upwards [Ioi_mem_nhds hu.1] with t ht
              rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt ht)]; ring
            have h := (hasDerivAt_const u (-Real.log 2)).sub (Real.hasDerivAt_log (ne_of_gt hu.1))
            have hfn : ((fun _ : ℝ => -Real.log 2) - Real.log) = (fun t => -Real.log 2 - Real.log t) := rfl
            rw [hfn] at h
            convert h.congr_of_eventuallyEq heq using 1; ring
          have hmul : HasDerivAt (fun t : ℝ => t * Real.log (1 / (2 * t)))
              (1 * Real.log (1 / (2 * u)) + u * (-1 / u)) u :=
            (hasDerivAt_id u).mul hd
          rw [hmul.deriv]
          have hsimp : 1 * Real.log (1 / (2 * u)) + u * (-1 / u) = Real.log (1 / (2 * u)) - 1 := by
            field_simp [ne_of_gt hu.1]; ring
          rw [hsimp]
          have hgt : Real.exp 1 < 1 / (2 * u) := by
            have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
            have h50 : (50 : ℝ) < 1 / (2 * u) := by rw [lt_div_iff₀ (by linarith [hu.1])]; linarith [hu.2]
            linarith
          have := Real.log_lt_log (Real.exp_pos 1) hgt
          rw [Real.log_exp] at this; linarith
      have h50 : p * Real.log (1 / (2 * p)) ≤ 0.01 * Real.log 50 := by
        have h := hmono ⟨hp0, hp01⟩ ⟨by norm_num, le_rfl⟩ hp01
        norm_num at h ⊢; exact h
      have hln50 : Real.log 50 ≤ 3.941 := by
        have h1 : Real.log 50 = 6 * Real.log 2 + Real.log (50 / 64) := by
          have : (50 : ℝ) = 2 ^ (6 : ℕ) * (50 / 64) := by norm_num
          rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
        have h2 : Real.log (50 / 64 : ℝ) ≤ -7 / 32 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 50 / 64)]
        linarith
      nlinarith
    have hexp_le : Real.exp (4 * p * Real.log ((1 - 2 * p) / (2 * p))) ≤ 1.179 := by
      have h1 : Real.exp (4 * p * Real.log ((1 - 2 * p) / (2 * p))) ≤ Real.exp 0.1577 :=
        Real.exp_le_exp.mpr harg_le
      have h2 : Real.exp 0.1577 = (Real.exp (0.1577 / 2)) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; norm_num
      have h3 : Real.exp (0.1577 / 2) ≤ (1 - 0.1577 / 2)⁻¹ := by
        have h := Real.add_one_le_exp (-(0.1577 / 2 : ℝ))
        rw [Real.exp_neg] at h
        rw [le_inv_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 1 - 0.1577 / 2)]
        linarith
      have h4 : (Real.exp (0.1577 / 2)) ^ 2 ≤ ((1 - 0.1577 / 2)⁻¹) ^ 2 :=
        sq_le_sq' (by linarith [Real.exp_pos (0.1577 / 2)]) h3
      have h5 : ((1 - 0.1577 / 2 : ℝ)⁻¹) ^ 2 ≤ 1.179 := by norm_num
      linarith
    have hfrac_le : ((2 * p) / (1 - 2 * p)) ^ 2 ≤ (2 / 0.98) ^ 2 * p ^ 2 := by
      have h1 : (2 * p) / (1 - 2 * p) ≤ (2 / 0.98) * p := by
        rw [div_le_iff₀ (by linarith : 0 < 1 - 2 * p)]; nlinarith
      have h2 : ((2 * p) / (1 - 2 * p)) ^ 2 ≤ ((2 / 0.98) * p) ^ 2 :=
        sq_le_sq' (by nlinarith [div_nonneg (by linarith : 0 ≤ 2 * p) (by linarith : 0 ≤ 1 - 2 * p)]) h1
      linarith [mul_pow (2 / 0.98 : ℝ) p 2]
    have hfinal : (2 : ℝ) ^ (-a') / Real.log 2 ≤ 7.1 * p ^ 2 := by
      rw [hpow_eq, div_le_iff₀ hlog2_pos]
      have hprod : ((2 * p) / (1 - 2 * p)) ^ 2 * Real.exp (4 * p * Real.log ((1 - 2 * p) / (2 * p))) ≤
          ((2 / 0.98) ^ 2 * p ^ 2) * 1.179 :=
        mul_le_mul hfrac_le hexp_le (le_of_lt (Real.exp_pos _)) (by positivity)
      nlinarith [sq_nonneg p]
    exact le_trans hpsi_le hfinal

/-- **Theorem 4(b) (Part 3, eq. (22))**: `Δ(p) / p² → log₂ e = 1 / ln 2` as `p ↓ 0`. -/
theorem delta_div_sq_tendsto :
    Filter.Tendsto (fun p => Delta p / p ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / Real.log 2)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp4p : Filter.Tendsto (fun p : ℝ => p ^ (-4 * p)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hmul : Filter.Tendsto (fun p : ℝ => -4 * (p * Real.log p)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h0 : Filter.Tendsto (fun p : ℝ => p * Real.log p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using h0.const_mul (-4 : ℝ)
    have hexp := Real.continuous_exp.continuousAt.tendsto.comp hmul
    rw [Real.exp_zero] at hexp
    refine hexp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    simp only [Function.comp_apply]
    rw [Real.rpow_def_of_pos hp]; congr 1; ring
  have hlb_tendsto :
      Filter.Tendsto (fun p : ℝ => log2 (1 + (p / (1 - p)) ^ (2 * (1 - 2 * p))) / p ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / Real.log 2)) := by
    let z : ℝ → ℝ := fun p => (p / (1 - p)) ^ (2 * (1 - 2 * p))
    have hz_div : Filter.Tendsto (fun p : ℝ => z p / p ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have h1 : Filter.Tendsto (fun p : ℝ => (1 - p) ^ (-2 * (1 - 2 * p)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have hbase : Filter.Tendsto (fun p : ℝ => 1 - p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
          have : Continuous (fun p : ℝ => 1 - p) := by fun_prop
          simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
        have hexp : Filter.Tendsto (fun p : ℝ => -2 * (1 - 2 * p)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (-2)) := by
          have : Continuous (fun p : ℝ => -2 * (1 - 2 * p)) := by fun_prop
          simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
        simpa using hbase.rpow hexp (Or.inl (by norm_num))
      have hprod := h1.mul hp4p
      rw [mul_one] at hprod
      refine hprod.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with p hp
      dsimp only [z]
      have h1mp : 0 < 1 - p := by linarith [hp.2]
      rw [Real.div_rpow (le_of_lt hp.1) (le_of_lt h1mp), div_div,
          mul_comm ((1 - p) ^ (2 * (1 - 2 * p))), ← div_div,
          ← Real.rpow_natCast p 2, ← Real.rpow_sub hp.1, div_eq_mul_inv, mul_comm,
          ← Real.rpow_neg (le_of_lt h1mp)]
      congr 1
      · congr 1; ring
      · congr 1; push_cast; ring
    have hz_zero : Filter.Tendsto z (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hp2 : Filter.Tendsto (fun p : ℝ => p ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using ((continuous_pow 2 : Continuous fun p : ℝ => p ^ 2).tendsto 0).mono_left nhdsWithin_le_nhds
      have h := hz_div.mul hp2
      rw [one_mul] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with p hp
      exact div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos hp))
    have hlog_slope : Filter.Tendsto (fun u : ℝ => Real.log (1 + u) / u) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hlow : Filter.Tendsto (fun u : ℝ => 1 / (1 + u)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have h1 : ContinuousAt (fun u : ℝ => 1 / (1 + u)) 0 := by
          refine ContinuousAt.div continuousAt_const (continuousAt_const.add continuousAt_id)
            (by change (1 : ℝ) + 0 ≠ 0; norm_num)
        simpa using h1.tendsto.mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with u hu
        have hu0 : 0 < u := hu
        have h1u : 0 < 1 + u := by linarith
        have h := Real.log_le_sub_one_of_pos (div_pos one_pos h1u)
        have hlog : Real.log (1 / (1 + u)) = -Real.log (1 + u) := by rw [one_div, Real.log_inv]
        rw [hlog] at h
        have hsub : 1 - 1 / (1 + u) = u / (1 + u) := by field_simp [ne_of_gt h1u]; ring
        have hge : u / (1 + u) ≤ Real.log (1 + u) := by linarith
        rw [le_div_iff₀ hu0, div_mul_eq_mul_div, one_mul]; exact hge
      · filter_upwards [self_mem_nhdsWithin] with u hu
        have hu0 : 0 < u := hu
        rw [div_le_one hu0]
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)]
    have hz_nhdsGT : Filter.Tendsto z (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hz_zero, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with p hp
      exact Real.rpow_pos_of_pos (div_pos hp.1 (by linarith [hp.2])) _
    have hcomp := (hlog_slope.comp hz_nhdsGT).mul hz_div
    rw [mul_one] at hcomp
    have hdiv := hcomp.div_const (Real.log 2)
    refine hdiv.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with p hp
    have hzpos : 0 < z p := Real.rpow_pos_of_pos (div_pos hp.1 (by linarith [hp.2])) _
    change (Real.log (1 + z p) / z p) * (z p / p ^ 2) / Real.log 2 =
        Real.log (1 + z p) / Real.log 2 / p ^ 2
    field_simp [ne_of_gt hzpos, ne_of_gt hlog2_pos, ne_of_gt hp.1]
  let r_p : ℝ → ℝ := fun p => p + p * Real.sqrt p
  let A_p : ℝ → ℝ := fun p => 2 * (1 - 2 * p) * log2 ((1 - r_p p) / r_p p)
  have hub_tendsto :
      Filter.Tendsto (fun p : ℝ => ((2 : ℝ) ^ (-A_p p) / Real.log 2) / p ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / Real.log 2)) := by
    have hratio : Filter.Tendsto (fun p : ℝ => (2 : ℝ) ^ (-A_p p) / p ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hbase : Filter.Tendsto (fun p : ℝ => (1 + Real.sqrt p) / (1 - r_p p))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have h1 : Filter.Tendsto (fun p : ℝ => 1 + Real.sqrt p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
          simpa using (tendsto_const_nhds.add ((Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds))
        have h2 : Filter.Tendsto (fun p : ℝ => 1 - r_p p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
          have : Continuous (fun p : ℝ => 1 - (p + p * Real.sqrt p)) := by fun_prop
          simpa [r_p] using (this.tendsto 0).mono_left nhdsWithin_le_nhds
        have hdiv := h1.div h2 (by norm_num)
        rw [div_one] at hdiv; exact hdiv
      have hexp : Filter.Tendsto (fun p : ℝ => 2 * (1 - 2 * p)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
        have : Continuous (fun p : ℝ => 2 * (1 - 2 * p)) := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      have h1 := hbase.rpow hexp (Or.inl (by norm_num))
      have hprod := h1.mul hp4p
      rw [Real.one_rpow, one_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 0.01)] with p hp
      have h1mr : 0 < 1 - r_p p := by
        dsimp only [r_p]
        have hsq : Real.sqrt p ≤ 0.1 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.1)]
          exact Real.sqrt_le_sqrt (by linarith [hp.2])
        nlinarith [hp.1, hp.2]
      have hr_fac : r_p p = p * (1 + Real.sqrt p) := by dsimp only [r_p]; ring
      dsimp only [A_p]
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          Real.rpow_def_of_pos (div_pos (by positivity) h1mr),
          Real.rpow_def_of_pos hp.1, ← Real.exp_add]
      have hlhs : (Real.exp (Real.log 2 * -(2 * (1 - 2 * p) * log2 ((1 - r_p p) / r_p p)))) / p ^ 2 =
          Real.exp (Real.log 2 * -(2 * (1 - 2 * p) * log2 ((1 - r_p p) / r_p p)) - 2 * Real.log p) := by
        rw [Real.exp_sub]
        congr 1
        rw [show (2 : ℝ) * Real.log p = ↑(2 : ℕ) * Real.log p by norm_num, Real.exp_nat_mul, Real.exp_log hp.1]
      rw [hlhs]; congr 1; unfold log2
      rw [hr_fac] at h1mr ⊢
      rw [Real.log_div (ne_of_gt h1mr) (ne_of_gt (mul_pos hp.1 (by positivity))),
          Real.log_mul (ne_of_gt hp.1) (ne_of_gt (by positivity : 0 < 1 + Real.sqrt p)),
          Real.log_div (ne_of_gt (by positivity : 0 < 1 + Real.sqrt p)) (ne_of_gt h1mr)]
      field_simp [ne_of_gt hlog2_pos]; ring
    simpa [div_div, mul_comm] using hratio.div_const (Real.log 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_tendsto hub_tendsto ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with p hp
    exact div_le_div_of_nonneg_right (delta_lower_bound hp.1 hp.2) (sq_nonneg p)
  · have hsmall : ∀ᶠ p in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        p < 0.01 ∧
        (1 / Real.log 2 + (3 / 2) * log2 (1 / p) - 2 * (1 - 2 * p) * log2 ((1 - 2 * p) / (2 * p)) ≤ 0) := by
      have hlim : Filter.Tendsto
          (fun p : ℝ => 1 / Real.log 2 + (3 / 2) * log2 (1 / p) - 2 * (1 - 2 * p) * log2 ((1 - 2 * p) / (2 * p)))
          (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
        have hlog_inf : Filter.Tendsto (fun p : ℝ => log2 (1 / p)) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
          unfold log2
          have h1 : Filter.Tendsto (fun p : ℝ => 1 / p) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
            tendsto_inv_nhdsGT_zero.congr (fun p => (one_div p).symm)
          exact (Real.tendsto_log_atTop.comp h1).atTop_div_const hlog2_pos
        have hcoef : Filter.Tendsto (fun p : ℝ => 1 / 2 - 4 * p) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2)) := by
          have : Continuous (fun p : ℝ => 1 / 2 - 4 * p) := by fun_prop
          simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
        have hconst : Filter.Tendsto (fun p : ℝ => 1 / Real.log 2 + 2 * (1 - 2 * p) * log2 (2 / (1 - 2 * p)))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / Real.log 2 + 2)) := by
          have h2 : Filter.Tendsto (fun p : ℝ => 2 / (1 - 2 * p)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
            have : ContinuousAt (fun p : ℝ => 2 / (1 - 2 * p)) 0 :=
              continuousAt_const.div (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
                (by change (1 : ℝ) - 2 * 0 ≠ 0; norm_num)
            simpa using this.tendsto.mono_left nhdsWithin_le_nhds
          have hlog2_t : Filter.Tendsto (fun p : ℝ => log2 (2 / (1 - 2 * p))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
            unfold log2
            have := ((Real.continuousAt_log (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp h2).div_const (Real.log 2)
            rwa [div_self (ne_of_gt hlog2_pos)] at this
          have hfac : Filter.Tendsto (fun p : ℝ => 2 * (1 - 2 * p)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
            have : Continuous (fun p : ℝ => 2 * (1 - 2 * p)) := by fun_prop
            simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
          simpa using tendsto_const_nhds.add (hfac.mul hlog2_t)
        have hpos_prod := Filter.Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) hcoef hlog_inf
        have hprod : Filter.Tendsto (fun p : ℝ => -((1 / 2 - 4 * p) * log2 (1 / p)))
            (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot :=
          Filter.tendsto_neg_atTop_atBot.comp hpos_prod
        have htot := Filter.Tendsto.atBot_add hprod hconst
        refine htot.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with p hp
        unfold log2
        have hlog1 : Real.log ((1 - 2 * p) / (2 * p)) = Real.log (1 - 2 * p) - (Real.log 2 + Real.log p) := by
          rw [Real.log_div (ne_of_gt (by linarith [hp.2])) (ne_of_gt (by linarith [hp.1])),
              Real.log_mul (by norm_num) (ne_of_gt hp.1)]
        have hlog2_div : Real.log (2 / (1 - 2 * p)) = Real.log 2 - Real.log (1 - 2 * p) :=
          Real.log_div (by norm_num) (ne_of_gt (by linarith [hp.2]))
        have hlog_inv : Real.log (1 / p) = -Real.log p := by rw [one_div, Real.log_inv]
        rw [hlog1, hlog2_div, hlog_inv]
        field_simp [ne_of_gt hlog2_pos]; ring
      have hev1 := Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 0.01)
      have hev2 := hlim.eventually (Filter.eventually_le_atBot (0 : ℝ))
      filter_upwards [hev1, hev2] with p hp1 hp2
      exact ⟨hp1.2, hp2⟩
    filter_upwards [self_mem_nhdsWithin, hsmall] with p hp0 ⟨hp01, hneg_mid⟩
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg p)
    obtain ⟨θ, ⟨hθ0, hθhalf⟩, hθeq⟩ := exists_psi_eq_delta (le_of_lt hp0) (by linarith)
    rw [← hθeq]
    by_cases hθp : p ≤ θ
    · exact le_trans (psi_nonpos_of_ge_p hp0 (le_of_lt hp01) hθp hθhalf) (by positivity)
    · have hθ_lt_p : θ < p := lt_of_not_ge hθp
      by_cases hθmid : p * Real.sqrt p ≤ θ
      · have hθ_pos : 0 < θ := lt_of_lt_of_le (mul_pos hp0 (Real.sqrt_pos.mpr hp0)) hθmid
        have hpsq_pos : 0 < p * Real.sqrt p := mul_pos hp0 (Real.sqrt_pos.mpr hp0)
        have hpsq_lt1 : p * Real.sqrt p < 1 := by
          have : Real.sqrt p < 1 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (le_of_lt hp0) (by linarith)
          nlinarith
        have hdiv_le : binaryEntropy θ / θ ≤ (3 / 2) * log2 (1 / p) + 1 / Real.log 2 := by
          have h1 := binaryEntropy_div_antitone ⟨hpsq_pos, le_of_lt hpsq_lt1⟩ ⟨hθ_pos, by linarith⟩ hθmid
          have h2 := binaryEntropy_upper_elem hpsq_pos hpsq_lt1
          have h3 : binaryEntropy (p * Real.sqrt p) / (p * Real.sqrt p) ≤
              log2 (1 / (p * Real.sqrt p)) + 1 / Real.log 2 := by
            rw [div_le_iff₀ hpsq_pos]; linarith
          have hlog_eq : log2 (1 / (p * Real.sqrt p)) = (3 / 2) * log2 (1 / p) := by
            unfold log2
            rw [one_div, one_div, Real.log_inv, Real.log_inv,
                Real.log_mul (ne_of_gt hp0) (ne_of_gt (Real.sqrt_pos.mpr hp0)),
                Real.log_sqrt (le_of_lt hp0)]
            ring
          linarith
        have hconv_le2p : binaryConv θ p ≤ 2 * p := by unfold binaryConv; nlinarith
        have hconv_gep : p ≤ binaryConv θ p := by unfold binaryConv; nlinarith
        have hdiff_ge := binaryEntropy_sub_ge_mul_deriv hp0 hconv_gep hconv_le2p (by linarith)
        have hconv_sub : binaryConv θ p - p = θ * (1 - 2 * p) := by unfold binaryConv; ring
        rw [hconv_sub] at hdiff_ge
        have hθ_h : binaryEntropy θ ≤ θ * ((3 / 2) * log2 (1 / p) + 1 / Real.log 2) := by
          rwa [div_le_iff₀ hθ_pos, mul_comm] at hdiv_le
        have hpsi_nonpos : psi p θ ≤ 0 := by
          have : psi p θ ≤ θ * (1 / Real.log 2 + (3 / 2) * log2 (1 / p) -
              2 * (1 - 2 * p) * log2 ((1 - 2 * p) / (2 * p))) := by
            unfold psi; linarith
          exact le_trans this (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hθ_pos) hneg_mid)
        exact le_trans hpsi_nonpos (by positivity)
      · have hθ_le : θ ≤ p * Real.sqrt p := le_of_not_ge hθmid
        have hconv_le : binaryConv θ p ≤ r_p p := by unfold binaryConv; dsimp only [r_p]; nlinarith
        have hconv_ge : p ≤ binaryConv θ p := by unfold binaryConv; nlinarith
        have hr_lt_half : r_p p < 1 / 2 := by
          dsimp only [r_p]
          have hsq : Real.sqrt p ≤ 0.1 := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.1)]
            exact Real.sqrt_le_sqrt (by linarith)
          nlinarith
        have hdiff_ge := binaryEntropy_sub_ge_mul_deriv hp0 hconv_ge hconv_le (by linarith)
        have hconv_sub : binaryConv θ p - p = θ * (1 - 2 * p) := by unfold binaryConv; ring
        rw [hconv_sub] at hdiff_ge
        have hA_pos : 0 < A_p p := by
          dsimp only [A_p]
          have hp_pos : 0 < p := hp0
          refine mul_pos (by linarith) ?_
          unfold log2
          exact div_pos (Real.log_pos ((one_lt_div (by dsimp only [r_p]; positivity)).mpr (by linarith))) hlog2_pos
        have h1 : psi p θ ≤ binaryEntropy θ - A_p p * θ := by unfold psi; dsimp only [A_p]; linarith
        exact le_trans h1 (binaryEntropy_sub_linear_le hθ0 (by linarith) hA_pos)

/-- **Analytic Part of Theorem 4(c)**:
    For every `p ∈ (0, 0.01]`, `½ h(2p) < RP(p)`. -/
theorem half_binaryEntropy_lt_rpBound_small {p : ℝ} (hp0 : 0 < p) (hp01 : p ≤ 0.01) :
    (1 / 2 : ℝ) * binaryEntropy (2 * p) < rpBound p (le_of_lt hp0) (by linarith) := by
  rw [rpBound_eq_binaryEntropy_sub_delta hp0 (by linarith)]
  have h1 := half_binaryEntropy_two_mul_le hp0 (by linarith)
  have h2 := delta_upper_bound_small hp0 hp01
  nlinarith

end InfoTheory.PaperProofs.ObliviousTransferCapacityBsc
