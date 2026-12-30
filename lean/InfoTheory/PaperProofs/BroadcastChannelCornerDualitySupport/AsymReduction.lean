import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Lemma 2 (`lem:reduction`): Analytic Edge Convexity and One-Dimensional Dual Reduction

Defines the `3 × 2 × 2` rational broadcast channel `W_asym` with `δ = 1/5`, `α = 1/4`,
`λ = 4/5`, proves the closed-form mutual information identities, and formalizes:
- Part (a) (`asym_edge_convexity`): strict convexity of `φ_L, φ_R` on `[0, 1]` via the
  second-derivative identity `(h₂(r t) - h₂(t))'' ln 2 = (1 - r) / (t (1 - t) (1 - r t)) > 0`,
  and the edge-tangent affine minorant criterion `ℓ ≤ f_{2K}` on `Δ₂`.
- Part (b) (`asym_1d_convex_reduction`): continuity on `[0, 1]`, `C¹` regularity on `(0, 1)`,
  the second-derivative bound `M_{ℓ,L}''(q₀) ln 2 ≥ 7/5 > 0` off at most one transition point,
  strict convexity of `M_{ℓ,L}` on `[0, 1]`, and the endpoint-to-subinterval implication
  `max(M_{ℓ,L}(t_L), M_{ℓ,L}(t_R)) ≤ 0 → G_K(q) - λ f_{12}(q) ≤ L(q)`.
-/

open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.BroadcastChannelCornerDuality

open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational

/-! ### Derivatives and convexity of `binaryEntropy` on `(0, 1)` -/

lemma binaryEntropy_eq_log (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    binaryEntropy t = (-t * Real.log t - (1 - t) * Real.log (1 - t)) / Real.log 2 := by
  unfold binaryEntropy negPLogP log2
  rw [if_neg (not_le.mpr h0), if_neg (not_le.mpr (sub_pos.mpr h1))]
  ring

lemma binaryEntropy_zero : binaryEntropy 0 = 0 := by
  unfold binaryEntropy negPLogP log2; simp

lemma binaryEntropy_one : binaryEntropy 1 = 0 := by
  unfold binaryEntropy negPLogP log2; simp

lemma binaryEntropy_symm (t : ℝ) : binaryEntropy (1 - t) = binaryEntropy t := by
  unfold binaryEntropy; simp [add_comm]

lemma continuous_binaryEntropy : Continuous binaryEntropy := by
  have hneg : Continuous negPLogP := by
    have h : negPLogP = fun p : ℝ => -(max p 0 * Real.log (max p 0)) / Real.log 2 := by
      funext p
      unfold negPLogP log2
      by_cases hp : p ≤ 0
      · simp [hp, max_eq_right hp]
      · push Not at hp
        simp [not_le.mpr hp, max_eq_left hp.le]; ring
    rw [h]
    exact (Real.continuous_mul_log.comp (continuous_id.max continuous_const)).neg.div_const _
  exact hneg.add (hneg.comp (continuous_const.sub continuous_id))

/-- First derivative of `binaryEntropy` on `(0, 1)`: `h₂'(t) = log((1 - t) / t) / log 2`. -/
lemma hasDerivAt_binaryEntropy {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    HasDerivAt binaryEntropy (Real.log ((1 - t) / t) / Real.log 2) t := by
  have h1t : 0 < 1 - t := sub_pos.mpr h1
  have heq : binaryEntropy =ᶠ[𝓝 t]
      fun u => (-u * Real.log u - (1 - u) * Real.log (1 - u)) / Real.log 2 := by
    filter_upwards [Ioo_mem_nhds h0 h1] with u ⟨hu0, hu1⟩
    exact binaryEntropy_eq_log u hu0 hu1
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hd1 : HasDerivAt (fun u : ℝ => -u * Real.log u) (-(Real.log t + 1)) t := by
    refine ((hasDerivAt_id t).neg.mul (Real.hasDerivAt_log h0.ne')).congr_deriv ?_
    simp only [Pi.neg_apply, id_eq]; field_simp [h0.ne']; ring
  have hd2 : HasDerivAt (fun u : ℝ => (1 - u) * Real.log (1 - u)) (-(Real.log (1 - t) + 1)) t := by
    have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hlog : HasDerivAt (fun u : ℝ => Real.log (1 - u)) (-1 / (1 - t)) t :=
      ((Real.hasDerivAt_log h1t.ne').comp t hsub).congr_deriv (by ring)
    refine (hsub.mul hlog).congr_deriv ?_
    field_simp [h1t.ne']; ring
  have hsub := (hd1.sub hd2).div_const (Real.log 2)
  convert hsub using 1
  rw [Real.log_div h1t.ne' h0.ne']
  ring

/-- Derivative of `h₂'` on `(0, 1)`: `h₂''(t) = -1 / (t * (1 - t) * log 2)`. -/
lemma hasDerivAt_binaryEntropy_deriv {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    HasDerivAt (fun u => Real.log ((1 - u) / u) / Real.log 2)
      (-1 / (t * (1 - t) * Real.log 2)) t := by
  have h1t : 0 < 1 - t := sub_pos.mpr h1
  have heq : (fun u => Real.log ((1 - u) / u) / Real.log 2) =ᶠ[𝓝 t]
      fun u => (Real.log (1 - u) - Real.log u) / Real.log 2 := by
    filter_upwards [Ioo_mem_nhds h0 h1] with u ⟨hu0, hu1⟩
    rw [Real.log_div (sub_pos.mpr hu1).ne' hu0.ne']
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hd1 : HasDerivAt (fun u => Real.log (1 - u)) (-1 / (1 - t)) t := by
    have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
    exact ((Real.hasDerivAt_log h1t.ne').comp t hsub).congr_deriv (by ring)
  have hd2 : HasDerivAt Real.log (1 / t) t := by
    simpa [one_div] using Real.hasDerivAt_log h0.ne'
  have hsub := (hd1.sub hd2).div_const (Real.log 2)
  convert hsub using 1
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [h0.ne', h1t.ne', hlog2]
  ring

lemma strictConcaveOn_binaryEntropy : StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) binaryEntropy := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hderiv_anti : StrictAntiOn (fun u => Real.log ((1 - u) / u) / Real.log 2) (Set.Ioo 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) ?_ ?_
    · intro x hx
      exact (hasDerivAt_binaryEntropy_deriv hx.1 hx.2).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      rw [(hasDerivAt_binaryEntropy_deriv hx.1 hx.2).deriv]
      have hx0 : 0 < x := hx.1
      have h1x : 0 < 1 - x := sub_pos.mpr hx.2
      exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  exact StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc 0 1)
    continuous_binaryEntropy.continuousOn
    (by
      intro x hx y hy hxy
      rw [interior_Icc] at hx hy
      rw [(hasDerivAt_binaryEntropy hx.1 hx.2).deriv, (hasDerivAt_binaryEntropy hy.1 hy.2).deriv]
      exact hderiv_anti hx hy hxy)

lemma concaveOn_binaryEntropy : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) binaryEntropy :=
  strictConcaveOn_binaryEntropy.concaveOn

/-! ### Edge functions `φ_L`, `φ_R` and Lemma 2(a) -/

/-- Edge function `φ_r(t) := h₂(r t) - h₂(t) - t c` for `r ∈ (0, 1)`. -/
noncomputable def edgePhi (r c t : ℝ) : ℝ :=
  binaryEntropy (r * t) - binaryEntropy t - t * c

/-- Explicit first derivative of `edgePhi r c` on `(0, 1)`. -/
noncomputable def edgePhiDeriv (r c t : ℝ) : ℝ :=
  (r * Real.log ((1 - r * t) / (r * t)) - Real.log ((1 - t) / t)) / Real.log 2 - c

lemma hasDerivAt_edgePhi {r c t : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (edgePhi r c) (edgePhiDeriv r c t) t := by
  have hrt0 : 0 < r * t := mul_pos hr0 ht0
  have hrt1 : r * t < 1 := by nlinarith
  have hd1 : HasDerivAt (fun u => binaryEntropy (r * u))
      (Real.log ((1 - r * t) / (r * t)) / Real.log 2 * r) t := by
    have hmul : HasDerivAt (fun u : ℝ => r * u) r t := by
      simpa using (hasDerivAt_id t).const_mul r
    exact (hasDerivAt_binaryEntropy hrt0 hrt1).comp t hmul
  have hd2 := hasDerivAt_binaryEntropy ht0 ht1
  have hd3 : HasDerivAt (fun u : ℝ => u * c) c t := by
    simpa using (hasDerivAt_id t).mul_const c
  have htot := (hd1.sub hd2).sub hd3
  have heq : Real.log ((1 - r * t) / (r * t)) / Real.log 2 * r -
      Real.log ((1 - t) / t) / Real.log 2 - c = edgePhiDeriv r c t := by
    unfold edgePhiDeriv; ring
  rw [← heq]; exact htot

/-- Second-derivative identity \eqref{eq:d2_edge}:
`(h₂(r t) - h₂(t))'' = (1 - r) / (t (1 - t) (1 - r t) ln 2) > 0`. -/
lemma hasDerivAt_edgePhiDeriv {r c t : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (edgePhiDeriv r c) ((1 - r) / (t * (1 - t) * (1 - r * t) * Real.log 2)) t := by
  have hrt0 : 0 < r * t := mul_pos hr0 ht0
  have hrt1 : r * t < 1 := by nlinarith
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have h1rt : 0 < 1 - r * t := sub_pos.mpr hrt1
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hd1 : HasDerivAt (fun u => r * (Real.log ((1 - r * u) / (r * u)) / Real.log 2))
      (r * (-1 / ((r * t) * (1 - r * t) * Real.log 2) * r)) t := by
    have hmul : HasDerivAt (fun u : ℝ => r * u) r t := by
      simpa using (hasDerivAt_id t).const_mul r
    exact ((hasDerivAt_binaryEntropy_deriv hrt0 hrt1).comp t hmul).const_mul r
  have hd2 := hasDerivAt_binaryEntropy_deriv ht0 ht1
  have hrew : edgePhiDeriv r c = fun u =>
      r * (Real.log ((1 - r * u) / (r * u)) / Real.log 2) -
        Real.log ((1 - u) / u) / Real.log 2 - c := by
    funext u; unfold edgePhiDeriv; ring
  rw [hrew]
  have htot := (hd1.sub hd2).sub (hasDerivAt_const t c)
  convert htot using 1
  field_simp [hr0.ne', ht0.ne', h1t.ne', h1rt.ne', hlog2]
  ring

lemma strictConvexOn_edgePhi {r c : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) (edgePhi r c) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcont : ContinuousOn (edgePhi r c) (Set.Icc 0 1) :=
    ((continuous_binaryEntropy.comp (continuous_const.mul continuous_id)).sub
      continuous_binaryEntropy |>.sub (continuous_id.mul continuous_const)).continuousOn
  have hmono : StrictMonoOn (edgePhiDeriv r c) (Set.Ioo 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ ?_
    · intro x hx
      exact (hasDerivAt_edgePhiDeriv hr0 hr1 hx.1 hx.2).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      rw [(hasDerivAt_edgePhiDeriv hr0 hr1 hx.1 hx.2).deriv]
      have hx0 : 0 < x := hx.1
      have h1r : 0 < 1 - r := sub_pos.mpr hr1
      have h1x : 0 < 1 - x := sub_pos.mpr hx.2
      have h1rx : 0 < 1 - r * x := by nlinarith
      exact div_pos h1r (by positivity)
  exact StrictMonoOn.strictConvexOn_of_deriv (convex_Icc 0 1) hcont (by
    intro x hx y hy hxy
    rw [interior_Icc] at hx hy
    rw [(hasDerivAt_edgePhi hr0 hr1 hx.1 hx.2).deriv, (hasDerivAt_edgePhi hr0 hr1 hy.1 hy.2).deriv]
    exact hmono hx hy hxy)

/-- Tangent-line lower bound for a differentiable convex function on `[0, 1]`. -/
lemma edgePhi_tangent_le {r c b t : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    edgePhi r c b + (t - b) * edgePhiDeriv r c b ≤ edgePhi r c t := by
  have hconv := (strictConvexOn_edgePhi (c := c) hr0 hr1).convexOn
  have hd := hasDerivAt_edgePhi (c := c) hr0 hr1 hb0 hb1
  have hcont : ContinuousOn (edgePhi r c) (Set.Icc 0 1) :=
    ((continuous_binaryEntropy.comp (continuous_const.mul continuous_id)).sub
      continuous_binaryEntropy |>.sub (continuous_id.mul continuous_const)).continuousOn
  rcases lt_trichotomy t b with hlt | rfl | hgt
  · -- t < b: MVT on [t, b]
    have hmvt : ∃ ξ ∈ Set.Ioo t b, edgePhiDeriv r c ξ = (edgePhi r c b - edgePhi r c t) / (b - t) := by
      have hdiff : DifferentiableOn ℝ (edgePhi r c) (Set.Ioo t b) := fun u hu =>
        (hasDerivAt_edgePhi hr0 hr1 (lt_of_le_of_lt ht0 hu.1) (lt_trans hu.2 hb1)).differentiableAt.differentiableWithinAt
      obtain ⟨ξ, hξ, hEq⟩ := exists_deriv_eq_slope (edgePhi r c) hlt
        (hcont.mono (Set.Icc_subset_Icc ht0 hb1.le)) hdiff
      refine ⟨ξ, hξ, ?_⟩
      rw [← (hasDerivAt_edgePhi hr0 hr1 (lt_of_le_of_lt ht0 hξ.1) (lt_trans hξ.2 hb1)).deriv]
      exact hEq
    obtain ⟨ξ, hξ, hEq⟩ := hmvt
    have hξ0 : 0 < ξ := lt_of_le_of_lt ht0 hξ.1
    have hξ1 : ξ < 1 := lt_trans hξ.2 hb1
    have hle : edgePhiDeriv r c ξ ≤ edgePhiDeriv r c b := by
      have hmono : StrictMonoOn (edgePhiDeriv r c) (Set.Ioo 0 1) := by
        refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
          (fun x hx => (hasDerivAt_edgePhiDeriv hr0 hr1 hx.1 hx.2).continuousAt.continuousWithinAt)
          (fun x hx => by
            rw [interior_Ioo] at hx
            rw [(hasDerivAt_edgePhiDeriv hr0 hr1 hx.1 hx.2).deriv]
            have hx0 : 0 < x := hx.1
            have h1r : 0 < 1 - r := sub_pos.mpr hr1
            have h1x : 0 < 1 - x := sub_pos.mpr hx.2
            have h1rx : 0 < 1 - r * x := by nlinarith
            have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
            exact div_pos h1r (by positivity))
      exact (hmono ⟨hξ0, hξ1⟩ ⟨hb0, hb1⟩ hξ.2).le
    rw [hEq, div_le_iff₀ (sub_pos.mpr hlt)] at hle
    linarith
  · simp
  · -- b < t: MVT on [b, t]
    have hmvt : ∃ ξ ∈ Set.Ioo b t, edgePhiDeriv r c ξ = (edgePhi r c t - edgePhi r c b) / (t - b) := by
      have hdiff : DifferentiableOn ℝ (edgePhi r c) (Set.Ioo b t) := fun u hu =>
        (hasDerivAt_edgePhi hr0 hr1 (lt_trans hb0 hu.1) (lt_of_lt_of_le hu.2 ht1)).differentiableAt.differentiableWithinAt
      obtain ⟨ξ, hξ, hEq⟩ := exists_deriv_eq_slope (edgePhi r c) hgt
        (hcont.mono (Set.Icc_subset_Icc hb0.le ht1)) hdiff
      refine ⟨ξ, hξ, ?_⟩
      rw [← (hasDerivAt_edgePhi hr0 hr1 (lt_trans hb0 hξ.1) (lt_of_lt_of_le hξ.2 ht1)).deriv]
      exact hEq
    obtain ⟨ξ, hξ, hEq⟩ := hmvt
    have hξ0 : 0 < ξ := lt_trans hb0 hξ.1
    have hξ1 : ξ < 1 := lt_of_lt_of_le hξ.2 ht1
    have hle : edgePhiDeriv r c b ≤ edgePhiDeriv r c ξ := by
      have hmono : StrictMonoOn (edgePhiDeriv r c) (Set.Ioo 0 1) := by
        refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
          (fun x hx => (hasDerivAt_edgePhiDeriv hr0 hr1 hx.1 hx.2).continuousAt.continuousWithinAt)
          (fun x hx => by
            rw [interior_Ioo] at hx
            rw [(hasDerivAt_edgePhiDeriv hr0 hr1 hx.1 hx.2).deriv]
            have hx0 : 0 < x := hx.1
            have h1r : 0 < 1 - r := sub_pos.mpr hr1
            have h1x : 0 < 1 - x := sub_pos.mpr hx.2
            have h1rx : 0 < 1 - r * x := by nlinarith
            have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
            exact div_pos h1r (by positivity))
      exact (hmono ⟨hb0, hb1⟩ ⟨hξ0, hξ1⟩ hξ.1).le
    rw [hEq, le_div_iff₀ (sub_pos.mpr hgt)] at hle
    linarith

/-! ### Definition of `W_asym` and closed-form functionals -/

/-- The `3 × 2 × 2` rational broadcast channel `W_asym` of Section V (`δ = 1/5`, `α = 1/4`). -/
noncomputable def W_asym : BroadcastChannel (Fin 3) Bool Bool where
  trans x y :=
    let w1 : ℝ := match x, y.1 with
      | 0, false => 4 / 5
      | 0, true => 1 / 5
      | _, false => 1 / 5
      | _, true => 4 / 5
    let w2 : ℝ := match x, y.2 with
      | 0, false => 1 / 4
      | 0, true => 3 / 4
      | 1, false => 1
      | 1, true => 0
      | 2, false => 0
      | 2, true => 1
    w1 * w2
  nonneg x y := by fin_cases x <;> cases y.1 <;> cases y.2 <;> norm_num
  sum_one x := by fin_cases x <;> simp [Fintype.sum_prod_type] <;> norm_num

/-- `φ_L(t) := h₂(t/4) - h₂(t) - t h₂(1/4)` on `[0, 1]`. -/
noncomputable def phiL (t : ℝ) : ℝ := edgePhi (1 / 4) (binaryEntropy (1 / 4)) t

/-- `φ_R(t) := h₂(3t/4) - h₂(t) - t h₂(1/4)` on `[0, 1]`. -/
noncomputable def phiR (t : ℝ) : ℝ := edgePhi (3 / 4) (binaryEntropy (1 / 4)) t

/-- Closed-form `I_{Y₁}(q₀) = h₂((1 + 3 q₀)/5) - h₂(1/5)` for `W_asym`. -/
noncomputable def asymIY1 (q0 : ℝ) : ℝ :=
  binaryEntropy ((1 + 3 * q0) / 5) - binaryEntropy (1 / 5)

/-- Closed-form `I_{Y₂}(q₀, q₁) = h₂(q₀/4 + q₁) - q₀ h₂(1/4)` for `W_asym`. -/
noncomputable def asymIY2 (q0 q1 : ℝ) : ℝ :=
  binaryEntropy (q0 / 4 + q1) - q0 * binaryEntropy (1 / 4)

/-- Closed-form `f_{2K}(q₀, q₁) = h₂(q₀/4 + q₁) - h₂(q₀) - q₀ h₂(1/4)` for `W_asym`. -/
noncomputable def asymF2K (q0 q1 : ℝ) : ℝ :=
  binaryEntropy (q0 / 4 + q1) - binaryEntropy q0 - q0 * binaryEntropy (1 / 4)

/-- Closed-form `f_{12}(q₀, q₁) = asymIY2 q0 q1 - asymIY1 q0`. -/
noncomputable def asymF12 (q0 q1 : ℝ) : ℝ :=
  asymIY2 q0 q1 - asymIY1 q0

/-- **Lemma 2(a) (`lem:reduction`)**: Strict convexity of `φ_L, φ_R` on `[0, 1]` and the
edge-tangent affine minorant criterion `ℓ(q) ≤ f_{2K}(q)` on `Δ₂`. -/
theorem asym_edge_convexity :
    StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) phiL ∧
    StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) phiR ∧
    ∀ (c0 c1 c2 a b : ℝ), 0 < a → a < 1 → 0 < b → b < 1 →
      c0 ≤ min (phiL b + (1 - b) * edgePhiDeriv (1 / 4) (binaryEntropy (1 / 4)) b)
               (phiR a + (1 - a) * edgePhiDeriv (3 / 4) (binaryEntropy (1 / 4)) a) →
      c1 ≤ phiR a - a * edgePhiDeriv (3 / 4) (binaryEntropy (1 / 4)) a →
      c2 ≤ phiL b - b * edgePhiDeriv (1 / 4) (binaryEntropy (1 / 4)) b →
      ∀ (q0 q1 q2 : ℝ), 0 ≤ q0 → 0 ≤ q1 → 0 ≤ q2 → q0 + q1 + q2 = 1 →
        c0 * q0 + c1 * q1 + c2 * q2 ≤ asymF2K q0 q1 := by
  refine ⟨strictConvexOn_edgePhi (by norm_num) (by norm_num),
    strictConvexOn_edgePhi (by norm_num) (by norm_num), ?_⟩
  intro c0 c1 c2 a b ha0 ha1 hb0 hb1 hc0 hc1 hc2 q0 q1 q2 hq0 hq1 hq2 hsum
  have hq0_le : q0 ≤ 1 := by linarith
  have hL : c0 * q0 + c2 * (1 - q0) ≤ phiL q0 := by
    have h1 := edgePhi_tangent_le (r := 1 / 4) (c := binaryEntropy (1 / 4))
      (by norm_num) (by norm_num) hb0 hb1 hq0 hq0_le
    have hc0L : c0 ≤ phiL b + (1 - b) * edgePhiDeriv (1 / 4) (binaryEntropy (1 / 4)) b :=
      le_trans hc0 (min_le_left _ _)
    have hlin : c0 * q0 + c2 * (1 - q0) ≤
        phiL b + (q0 - b) * edgePhiDeriv (1 / 4) (binaryEntropy (1 / 4)) b := by
      have h1' : c0 * q0 ≤ (phiL b + (1 - b) * edgePhiDeriv (1 / 4) (binaryEntropy (1 / 4)) b) * q0 :=
        mul_le_mul_of_nonneg_right hc0L hq0
      have h2' : c2 * (1 - q0) ≤ (phiL b - b * edgePhiDeriv (1 / 4) (binaryEntropy (1 / 4)) b) * (1 - q0) :=
        mul_le_mul_of_nonneg_right hc2 (by linarith)
      linarith
    exact hlin.trans h1
  have hR : c0 * q0 + c1 * (1 - q0) ≤ phiR q0 := by
    have h1 := edgePhi_tangent_le (r := 3 / 4) (c := binaryEntropy (1 / 4))
      (by norm_num) (by norm_num) ha0 ha1 hq0 hq0_le
    have hc0R : c0 ≤ phiR a + (1 - a) * edgePhiDeriv (3 / 4) (binaryEntropy (1 / 4)) a :=
      le_trans hc0 (min_le_right _ _)
    have hlin : c0 * q0 + c1 * (1 - q0) ≤
        phiR a + (q0 - a) * edgePhiDeriv (3 / 4) (binaryEntropy (1 / 4)) a := by
      have h1' : c0 * q0 ≤ (phiR a + (1 - a) * edgePhiDeriv (3 / 4) (binaryEntropy (1 / 4)) a) * q0 :=
        mul_le_mul_of_nonneg_right hc0R hq0
      have h2' : c1 * (1 - q0) ≤ (phiR a - a * edgePhiDeriv (3 / 4) (binaryEntropy (1 / 4)) a) * (1 - q0) :=
        mul_le_mul_of_nonneg_right hc1 (by linarith)
      linarith
    exact hlin.trans h1
  -- Interpolate along the horizontal slice q₁ ∈ [0, 1 - q₀] using concavity of h₂
  rcases eq_or_lt_of_le (show 0 ≤ 1 - q0 by linarith) with h1q0 | h1q0_pos
  · -- q0 = 1, so q1 = q2 = 0
    have hq0_eq : q0 = 1 := by linarith
    have hq1_eq : q1 = 0 := by linarith
    have hq2_eq : q2 = 0 := by linarith
    subst hq0_eq; subst hq1_eq; subst hq2_eq
    simpa [phiL, edgePhi, asymF2K] using hL
  · let s := q1 / (1 - q0)
    have hs0 : 0 ≤ s := div_nonneg hq1 h1q0_pos.le
    have hs1 : s ≤ 1 := (div_le_one h1q0_pos).2 (by linarith)
    have h1s : 0 ≤ 1 - s := by linarith
    have hq1_eq : q1 = s * (1 - q0) := by dsimp only [s]; field_simp [h1q0_pos.ne']
    have hq2_eq : q2 = (1 - s) * (1 - q0) := by
      have : q2 = (1 - q0) - q1 := by linarith
      rw [this, hq1_eq]; ring
    have hconv_h2 := concaveOn_binaryEntropy.2
      (show q0 / 4 ∈ Set.Icc (0 : ℝ) 1 by constructor <;> linarith)
      (show 1 - 3 * q0 / 4 ∈ Set.Icc (0 : ℝ) 1 by constructor <;> linarith)
      h1s hs0 (by ring)
    have harg : (1 - s) * (q0 / 4) + s * (1 - 3 * q0 / 4) = q0 / 4 + q1 := by
      rw [hq1_eq]; ring
    simp only [smul_eq_mul, harg] at hconv_h2
    have hsym : binaryEntropy (1 - 3 * q0 / 4) = binaryEntropy (3 / 4 * q0) := by
      rw [binaryEntropy_symm]; ring_nf
    rw [hsym] at hconv_h2
    have hcomb : c0 * q0 + c1 * q1 + c2 * q2 =
        (1 - s) * (c0 * q0 + c2 * (1 - q0)) + s * (c0 * q0 + c1 * (1 - q0)) := by
      rw [hq1_eq, hq2_eq]; ring
    rw [hcomb]
    have hle1 : (1 - s) * (c0 * q0 + c2 * (1 - q0)) + s * (c0 * q0 + c1 * (1 - q0)) ≤
        (1 - s) * phiL q0 + s * phiR q0 :=
      add_le_add (mul_le_mul_of_nonneg_left hL h1s) (mul_le_mul_of_nonneg_left hR hs0)
    have hphi_eq : (1 - s) * phiL q0 + s * phiR q0 =
        (1 - s) * binaryEntropy (1 / 4 * q0) + s * binaryEntropy (3 / 4 * q0) -
          binaryEntropy q0 - q0 * binaryEntropy (1 / 4) := by
      unfold phiL phiR edgePhi; ring
    have harg1 : (1 / 4 : ℝ) * q0 = q0 / 4 := by ring
    rw [harg1] at hphi_eq
    unfold asymF2K
    linarith [hconv_h2]

/-! ### Lemma 2(b): 1-D `C¹` strict convexity of `M_{ℓ,L}(q₀)` -/

/-- Helper `ψ(y) = (1 - 4/5) h₂(y) + γ y = (1/5) h₂(y) + γ y`. -/
noncomputable def psiInner (γ y : ℝ) : ℝ :=
  (1 / 5 : ℝ) * binaryEntropy y + γ * y

/-- Unique unconstrained maximizer `y*(γ) = (1 + 2^{-5 γ})⁻¹ ∈ (0, 1)` of `ψ`. -/
noncomputable def yStar (γ : ℝ) : ℝ :=
  (1 + (2 : ℝ) ^ (-5 * γ))⁻¹

lemma yStar_pos (γ : ℝ) : 0 < yStar γ := by
  unfold yStar; positivity

lemma yStar_lt_one (γ : ℝ) : yStar γ < 1 := by
  unfold yStar
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-5 * γ) := by positivity
  exact inv_lt_one_of_one_lt₀ (by linarith)

lemma psiInner_deriv_yStar (γ : ℝ) :
    (1 / 5 : ℝ) * (Real.log ((1 - yStar γ) / yStar γ) / Real.log 2) + γ = 0 := by
  have hy0 : 0 < yStar γ := yStar_pos γ
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-5 * γ) := by positivity
  have hratio : (1 - yStar γ) / yStar γ = (2 : ℝ) ^ (-5 * γ) := by
    unfold yStar
    have hden : 1 + (2 : ℝ) ^ (-5 * γ) ≠ 0 := by positivity
    field_simp [hden]
    ring
  rw [hratio, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hlog2]
  ring

/-- Clamped maximizer `y_clamp(q₀) = max (q₀/4) (min (1 - 3 q₀/4) (yStar γ))`. -/
noncomputable def yClamp (γ q0 : ℝ) : ℝ :=
  max (q0 / 4) (min (1 - 3 * q0 / 4) (yStar γ))

lemma yClamp_mem_Icc (γ q0 : ℝ) (hq0 : 0 ≤ q0) (hq1 : q0 ≤ 1) :
    yClamp γ q0 ∈ Set.Icc (q0 / 4) (1 - 3 * q0 / 4) := by
  unfold yClamp
  have hlo : q0 / 4 ≤ 1 - 3 * q0 / 4 := by linarith
  exact ⟨le_max_left _ _, max_le hlo (min_le_left _ _)⟩

lemma psiInner_le_yClamp (γ q0 y : ℝ) (hq0 : 0 ≤ q0) (hq1 : q0 ≤ 1)
    (hy0 : q0 / 4 ≤ y) (hy1 : y ≤ 1 - 3 * q0 / 4) :
    psiInner γ y ≤ psiInner γ (yClamp γ q0) := by
  -- Concavity of psiInner on [0, 1] with unique max at yStar γ
  have hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (psiInner γ) := by
    refine ⟨convex_Icc 0 1, fun x hx y' hy' a b ha hb hab => ?_⟩
    have hb2 := concaveOn_binaryEntropy.2 hx hy' ha hb hab
    simp only [psiInner, smul_eq_mul] at hb2 ⊢
    nlinarith
  have hd_psi : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (psiInner γ) ((1 / 5 : ℝ) * (Real.log ((1 - u) / u) / Real.log 2) + γ) u := by
    intro u hu
    exact ((hasDerivAt_binaryEntropy hu.1 hu.2).const_mul (1 / 5)).add
      (by simpa using (hasDerivAt_id u).const_mul γ)
  have hcont : ContinuousOn (psiInner γ) (Set.Icc 0 1) :=
    ((continuous_const.mul continuous_binaryEntropy).add (continuous_const.mul continuous_id)).continuousOn
  have hyStar_mem : yStar γ ∈ Set.Ioo (0 : ℝ) 1 := ⟨yStar_pos γ, yStar_lt_one γ⟩
  -- Monotone on [0, yStar] and antitone on [yStar, 1]
  have hmono_left : MonotoneOn (psiInner γ) (Set.Icc 0 (yStar γ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (yStar γ))
      (hcont.mono (Set.Icc_subset_Icc_right (yStar_lt_one γ).le))
      (fun u hu => by
        rw [interior_Icc] at hu
        exact (hd_psi u ⟨hu.1, lt_trans hu.2 (yStar_lt_one γ)⟩).differentiableAt.differentiableWithinAt)
      (fun u hu => ?_)
    rw [interior_Icc] at hu
    rw [(hd_psi u ⟨hu.1, lt_trans hu.2 (yStar_lt_one γ)⟩).deriv]
    have h0 := psiInner_deriv_yStar γ
    have hrat : (1 - yStar γ) / yStar γ ≤ (1 - u) / u := by
      rw [div_le_div_iff₀ (yStar_pos γ) hu.1]; nlinarith [hu.2]
    have hlog : Real.log ((1 - yStar γ) / yStar γ) ≤ Real.log ((1 - u) / u) :=
      Real.log_le_log (div_pos (sub_pos.mpr (yStar_lt_one γ)) (yStar_pos γ)) hrat
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hdiv : Real.log ((1 - yStar γ) / yStar γ) / Real.log 2 ≤
        Real.log ((1 - u) / u) / Real.log 2 := div_le_div_of_nonneg_right hlog hlog2.le
    linarith
  have hanti_right : AntitoneOn (psiInner γ) (Set.Icc (yStar γ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc (yStar γ) 1)
      (hcont.mono (Set.Icc_subset_Icc_left (yStar_pos γ).le))
      (fun u hu => by
        rw [interior_Icc] at hu
        exact (hd_psi u ⟨lt_trans (yStar_pos γ) hu.1, hu.2⟩).differentiableAt.differentiableWithinAt)
      (fun u hu => ?_)
    rw [interior_Icc] at hu
    have hu0 : 0 < u := lt_trans (yStar_pos γ) hu.1
    rw [(hd_psi u ⟨hu0, hu.2⟩).deriv]
    have h0 := psiInner_deriv_yStar γ
    have hrat : (1 - u) / u ≤ (1 - yStar γ) / yStar γ := by
      rw [div_le_div_iff₀ hu0 (yStar_pos γ)]; nlinarith [hu.1]
    have hlog : Real.log ((1 - u) / u) ≤ Real.log ((1 - yStar γ) / yStar γ) :=
      Real.log_le_log (div_pos (sub_pos.mpr hu.2) hu0) hrat
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hdiv : Real.log ((1 - u) / u) / Real.log 2 ≤
        Real.log ((1 - yStar γ) / yStar γ) / Real.log 2 := div_le_div_of_nonneg_right hlog hlog2.le
    linarith
  have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  unfold yClamp
  by_cases h1 : yStar γ < q0 / 4
  · have hmin : min (1 - 3 * q0 / 4) (yStar γ) = yStar γ := min_eq_right (by linarith)
    rw [hmin, max_eq_left h1.le]
    exact hanti_right ⟨h1.le, by linarith⟩ ⟨by linarith, hy_mem.2⟩ hy0
  · push Not at h1
    by_cases h2 : 1 - 3 * q0 / 4 < yStar γ
    · rw [min_eq_left h2.le, max_eq_right (by linarith)]
      exact hmono_left ⟨hy_mem.1, by linarith⟩ ⟨by linarith, h2.le⟩ hy1
    · push Not at h2
      rw [min_eq_right h2, max_eq_right h1]
      rcases le_total y (yStar γ) with hle | hge
      · exact hmono_left ⟨hy_mem.1, hle⟩ ⟨(yStar_pos γ).le, le_rfl⟩ hle
      · exact hanti_right ⟨le_rfl, (yStar_lt_one γ).le⟩ ⟨hge, hy_mem.2⟩ hge

/-- Exact `q₁`-maximized residual `M_{ℓ,L}(q₀)` at `λ = 4/5` (equation \eqref{eq:M_expanded}). -/
noncomputable def asymM (c0 c1 c2 L0 L1 L2 q0 : ℝ) : ℝ :=
  let γ := (c2 + L2) - (c1 + L1)
  psiInner γ (yClamp γ q0) + (4 / 5 : ℝ) * asymIY1 q0 - binaryEntropy q0 -
    γ * (q0 / 4) - (1 / 5 : ℝ) * q0 * binaryEntropy (1 / 4) -
    (c0 + L0) * q0 - (c2 + L2) * (1 - q0)

lemma asymM_ge_slice (c0 c1 c2 L0 L1 L2 q0 q1 q2 : ℝ)
    (hq0 : 0 ≤ q0) (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hsum : q0 + q1 + q2 = 1) :
    asymF2K q0 q1 - (c0 * q0 + c1 * q1 + c2 * q2) - (4 / 5 : ℝ) * asymF12 q0 q1 -
      (L0 * q0 + L1 * q1 + L2 * q2) ≤ asymM c0 c1 c2 L0 L1 L2 q0 := by
  have hq0_le : q0 ≤ 1 := by linarith
  let y := q0 / 4 + q1
  have hy0 : q0 / 4 ≤ y := by dsimp only [y]; linarith
  have hy1 : y ≤ 1 - 3 * q0 / 4 := by dsimp only [y]; linarith
  let γ := (c2 + L2) - (c1 + L1)
  have hpsi := psiInner_le_yClamp γ q0 y hq0 hq0_le hy0 hy1
  have hq2_eq : q2 = 1 - q0 - q1 := by linarith
  have heq : asymF2K q0 q1 - (c0 * q0 + c1 * q1 + c2 * q2) - (4 / 5 : ℝ) * asymF12 q0 q1 -
      (L0 * q0 + L1 * q1 + L2 * q2) =
      psiInner γ y + (4 / 5 : ℝ) * asymIY1 q0 - binaryEntropy q0 -
        γ * (q0 / 4) - (1 / 5 : ℝ) * q0 * binaryEntropy (1 / 4) -
        (c0 + L0) * q0 - (c2 + L2) * (1 - q0) := by
    unfold asymF2K asymF12 asymIY2 psiInner
    rw [hq2_eq]
    dsimp only [y, γ]
    ring
  rw [heq]
  unfold asymM
  dsimp only [γ]
  linarith

/-! ### Strict convexity of `asymM` on `[0, 1]` via `M''(q₀) ln 2 ≥ 7/5 > 0` -/

/-- Derivative of `q₀ ↦ psiInner γ (yClamp γ q₀)` on `(0, 1)`. -/
noncomputable def psiMaxDeriv (γ q0 : ℝ) : ℝ :=
  if yStar γ < q0 / 4 then
    (1 / 4 : ℝ) * ((1 / 5 : ℝ) * (Real.log ((1 - q0 / 4) / (q0 / 4)) / Real.log 2) + γ)
  else if 1 - 3 * q0 / 4 < yStar γ then
    -(3 / 4 : ℝ) * ((1 / 5 : ℝ) * (Real.log ((3 * q0 / 4) / (1 - 3 * q0 / 4)) / Real.log 2) + γ)
  else 0

/-- Derivative of `asymM` on `(0, 1)`. -/
noncomputable def asymMDeriv (c0 c1 c2 L0 L1 L2 q0 : ℝ) : ℝ :=
  let γ := (c2 + L2) - (c1 + L1)
  psiMaxDeriv γ q0 +
    (4 / 5 : ℝ) * ((3 / 5 : ℝ) * (Real.log ((4 - 3 * q0) / (1 + 3 * q0)) / Real.log 2)) -
    Real.log ((1 - q0) / q0) / Real.log 2 -
    γ / 4 - (1 / 5 : ℝ) * binaryEntropy (1 / 4) - (c0 + L0) + (c2 + L2)

set_option maxHeartbeats 400000 in
lemma hasDerivAt_psiMax {γ q0 : ℝ} (h0 : 0 < q0) (h1 : q0 < 1) :
    HasDerivAt (fun t => psiInner γ (yClamp γ t)) (psiMaxDeriv γ q0) q0 := by
  have hy0 : 0 < yStar γ := yStar_pos γ
  have hy1 : yStar γ < 1 := yStar_lt_one γ
  by_cases hlt1 : yStar γ < q0 / 4
  · -- Lower clamp regime (open neighborhood)
    have heq : (fun t => psiInner γ (yClamp γ t)) =ᶠ[𝓝 q0] fun t => psiInner γ (t / 4) := by
      have hopen : IsOpen { t : ℝ | yStar γ < t / 4 ∧ t < 1 } :=
        (isOpen_lt continuous_const (continuous_id.div_const 4)).inter
          (isOpen_lt continuous_id continuous_const)
      filter_upwards [hopen.mem_nhds ⟨hlt1, h1⟩] with t ⟨ht1, ht2⟩
      unfold yClamp
      have hmin : min (1 - 3 * t / 4) (yStar γ) = yStar γ := min_eq_right (by linarith)
      rw [hmin, max_eq_left ht1.le]
    refine HasDerivAt.congr_of_eventuallyEq ?_ heq
    unfold psiMaxDeriv
    rw [if_pos hlt1]
    have hdiv : HasDerivAt (fun t : ℝ => t / 4) (1 / 4) q0 :=
      (hasDerivAt_id q0).div_const (4 : ℝ)
    have hpsi : HasDerivAt (psiInner γ)
        ((1 / 5 : ℝ) * (Real.log ((1 - q0 / 4) / (q0 / 4)) / Real.log 2) + γ) (q0 / 4) :=
      ((hasDerivAt_binaryEntropy (by linarith) (by linarith)).const_mul (1 / 5)).add
        (((hasDerivAt_id (q0 / 4)).const_mul γ).congr_deriv (by ring))
    refine (hpsi.comp q0 hdiv).congr_deriv ?_; ring
  · push Not at hlt1
    by_cases hlt2 : 1 - 3 * q0 / 4 < yStar γ
    · -- Upper clamp regime (open neighborhood)
      have heq : (fun t => psiInner γ (yClamp γ t)) =ᶠ[𝓝 q0] fun t => psiInner γ (1 - 3 * t / 4) := by
        have hopen : IsOpen { t : ℝ | 1 - 3 * t / 4 < yStar γ ∧ t < 1 } :=
          (isOpen_lt (continuous_const.sub ((continuous_const.mul continuous_id).div_const 4))
            continuous_const).inter (isOpen_lt continuous_id continuous_const)
        filter_upwards [hopen.mem_nhds ⟨hlt2, h1⟩] with t ⟨ht1, ht2⟩
        unfold yClamp
        rw [min_eq_left ht1.le, max_eq_right (by linarith)]
      refine HasDerivAt.congr_of_eventuallyEq ?_ heq
      unfold psiMaxDeriv
      rw [if_neg (not_lt.mpr hlt1), if_pos hlt2]
      have haff : HasDerivAt (fun t : ℝ => 1 - 3 * t / 4) (-(3 / 4)) q0 := by
        have h1' : HasDerivAt (fun t : ℝ => 3 * t / 4) (3 / 4) q0 :=
          (((hasDerivAt_id q0).const_mul (3 : ℝ)).div_const (4 : ℝ)).congr_deriv (by ring)
        exact ((hasDerivAt_const q0 (1 : ℝ)).sub h1').congr_deriv (by ring)
      have hpsi : HasDerivAt (psiInner γ)
          ((1 / 5 : ℝ) * (Real.log ((1 - (1 - 3 * q0 / 4)) / (1 - 3 * q0 / 4)) / Real.log 2) + γ)
          (1 - 3 * q0 / 4) :=
        ((hasDerivAt_binaryEntropy (by linarith) (by linarith)).const_mul (1 / 5)).add
          (((hasDerivAt_id (1 - 3 * q0 / 4)).const_mul γ).congr_deriv (by ring))
      have hsub : 1 - (1 - 3 * q0 / 4) = 3 * q0 / 4 := by ring
      refine (hpsi.comp q0 haff).congr_deriv ?_
      rw [hsub]; ring
    · push Not at hlt2
      unfold psiMaxDeriv
      rw [if_neg (not_lt.mpr hlt1), if_neg (not_lt.mpr hlt2)]
      have hval : yClamp γ q0 = yStar γ := by
        unfold yClamp; rw [min_eq_right hlt2, max_eq_right hlt1]
      rcases eq_or_lt_of_le hlt1 with heq1 | hstrict1
      · -- Transition point q0 / 4 = yStar γ
        have hd_lo : HasDerivAt (fun t => psiInner γ (t / 4)) 0 q0 := by
          have hdiv : HasDerivAt (fun t : ℝ => t / 4) (1 / 4) q0 := (hasDerivAt_id q0).div_const (4 : ℝ)
          have hpsi_at : HasDerivAt (psiInner γ) 0 (q0 / 4) := by
            have hd := ((hasDerivAt_binaryEntropy (by linarith) (by linarith) :
              HasDerivAt binaryEntropy _ (q0 / 4)).const_mul (1 / 5)).add
              (((hasDerivAt_id (q0 / 4)).const_mul γ).congr_deriv (by ring))
            refine hd.congr_deriv ?_; rw [heq1]; exact psiInner_deriv_yStar γ
          refine (hpsi_at.comp q0 hdiv).congr_deriv ?_; ring
        have hstrict2 : yStar γ < 1 - 3 * q0 / 4 := by linarith
        have hopen : IsOpen { t : ℝ | yStar γ < 1 - 3 * t / 4 } :=
          isOpen_lt continuous_const
            (continuous_const.sub ((continuous_const.mul continuous_id).div_const 4))
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have hlo_slope := hasDerivAt_iff_tendsto_slope_zero.mp hd_lo
        rw [Metric.tendsto_nhds] at hlo_slope ⊢
        intro ε hε
        have h_ev : ∀ᶠ y in 𝓝 q0, yStar γ < 1 - 3 * y / 4 := hopen.mem_nhds hstrict2
        have hs2_ev : ∀ᶠ s in 𝓝[≠] (0 : ℝ), yStar γ < 1 - 3 * (q0 + s) / 4 :=
          eventually_nhdsWithin_of_eventually_nhds
            (((continuous_const.add continuous_id).continuousAt (x := (0 : ℝ))).eventually
              (by simpa [add_zero] using h_ev))
        filter_upwards [hlo_slope ε hε, hs2_ev] with s hs1 hs2
        have hmin : min (1 - 3 * (q0 + s) / 4) (yStar γ) = yStar γ := min_eq_right hs2.le
        have hclamp : yClamp γ (q0 + s) = max ((q0 + s) / 4) (yStar γ) := by
          unfold yClamp; rw [hmin]
        rw [hval, hclamp]
        by_cases hle : (q0 + s) / 4 ≤ yStar γ
        · rw [max_eq_right hle, sub_self, smul_zero, dist_self]; exact hε
        · push Not at hle
          rw [max_eq_left hle.le, ← heq1]
          exact hs1
      · rcases eq_or_lt_of_le hlt2 with heq2 | hstrict2
        · -- Transition point 1 - 3 q0 / 4 = yStar γ
          have hd_hi : HasDerivAt (fun t => psiInner γ (1 - 3 * t / 4)) 0 q0 := by
            have haff : HasDerivAt (fun t : ℝ => 1 - 3 * t / 4) (-(3 / 4)) q0 := by
              have h1' : HasDerivAt (fun t : ℝ => 3 * t / 4) (3 / 4) q0 :=
                (((hasDerivAt_id q0).const_mul (3 : ℝ)).div_const (4 : ℝ)).congr_deriv (by ring)
              exact ((hasDerivAt_const q0 (1 : ℝ)).sub h1').congr_deriv (by ring)
            have hpsi_at : HasDerivAt (psiInner γ) 0 (1 - 3 * q0 / 4) := by
              have hd := ((hasDerivAt_binaryEntropy (by linarith) (by linarith) :
                HasDerivAt binaryEntropy _ (1 - 3 * q0 / 4)).const_mul (1 / 5)).add
                (((hasDerivAt_id (1 - 3 * q0 / 4)).const_mul γ).congr_deriv (by ring))
              refine hd.congr_deriv ?_; rw [← heq2]; exact psiInner_deriv_yStar γ
            refine (hpsi_at.comp q0 haff).congr_deriv ?_; ring
          have hopen : IsOpen { t : ℝ | t / 4 < yStar γ ∧ t < 1 } :=
            (isOpen_lt (continuous_id.div_const 4) continuous_const).inter
              (isOpen_lt continuous_id continuous_const)
          rw [hasDerivAt_iff_tendsto_slope_zero]
          have hhi_slope := hasDerivAt_iff_tendsto_slope_zero.mp hd_hi
          rw [Metric.tendsto_nhds] at hhi_slope ⊢
          intro ε hε
          have h_ev : ∀ᶠ y in 𝓝 (q0 + (0 : ℝ)), y / 4 < yStar γ ∧ y < 1 := by
            rw [add_zero]; exact hopen.mem_nhds ⟨hstrict1, h1⟩
          have hs2_ev : ∀ᶠ s in 𝓝[≠] (0 : ℝ), (q0 + s) / 4 < yStar γ ∧ q0 + s < 1 :=
            eventually_nhdsWithin_of_eventually_nhds
              (((continuous_const.add continuous_id).continuousAt (x := (0 : ℝ))).eventually h_ev)
          filter_upwards [hhi_slope ε hε, hs2_ev] with s hs1 hs2
          rw [hval]
          unfold yClamp
          by_cases hle : yStar γ ≤ 1 - 3 * (q0 + s) / 4
          · rw [min_eq_right hle, max_eq_right hs2.1.le, sub_self, smul_zero, dist_self]; exact hε
          · push Not at hle
            rw [min_eq_left hle.le, max_eq_right (by linarith [hs2.2])]
            have hval2 : 1 - 3 * q0 / 4 = yStar γ := heq2.symm
            simpa [hval2] using hs1
        · -- Strictly interior: constant in a neighborhood of q0
          have hopen : IsOpen { t : ℝ | t / 4 < yStar γ ∧ yStar γ < 1 - 3 * t / 4 } :=
            (isOpen_lt (continuous_id.div_const 4) continuous_const).inter
              (isOpen_lt continuous_const
                (continuous_const.sub ((continuous_const.mul continuous_id).div_const 4)))
          have heq : (fun t => psiInner γ (yClamp γ t)) =ᶠ[𝓝 q0] fun _ => psiInner γ (yStar γ) := by
            filter_upwards [hopen.mem_nhds ⟨hstrict1, hstrict2⟩] with t ⟨ht1, ht2⟩
            unfold yClamp; rw [min_eq_right ht2.le, max_eq_right ht1.le]
          exact (hasDerivAt_const q0 (psiInner γ (yStar γ))).congr_of_eventuallyEq heq

lemma hasDerivAt_asymM (c0 c1 c2 L0 L1 L2 : ℝ) {q0 : ℝ} (h0 : 0 < q0) (h1 : q0 < 1) :
    HasDerivAt (asymM c0 c1 c2 L0 L1 L2) (asymMDeriv c0 c1 c2 L0 L1 L2 q0) q0 := by
  let γ := (c2 + L2) - (c1 + L1)
  have hd_psi := hasDerivAt_psiMax (γ := γ) h0 h1
  have hd_iy1 : HasDerivAt asymIY1
      ((3 / 5 : ℝ) * (Real.log ((4 - 3 * q0) / (1 + 3 * q0)) / Real.log 2)) q0 := by
    unfold asymIY1
    have haff : HasDerivAt (fun t : ℝ => (1 + 3 * t) / 5) (3 / 5) q0 := by
      have := ((hasDerivAt_const q0 (1 : ℝ)).add ((hasDerivAt_id q0).const_mul 3)).div_const (5 : ℝ)
      simpa using this
    have hcomp := (hasDerivAt_binaryEntropy (by linarith) (by linarith)).comp q0 haff
    have hsub := hcomp.sub (hasDerivAt_const q0 (binaryEntropy (1 / 5)))
    have hrat : (1 - (1 + 3 * q0) / 5) / ((1 + 3 * q0) / 5) = (4 - 3 * q0) / (1 + 3 * q0) := by
      field_simp; ring
    exact hsub.congr_deriv (by rw [hrat]; ring)
  have hd_h2 := hasDerivAt_binaryEntropy h0 h1
  have hd_lin : HasDerivAt (fun t : ℝ =>
      γ * (t / 4) + (1 / 5 : ℝ) * t * binaryEntropy (1 / 4) +
      (c0 + L0) * t + (c2 + L2) * (1 - t))
      (γ / 4 + (1 / 5 : ℝ) * binaryEntropy (1 / 4) + (c0 + L0) - (c2 + L2)) q0 := by
    have h1' : HasDerivAt (fun t : ℝ => γ * (t / 4)) (γ / 4) q0 :=
      (((hasDerivAt_id q0).div_const 4).const_mul γ).congr_deriv (by ring)
    have h2' : HasDerivAt (fun t : ℝ => (1 / 5 : ℝ) * t * binaryEntropy (1 / 4))
        ((1 / 5 : ℝ) * binaryEntropy (1 / 4)) q0 :=
      (((hasDerivAt_id q0).const_mul (1 / 5 : ℝ)).mul_const (binaryEntropy (1 / 4))).congr_deriv (by ring)
    have h3' : HasDerivAt (fun t : ℝ => (c0 + L0) * t) (c0 + L0) q0 :=
      ((hasDerivAt_id q0).const_mul (c0 + L0)).congr_deriv (by ring)
    have h4' : HasDerivAt (fun t : ℝ => (c2 + L2) * (1 - t)) (-(c2 + L2)) q0 := by
      have hs : HasDerivAt (fun t : ℝ => 1 - t) (-1) q0 :=
        ((hasDerivAt_const q0 (1 : ℝ)).sub (hasDerivAt_id q0)).congr_deriv (by ring)
      exact (hs.const_mul (c2 + L2)).congr_deriv (by ring)
    exact (((h1'.add h2').add h3').add h4').congr_deriv (by ring)
  have htot := ((hd_psi.add (hd_iy1.const_mul (4 / 5 : ℝ))).sub hd_h2).sub hd_lin
  have hfun : asymM c0 c1 c2 L0 L1 L2 = fun t =>
      psiInner γ (yClamp γ t) + (4 / 5 : ℝ) * asymIY1 t - binaryEntropy t -
      (γ * (t / 4) + (1 / 5 : ℝ) * t * binaryEntropy (1 / 4) +
        (c0 + L0) * t + (c2 + L2) * (1 - t)) := by
    funext t; unfold asymM; dsimp only [γ]; ring
  rw [hfun]
  convert htot using 1
  unfold asymMDeriv; dsimp only [γ]; ring

lemma continuousOn_asymM (c0 c1 c2 L0 L1 L2 : ℝ) :
    ContinuousOn (asymM c0 c1 c2 L0 L1 L2) (Set.Icc 0 1) := by
  let γ := (c2 + L2) - (c1 + L1)
  have hclamp : Continuous (yClamp γ) :=
    (continuous_id.div_const 4).max
      ((continuous_const.sub ((continuous_const.mul continuous_id).div_const 4)).min continuous_const)
  have hpsi : Continuous (fun t => psiInner γ (yClamp γ t)) :=
    ((continuous_const.mul continuous_binaryEntropy).add (continuous_const.mul continuous_id)).comp hclamp
  have hiy1 : Continuous asymIY1 :=
    (continuous_binaryEntropy.comp ((continuous_const.add (continuous_const.mul continuous_id)).div_const 5)).sub
      continuous_const
  have htot : Continuous (asymM c0 c1 c2 L0 L1 L2) := by
    unfold asymM
    dsimp only
    exact (((((hpsi.add (continuous_const.mul hiy1)).sub continuous_binaryEntropy).sub
      (continuous_const.mul (continuous_id.div_const 4))).sub
      ((continuous_const.mul continuous_id).mul continuous_const)).sub
      (continuous_const.mul continuous_id)).sub
      (continuous_const.mul (continuous_const.sub continuous_id))
  exact htot.continuousOn

lemma continuousOn_psiMaxDeriv (γ : ℝ) :
    ContinuousOn (psiMaxDeriv γ) (Set.Ioo 0 1) := by
  intro q0 ⟨h0, h1⟩
  have hy0 := yStar_pos γ
  have hy1 := yStar_lt_one γ
  let f1 : ℝ → ℝ := fun t => (1 / 4 : ℝ) * ((1 / 5 : ℝ) * (Real.log ((1 - t / 4) / (t / 4)) / Real.log 2) + γ)
  let f2 : ℝ → ℝ := fun t => -(3 / 4 : ℝ) * ((1 / 5 : ℝ) * (Real.log ((3 * t / 4) / (1 - 3 * t / 4)) / Real.log 2) + γ)
  have hf1_cont : ContinuousAt f1 q0 := by
    have hne1 : (1 - q0 / 4) / (q0 / 4) ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
    have hdiv : ContinuousAt (fun t : ℝ => (1 - t / 4) / (t / 4)) q0 :=
      (continuousAt_const.sub (continuousAt_id.div_const 4)).div (continuousAt_id.div_const 4)
        (show q0 / 4 ≠ 0 by linarith)
    exact continuousAt_const.mul ((continuousAt_const.mul ((hdiv.log hne1).div_const _)).add continuousAt_const)
  have hf2_cont : ContinuousAt f2 q0 := by
    have hne2 : (3 * q0 / 4) / (1 - 3 * q0 / 4) ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
    have hdiv : ContinuousAt (fun t : ℝ => (3 * t / 4) / (1 - 3 * t / 4)) q0 :=
      ((continuousAt_const.mul continuousAt_id).div_const 4).div
        (continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).div_const 4))
        (show 1 - 3 * q0 / 4 ≠ 0 by linarith)
    exact continuousAt_const.mul ((continuousAt_const.mul ((hdiv.log hne2).div_const _)).add continuousAt_const)
  have heq_min_max : ∀ t ∈ Set.Ioo (0 : ℝ) 1, psiMaxDeriv γ t = min 0 (f1 t) + min 0 (f2 t) := by
    intro t ⟨ht0, ht1⟩
    have hf1_sign : f1 t < 0 ↔ yStar γ < t / 4 := by
      unfold f1
      have h0' := psiInner_deriv_yStar γ
      constructor
      · intro hlt
        by_contra hge; push Not at hge
        have hrat : (1 - yStar γ) / yStar γ ≤ (1 - t / 4) / (t / 4) := by
          rw [div_le_div_iff₀ hy0 (by linarith)]; nlinarith
        have hlog := Real.log_le_log (div_pos (sub_pos.mpr hy1) hy0) hrat
        have hdiv := div_le_div_of_nonneg_right hlog (Real.log_pos one_lt_two).le
        linarith
      · intro hlt
        have hrat : (1 - t / 4) / (t / 4) < (1 - yStar γ) / yStar γ := by
          rw [div_lt_div_iff₀ (by linarith) hy0]; nlinarith
        have hlog := Real.log_lt_log (div_pos (by linarith) (by linarith)) hrat
        have hdiv := div_lt_div_of_pos_right hlog (Real.log_pos one_lt_two)
        linarith
    have hf2_sign : f2 t < 0 ↔ 1 - 3 * t / 4 < yStar γ := by
      unfold f2
      have h0' := psiInner_deriv_yStar γ
      have hsub : 3 * t / 4 = 1 - (1 - 3 * t / 4) := by ring
      constructor
      · intro hlt
        by_contra hge; push Not at hge
        have hrat : (1 - (1 - 3 * t / 4)) / (1 - 3 * t / 4) ≤ (1 - yStar γ) / yStar γ := by
          rw [div_le_div_iff₀ (by linarith) hy0]; nlinarith
        rw [← hsub] at hrat
        have hlog := Real.log_le_log (div_pos (by linarith) (by linarith)) hrat
        have hdiv := div_le_div_of_nonneg_right hlog (Real.log_pos one_lt_two).le
        linarith
      · intro hlt
        have hrat : (1 - yStar γ) / yStar γ < (1 - (1 - 3 * t / 4)) / (1 - 3 * t / 4) := by
          rw [div_lt_div_iff₀ hy0 (by linarith)]; nlinarith
        rw [← hsub] at hrat
        have hlog := Real.log_lt_log (div_pos (sub_pos.mpr hy1) hy0) hrat
        have hdiv := div_lt_div_of_pos_right hlog (Real.log_pos one_lt_two)
        linarith
    unfold psiMaxDeriv
    by_cases h1' : yStar γ < t / 4
    · have hf1n : f1 t < 0 := hf1_sign.2 h1'
      have hnot2 : ¬ (1 - 3 * t / 4 < yStar γ) := by linarith
      have hf2p : 0 ≤ f2 t := not_lt.mp (fun h => hnot2 (hf2_sign.1 h))
      rw [if_pos h1', min_eq_right hf1n.le, min_eq_left hf2p, add_zero]
    · by_cases h2' : 1 - 3 * t / 4 < yStar γ
      · have hf1p : 0 ≤ f1 t := not_lt.mp (fun h => h1' (hf1_sign.1 h))
        have hf2n : f2 t < 0 := hf2_sign.2 h2'
        rw [if_neg h1', if_pos h2', min_eq_left hf1p, min_eq_right hf2n.le, zero_add]
      · have hf1p : 0 ≤ f1 t := not_lt.mp (fun h => h1' (hf1_sign.1 h))
        have hf2p : 0 ≤ f2 t := not_lt.mp (fun h => h2' (hf2_sign.1 h))
        rw [if_neg h1', if_neg h2', min_eq_left hf1p, min_eq_left hf2p, add_zero]
  have hcont_mm : ContinuousAt (fun t => min 0 (f1 t) + min 0 (f2 t)) q0 :=
    (continuousAt_const.min hf1_cont).add (continuousAt_const.min hf2_cont)
  exact (hcont_mm.congr (Filter.eventuallyEq_of_mem (Ioo_mem_nhds h0 h1) (fun t ht => (heq_min_max t ht).symm))).continuousWithinAt

lemma continuousOn_asymMDeriv (c0 c1 c2 L0 L1 L2 : ℝ) :
    ContinuousOn (asymMDeriv c0 c1 c2 L0 L1 L2) (Set.Ioo 0 1) := by
  let γ := (c2 + L2) - (c1 + L1)
  have hpsi_cont := continuousOn_psiMaxDeriv γ
  intro q0 ⟨h0, h1⟩
  have h1c : ContinuousAt (fun t : ℝ => Real.log ((4 - 3 * t) / (1 + 3 * t)) / Real.log 2) q0 := by
    have hne : (4 - 3 * q0) / (1 + 3 * q0) ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
    have hdiv : ContinuousAt (fun t : ℝ => (4 - 3 * t) / (1 + 3 * t)) q0 :=
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).div
        (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) (show 1 + 3 * q0 ≠ 0 by linarith)
    exact (hdiv.log hne).div_const _
  have h2c : ContinuousAt (fun t : ℝ => Real.log ((1 - t) / t) / Real.log 2) q0 := by
    have hne : (1 - q0) / q0 ≠ 0 := (div_pos (by linarith) h0).ne'
    have hdiv : ContinuousAt (fun t : ℝ => (1 - t) / t) q0 :=
      (continuousAt_const.sub continuousAt_id).div continuousAt_id h0.ne'
    exact (hdiv.log hne).div_const _
  have h3c := hpsi_cont q0 ⟨h0, h1⟩
  have h1c' : ContinuousWithinAt (fun t : ℝ => (4 / 5 : ℝ) * ((3 / 5 : ℝ) * (Real.log ((4 - 3 * t) / (1 + 3 * t)) / Real.log 2)))
      (Set.Ioo 0 1) q0 :=
    continuousWithinAt_const.mul (continuousWithinAt_const.mul h1c.continuousWithinAt)
  unfold asymMDeriv
  dsimp only
  exact (((((h3c.add h1c').sub h2c.continuousWithinAt).sub continuousWithinAt_const).sub
    continuousWithinAt_const).sub continuousWithinAt_const).add continuousWithinAt_const

/-- Second-derivative lower bound \eqref{eq:M_d2}: off the at most one transition point in
`(0, 1)`, `M_{ℓ,L}''(q₀) * ln 2 ≥ 7/5 > 0`. -/
lemma hasDerivAt_asymMDeriv_ge (c0 c1 c2 L0 L1 L2 : ℝ) {q0 : ℝ} (h0 : 0 < q0) (h1 : q0 < 1)
    (hnt1 : q0 / 4 ≠ yStar ((c2 + L2) - (c1 + L1)))
    (hnt2 : 1 - 3 * q0 / 4 ≠ yStar ((c2 + L2) - (c1 + L1))) :
    ∃ d2 : ℝ, HasDerivAt (asymMDeriv c0 c1 c2 L0 L1 L2) d2 q0 ∧
      (7 / 5 : ℝ) ≤ d2 * Real.log 2 := by
  let γ := (c2 + L2) - (c1 + L1)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- Compute derivative of I_{Y₁}' and (-h₂)'
  have hd_iy1' : HasDerivAt (fun t => (4 / 5 : ℝ) * ((3 / 5 : ℝ) * (Real.log ((4 - 3 * t) / (1 + 3 * t)) / Real.log 2)))
      (-(4 / 5 : ℝ) * 9 / ((1 + 3 * q0) * (4 - 3 * q0) * Real.log 2)) q0 := by
    have haff : HasDerivAt (fun t : ℝ => (1 + 3 * t) / 5) (3 / 5) q0 := by
      simpa using ((hasDerivAt_const q0 (1 : ℝ)).add ((hasDerivAt_id q0).const_mul 3)).div_const (5 : ℝ)
    have hcomp := (hasDerivAt_binaryEntropy_deriv (by linarith) (by linarith)).comp q0 haff
    have heq : (fun t => (4 / 5 : ℝ) * ((3 / 5 : ℝ) * (Real.log ((4 - 3 * t) / (1 + 3 * t)) / Real.log 2))) =ᶠ[𝓝 q0]
        fun t => (4 / 5 : ℝ) * ((3 / 5 : ℝ) * (Real.log ((1 - (1 + 3 * t) / 5) / ((1 + 3 * t) / 5)) / Real.log 2)) := by
      filter_upwards [Ioo_mem_nhds h0 h1] with t ⟨ht0, ht1⟩
      have hrat : (1 - (1 + 3 * t) / 5) / ((1 + 3 * t) / 5) = (4 - 3 * t) / (1 + 3 * t) := by
        field_simp; ring
      rw [hrat]
    refine HasDerivAt.congr_of_eventuallyEq ?_ heq
    refine ((hcomp.const_mul (3 / 5 : ℝ)).const_mul (4 / 5 : ℝ)).congr_deriv ?_
    field_simp [hlog2.ne']; ring
  have hd_h2' := hasDerivAt_binaryEntropy_deriv h0 h1
  -- Compute derivative of psiMaxDeriv γ in the 3 open regimes
  have hpsi_d2 : ∃ d_psi : ℝ, HasDerivAt (psiMaxDeriv γ) d_psi q0 ∧
      -(1 / 5 : ℝ) / (q0 * (1 - q0) * Real.log 2) ≤ d_psi := by
    by_cases hlt1 : yStar γ < q0 / 4
    · have heq : psiMaxDeriv γ =ᶠ[𝓝 q0]
          fun t => (1 / 4 : ℝ) * ((1 / 5 : ℝ) * (Real.log ((1 - t / 4) / (t / 4)) / Real.log 2) + γ) := by
        filter_upwards [(isOpen_lt continuous_const (continuous_id.div_const 4)).mem_nhds hlt1] with t ht
        unfold psiMaxDeriv; exact if_pos ht
      have hdiv : HasDerivAt (fun t : ℝ => t / 4) (1 / 4) q0 :=
        ((hasDerivAt_id q0).div_const 4).congr_deriv (by ring)
      have hcomp := (hasDerivAt_binaryEntropy_deriv (by linarith) (by linarith)).comp q0 hdiv
      have hd := ((hcomp.const_mul (1 / 5 : ℝ)).add (hasDerivAt_const q0 γ)).const_mul (1 / 4 : ℝ)
      refine ⟨-(1 / 5 : ℝ) * (1 / 4 : ℝ) / (q0 * (1 - q0 / 4) * Real.log 2), ?_, ?_⟩
      · refine (HasDerivAt.congr_of_eventuallyEq ?_ heq)
        exact hd.congr_deriv (by field_simp [hlog2.ne']; ring)
      · have hden1 : 0 < q0 * (1 - q0) * Real.log 2 := by positivity
        have hden2 : 0 < q0 * (1 - q0 / 4) * Real.log 2 := by
          have : 0 < 1 - q0 / 4 := by linarith
          positivity
        rw [div_le_div_iff₀ hden1 hden2]
        nlinarith
    · push Not at hlt1
      have hgt1 : q0 / 4 < yStar γ := lt_of_le_of_ne hlt1 hnt1
      by_cases hlt2 : 1 - 3 * q0 / 4 < yStar γ
      · have heq : psiMaxDeriv γ =ᶠ[𝓝 q0]
            fun t => -(3 / 4 : ℝ) * ((1 / 5 : ℝ) * (Real.log ((1 - (1 - 3 * t / 4)) / (1 - 3 * t / 4)) / Real.log 2) + γ) := by
          have hopen : IsOpen { t : ℝ | t / 4 < yStar γ ∧ 1 - 3 * t / 4 < yStar γ } :=
            (isOpen_lt (continuous_id.div_const 4) continuous_const).inter
              (isOpen_lt (continuous_const.sub ((continuous_const.mul continuous_id).div_const 4)) continuous_const)
          filter_upwards [hopen.mem_nhds ⟨hgt1, hlt2⟩] with t ⟨ht1, ht2⟩
          unfold psiMaxDeriv
          rw [if_neg (not_lt.mpr ht1.le), if_pos ht2]
          have hsub : 1 - (1 - 3 * t / 4) = 3 * t / 4 := by ring
          rw [hsub]
        have haff : HasDerivAt (fun t : ℝ => 1 - 3 * t / 4) (-(3 / 4)) q0 := by
          have h34 : HasDerivAt (fun t : ℝ => 3 * t / 4) (3 / 4) q0 :=
            (((hasDerivAt_id q0).const_mul (3 : ℝ)).div_const (4 : ℝ)).congr_deriv (by ring)
          exact ((hasDerivAt_const q0 (1 : ℝ)).sub h34).congr_deriv (by ring)
        have hcomp := (hasDerivAt_binaryEntropy_deriv (by linarith) (by linarith)).comp q0 haff
        have hd := ((hcomp.const_mul (1 / 5 : ℝ)).add (hasDerivAt_const q0 γ)).const_mul (-(3 / 4 : ℝ))
        refine ⟨-(1 / 5 : ℝ) * (3 / 4 : ℝ) / (q0 * (1 - 3 * q0 / 4) * Real.log 2), ?_, ?_⟩
        · refine (HasDerivAt.congr_of_eventuallyEq ?_ heq)
          refine hd.congr_deriv ?_
          have hsub : 1 - (1 - 3 * q0 / 4) = 3 * q0 / 4 := by ring
          rw [hsub]; field_simp [hlog2.ne']; ring
        · have hden1 : 0 < q0 * (1 - q0) * Real.log 2 := by positivity
          have hden2 : 0 < q0 * (1 - 3 * q0 / 4) * Real.log 2 := by
            have : 0 < 1 - 3 * q0 / 4 := by linarith
            positivity
          rw [div_le_div_iff₀ hden1 hden2]
          nlinarith
      · push Not at hlt2
        have hgt2 : yStar γ < 1 - 3 * q0 / 4 := lt_of_le_of_ne hlt2 (Ne.symm hnt2)
        have heq : psiMaxDeriv γ =ᶠ[𝓝 q0] fun _ => (0 : ℝ) := by
          have hopen : IsOpen { t : ℝ | t / 4 < yStar γ ∧ yStar γ < 1 - 3 * t / 4 } :=
            (isOpen_lt (continuous_id.div_const 4) continuous_const).inter
              (isOpen_lt continuous_const (continuous_const.sub ((continuous_const.mul continuous_id).div_const 4)))
          filter_upwards [hopen.mem_nhds ⟨hgt1, hgt2⟩] with t ⟨ht1, ht2⟩
          unfold psiMaxDeriv; rw [if_neg (not_lt.mpr ht1.le), if_neg (not_lt.mpr ht2.le)]
        refine ⟨0, (hasDerivAt_const q0 (0 : ℝ)).congr_of_eventuallyEq heq, ?_⟩
        have hden : 0 < q0 * (1 - q0) * Real.log 2 := by positivity
        exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hden.le
  obtain ⟨d_psi, hd_psi, hd_psi_ge⟩ := hpsi_d2
  let d2 := d_psi + (-(4 / 5 : ℝ) * 9 / ((1 + 3 * q0) * (4 - 3 * q0) * Real.log 2)) -
    (-1 / (q0 * (1 - q0) * Real.log 2))
  refine ⟨d2, ?_, ?_⟩
  · have htot := ((((hd_psi.add hd_iy1').sub hd_h2').sub (hasDerivAt_const q0 (γ / 4))).sub
      (hasDerivAt_const q0 ((1 / 5 : ℝ) * binaryEntropy (1 / 4)))).sub
      (hasDerivAt_const q0 (c0 + L0)) |>.add (hasDerivAt_const q0 (c2 + L2))
    have hfun : asymMDeriv c0 c1 c2 L0 L1 L2 = fun t =>
        psiMaxDeriv γ t + (4 / 5 : ℝ) * (3 / 5 * (Real.log ((4 - 3 * t) / (1 + 3 * t)) / Real.log 2)) -
        Real.log ((1 - t) / t) / Real.log 2 - γ / 4 - (1 / 5 : ℝ) * binaryEntropy (1 / 4) -
        (c0 + L0) + (c2 + L2) := by
      funext t; unfold asymMDeriv; dsimp only [γ]
    rw [hfun]
    convert htot using 1; ring
  · -- Show d2 * ln 2 ≥ 7/5
    have h1_bd : (4 / 5 : ℝ) / (q0 * (1 - q0)) ≤ (d_psi - (-1 / (q0 * (1 - q0) * Real.log 2))) * Real.log 2 := by
      have hden : 0 < q0 * (1 - q0) := mul_pos h0 (sub_pos.mpr h1)
      have hmul := mul_le_mul_of_nonneg_right hd_psi_ge hlog2.le
      have hcancel : (-(1 / 5 : ℝ) / (q0 * (1 - q0) * Real.log 2)) * Real.log 2 =
          -(1 / 5 : ℝ) / (q0 * (1 - q0)) := by field_simp [hlog2.ne']
      have hcancel2 : (-1 / (q0 * (1 - q0) * Real.log 2)) * Real.log 2 =
          -1 / (q0 * (1 - q0)) := by field_simp [hlog2.ne']
      have hdiff : (4 / 5 : ℝ) / (q0 * (1 - q0)) =
          -(1 / 5 : ℝ) / (q0 * (1 - q0)) - (-1 / (q0 * (1 - q0))) := by ring
      linarith
    have h4 : (4 : ℝ) ≤ 1 / (q0 * (1 - q0)) := by
      rw [le_div_iff₀ (mul_pos h0 (sub_pos.mpr h1))]
      nlinarith [sq_nonneg (q0 - 1 / 2)]
    have h94 : (1 + 3 * q0) * (4 - 3 * q0) ≥ 4 := by
      nlinarith [mul_nonneg h0.le (sub_pos.mpr h1).le]
    have hiy_bound : -(4 / 5 : ℝ) * (9 / 4 : ℝ) ≤
        (-(4 / 5 : ℝ) * 9 / ((1 + 3 * q0) * (4 - 3 * q0) * Real.log 2)) * Real.log 2 := by
      have hden : 0 < (1 + 3 * q0) * (4 - 3 * q0) := by linarith
      have hcancel : (-(4 / 5 : ℝ) * 9 / ((1 + 3 * q0) * (4 - 3 * q0) * Real.log 2)) * Real.log 2 =
          -(4 / 5 : ℝ) * (9 / ((1 + 3 * q0) * (4 - 3 * q0))) := by field_simp [hlog2.ne']
      rw [hcancel]
      have hle : 9 / ((1 + 3 * q0) * (4 - 3 * q0)) ≤ 9 / 4 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) h94
      linarith
    have h45 : (4 / 5 : ℝ) * 4 ≤ (4 / 5 : ℝ) / (q0 * (1 - q0)) := by
      have : (4 / 5 : ℝ) / (q0 * (1 - q0)) = (4 / 5 : ℝ) * (1 / (q0 * (1 - q0))) := by ring
      rw [this]; nlinarith
    have hd2_eq : d2 * Real.log 2 =
        (d_psi - (-1 / (q0 * (1 - q0) * Real.log 2))) * Real.log 2 +
        (-(4 / 5 : ℝ) * 9 / ((1 + 3 * q0) * (4 - 3 * q0) * Real.log 2)) * Real.log 2 := by
      dsimp only [d2]; ring
    linarith

/-- Strict convexity of `asymM` on `[0, 1]` (Lemma 2(b)). -/
theorem strictConvexOn_asymM (c0 c1 c2 L0 L1 L2 : ℝ) :
    StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) (asymM c0 c1 c2 L0 L1 L2) := by
  let γ := (c2 + L2) - (c1 + L1)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- Show asymMDeriv is strictly increasing on (0, 1) via at most one transition point
  have hmono_on_sub : ∀ a b : ℝ, 0 < a → a < b → b < 1 →
      (∀ t ∈ Set.Ioo a b, t / 4 ≠ yStar γ ∧ 1 - 3 * t / 4 ≠ yStar γ) →
      asymMDeriv c0 c1 c2 L0 L1 L2 a < asymMDeriv c0 c1 c2 L0 L1 L2 b := by
    intro a b ha hab hb hnt
    have hsm : StrictMonoOn (asymMDeriv c0 c1 c2 L0 L1 L2) (Set.Icc a b) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc a b)
        ((continuousOn_asymMDeriv c0 c1 c2 L0 L1 L2).mono (Set.Icc_subset_Ioo ha hb)) ?_
      intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 < t := lt_trans ha ht.1
      have ht1 : t < 1 := lt_trans ht.2 hb
      obtain ⟨d2, hd2, hge⟩ := hasDerivAt_asymMDeriv_ge c0 c1 c2 L0 L1 L2 ht0 ht1
        (hnt t ht).1 (hnt t ht).2
      rw [hd2.deriv]
      have hd2_pos : 0 < d2 := by nlinarith
      exact hd2_pos
    exact hsm (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hab
  have hmono : StrictMonoOn (asymMDeriv c0 c1 c2 L0 L1 L2) (Set.Ioo 0 1) := by
    intro a ⟨ha0, ha1⟩ b ⟨hb0, hb1⟩ hab
    let p1 := 4 * yStar γ
    let p2 := 4 * (1 - yStar γ) / 3
    -- At most one of p1, p2 lies in (0, 1); in any case splitting at p1 and p2 if inside (a, b) works
    have hsplit : ∀ x y : ℝ, 0 < x → x < y → y < 1 →
        (∀ t ∈ Set.Ioo x y, t ≠ p2) →
        asymMDeriv c0 c1 c2 L0 L1 L2 x < asymMDeriv c0 c1 c2 L0 L1 L2 y := by
      intro x y hx hxy hy hnp2
      by_cases hp1 : p1 ∈ Set.Ioo x y
      · have h1 := hmono_on_sub x p1 hx hp1.1 (lt_trans hp1.2 hy) fun t ht =>
          ⟨by intro h; dsimp only [p1] at ht; linarith [ht.2], fun h => hnp2 t ⟨ht.1, lt_trans ht.2 hp1.2⟩ (by dsimp only [p2]; linarith)⟩
        have h2 := hmono_on_sub p1 y (lt_trans hx hp1.1) hp1.2 hy fun t ht =>
          ⟨by intro h; dsimp only [p1] at ht; linarith [ht.1], fun h => hnp2 t ⟨lt_trans hp1.1 ht.1, ht.2⟩ (by dsimp only [p2]; linarith)⟩
        exact lt_trans h1 h2
      · exact hmono_on_sub x y hx hxy hy fun t ht =>
          ⟨fun h => hp1 ⟨by dsimp only [p1]; linarith [ht.1], by dsimp only [p1]; linarith [ht.2]⟩,
           fun h => hnp2 t ht (by dsimp only [p2]; linarith)⟩
    by_cases hp2 : p2 ∈ Set.Ioo a b
    · have h1 := hsplit a p2 ha0 hp2.1 (lt_trans hp2.2 hb1) fun t ht h => by linarith [ht.2]
      have h2 := hsplit p2 b (lt_trans ha0 hp2.1) hp2.2 hb1 fun t ht h => by linarith [ht.1]
      exact lt_trans h1 h2
    · exact hsplit a b ha0 hab hb1 fun t ht h => hp2 (h ▸ ht)
  exact StrictMonoOn.strictConvexOn_of_deriv (convex_Icc 0 1)
    (continuousOn_asymM c0 c1 c2 L0 L1 L2) (by
      intro x hx y hy hxy
      rw [interior_Icc] at hx hy
      rw [(hasDerivAt_asymM c0 c1 c2 L0 L1 L2 hx.1 hx.2).deriv,
          (hasDerivAt_asymM c0 c1 c2 L0 L1 L2 hy.1 hy.2).deriv]
      exact hmono hx hy hxy)

/-- **Lemma 2(b) (`lem:reduction`)**: Endpoint-to-subinterval implication.
If `ℓ ≤ f_{2K}` on `Δ₂` and `M_{ℓ,L}(t_L) ≤ 0` and `M_{ℓ,L}(t_R) ≤ 0`, then
`f_{2K}(q) - ℓ(q) - (4/5) f_{12}(q) ≤ L(q)` for all `q ∈ Δ₂` with `q₀ ∈ [t_L, t_R]`. -/
theorem asym_1d_convex_reduction (c0 c1 c2 L0 L1 L2 tL tR : ℝ)
    (htL : 0 ≤ tL) (htLR : tL ≤ tR) (htR : tR ≤ 1)
    (hML : asymM c0 c1 c2 L0 L1 L2 tL ≤ 0)
    (hMR : asymM c0 c1 c2 L0 L1 L2 tR ≤ 0) :
    ∀ (q0 q1 q2 : ℝ), 0 ≤ q0 → 0 ≤ q1 → 0 ≤ q2 → q0 + q1 + q2 = 1 →
      tL ≤ q0 → q0 ≤ tR →
      asymF2K q0 q1 - (c0 * q0 + c1 * q1 + c2 * q2) - (4 / 5 : ℝ) * asymF12 q0 q1 ≤
        L0 * q0 + L1 * q1 + L2 * q2 := by
  intro q0 q1 q2 hq0 hq1 hq2 hsum hqL hqR
  have hM_le : asymM c0 c1 c2 L0 L1 L2 q0 ≤ 0 := by
    rcases eq_or_lt_of_le htLR with rfl | hlt
    · have hqeq : q0 = tL := le_antisymm hqR hqL
      rw [hqeq]; exact hML
    · let s := (q0 - tL) / (tR - tL)
      have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hqL) (sub_pos.mpr hlt).le
      have hs1 : s ≤ 1 := (div_le_one (sub_pos.mpr hlt)).2 (sub_le_sub_right hqR tL)
      have h1s : 0 ≤ 1 - s := by linarith
      have hcomb : (1 - s) * tL + s * tR = q0 := by
        dsimp only [s]; field_simp [(sub_pos.mpr hlt).ne']; ring
      have hconv := (strictConvexOn_asymM c0 c1 c2 L0 L1 L2).convexOn.2
        ⟨htL, htLR.trans htR⟩ ⟨htL.trans htLR, htR⟩ h1s hs0 (by ring)
      rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hcomb] at hconv
      have hle : (1 - s) * asymM c0 c1 c2 L0 L1 L2 tL + s * asymM c0 c1 c2 L0 L1 L2 tR ≤ 0 :=
        add_nonpos (mul_nonpos_of_nonneg_of_nonpos h1s hML) (mul_nonpos_of_nonneg_of_nonpos hs0 hMR)
      exact hconv.trans hle
  have hslice := asymM_ge_slice c0 c1 c2 L0 L1 L2 q0 q1 q2 hq0 hq1 hq2 hsum
  linarith

end InfoTheory.PaperProofs.BroadcastChannelCornerDuality
