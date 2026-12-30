import InfoTheory.PaperProofs.BosonicGaussianMixtureThresholdsSupport.PerpendicularAchievability
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-! Lemma 2 (min-entropy lower bound), Theorem 1(b) (Appendix A: dimension-free
operator derivative bounds, maximizer localization, uniform Chernoff gap δ,
monotone Fano inequality, exponent balancing with O(S^11)/O(S^9)/O(S^7)/O(S^5)
scaling), and Corollary 1 (unboundedly growing squeezing S(d)). -/

namespace InfoTheory.PaperProofs.BosonicGaussianMixtureThresholds

open Filter Matrix
open scoped Topology

noncomputable section

/-! ### 1. Lemma 2: Min-entropy lower bound -/

/-- Elementary second inequality of Lemma 2: -log₂(1 - e) ≥ e / ln 2 for e ∈ [0, 1). -/
theorem neg_log2_one_sub_ge_div_ln2 {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) :
    e / Real.log 2 ≤ -Real.logb 2 (1 - e) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1e : 0 < 1 - e := sub_pos.mpr he1
  have hlog : Real.log (1 - e) ≤ -e := by
    have := Real.log_le_sub_one_of_pos h1e
    linarith
  rw [Real.logb, ← neg_div]
  exact div_le_div_of_nonneg_right (by linarith) hlog2.le

/-- Lemma 2 (SDP-dual reduction): if every feasible dual trace t > 1 - e_Y satisfies
-H(X|Y) ≤ log₂ t - D with D ≥ 0 (Klein's inequality), then H(X|Y) ≥ -log₂(1 - e_Y) ≥ e_Y / ln 2. -/
theorem lemma2_min_entropy_lower_bound {HXY eY : ℝ} (he0 : 0 ≤ eY) (he1 : eY < 1)
    (hdual : ∀ t : ℝ, 1 - eY < t → ∃ D ≥ 0, -HXY ≤ Real.logb 2 t - D) :
    -Real.logb 2 (1 - eY) ≤ HXY ∧ eY / Real.log 2 ≤ HXY := by
  have h1 : -Real.logb 2 (1 - eY) ≤ HXY := by
    by_contra hlt
    push_neg at hlt
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1e : 0 < 1 - eY := sub_pos.mpr he1
    -- By continuity of t ↦ logb 2 t at 1 - eY, pick t > 1 - eY with logb 2 t < -HXY
    have hcont : ContinuousAt (fun t : ℝ => Real.logb 2 t) (1 - eY) := by
      unfold Real.logb
      exact (Real.continuousAt_log h1e.ne').div_const (Real.log 2)
    have hev := hcont.tendsto.eventually (eventually_lt_nhds (show Real.logb 2 (1 - eY) < -HXY by linarith))
    rw [Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨δ, hδ, h⟩
    let t := (1 - eY) + δ / 2
    have ht_gt : 1 - eY < t := by dsimp [t]; linarith
    have hdist : dist t (1 - eY) < δ := by
      rw [Real.dist_eq]
      dsimp [t]
      rw [show 1 - eY + δ / 2 - (1 - eY) = δ / 2 by ring, abs_of_pos (by positivity)]
      linarith
    have hlog_lt : Real.logb 2 t < -HXY := h hdist
    rcases hdual t ht_gt with ⟨D, hD, hle⟩
    linarith
  exact ⟨h1, (neg_log2_one_sub_ge_div_ln2 he0 he1).trans h1⟩

/-! ### 2. Appendix A.1: Dimension-free bounds on φ(w, s) = coth(s arccoth w) / w -/

/-- Auxiliary: sinh u * cosh u ≥ u for u > 0. -/
theorem sinh_mul_cosh_ge_self {u : ℝ} (hu : 0 < u) : u ≤ Real.sinh u * Real.cosh u := by
  have h1 : 2 * u < Real.sinh (2 * u) := sinh_gt_self (by positivity)
  rw [Real.sinh_two_mul] at h1
  linarith

/-- Auxiliary: u ↦ u coth u is strictly increasing on (0, ∞). -/
theorem mul_coth_strictMono : StrictMonoOn (fun u : ℝ => u * (Real.cosh u / Real.sinh u)) (Set.Ioi 0) := by
  have hd : ∀ u > (0 : ℝ), HasDerivAt (fun x => x * (Real.cosh x / Real.sinh x))
      ((Real.sinh u * Real.cosh u - u) / Real.sinh u ^ 2) u := by
    intro u hu
    have hsh : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
    have hc : HasDerivAt (fun x => Real.cosh x / Real.sinh x) (-1 / Real.sinh u ^ 2) u := by
      have h := (Real.hasDerivAt_cosh u).fun_div (Real.hasDerivAt_sinh u) hsh.ne'
      convert h using 1
      have hsq := Real.cosh_sq_sub_sinh_sq u
      field_simp [hsh.ne']; linarith
    have hm := (hasDerivAt_id' u).fun_mul hc
    convert hm using 1
    field_simp [hsh.ne']; ring
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt) ?_
  intro u hu
  rw [interior_Ioi] at hu
  have hu0 : 0 < u := hu
  rw [(hd u hu0).deriv]
  have hsh : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu0
  have hgt : 2 * u < Real.sinh (2 * u) := sinh_gt_self (by positivity)
  rw [Real.sinh_two_mul] at hgt
  exact div_pos (by linarith) (sq_pos_of_pos hsh)

/-- Eq. (28): bounds on φ(w, s) = coth(s arccoth w) / w for w ≥ w_min > 1 and s ∈ (0, 1). -/
theorem powerMultiplier_bounds {w w_min s : ℝ} (hwmin : 1 < w_min) (hw : w_min ≤ w)
    (hs0 : 0 < s) (hs1 : s < 1) :
    max 1 (1 / (s * (w_min * arccoth w_min))) ≤ powerMultiplier w s ∧
    powerMultiplier w s ≤ 1 / s := by
  have hw1 : 1 < w := lt_of_lt_of_le hwmin hw
  have hw0 : 0 < w := by linarith
  set ξ := arccoth w
  have hξ : 0 < ξ := arccoth_pos_of_one_lt hw1
  have hsξ : 0 < s * ξ := mul_pos hs0 hξ
  have hsh_sξ : 0 < Real.sinh (s * ξ) := Real.sinh_pos_iff.mpr hsξ
  have hsh_ξ : 0 < Real.sinh ξ := Real.sinh_pos_iff.mpr hξ
  -- Rewrite powerMultiplier w s = (cosh(sξ) / sinh(sξ)) / w
  have hpm : powerMultiplier w s = (Real.cosh (s * ξ) / Real.sinh (s * ξ)) / w := by
    unfold powerMultiplier; rw [div_div, mul_comm (Real.sinh _)]
  constructor
  · apply max_le
    · -- 1 ≤ coth(sξ) / w = coth(sξ) / coth(ξ)
      rw [hpm, le_div_iff₀ hw0, one_mul, ← coth_arccoth hw1]
      -- coth(ξ) ≤ coth(sξ) since sξ < ξ and coth is decreasing on (0, ∞)
      rw [div_le_div_iff₀ hsh_ξ hsh_sξ]
      have hsub : Real.cosh (s * ξ) * Real.sinh ξ - Real.cosh ξ * Real.sinh (s * ξ) =
          Real.sinh (ξ - s * ξ) := by
        rw [Real.sinh_sub]; ring
      have hpos : 0 < Real.sinh (ξ - s * ξ) := Real.sinh_pos_iff.mpr (by nlinarith)
      linarith
    · -- 1 / (s * w_min * arccoth w_min) ≤ coth(sξ) / w
      -- First: sξ * coth(sξ) ≥ 1 since cosh(sξ) ≥ 1 and tanh(sξ) < sξ (Wait: sinh(sξ) < sξ * cosh(sξ)!)
      have h1 : 1 < (s * ξ) * (Real.cosh (s * ξ) / Real.sinh (s * ξ)) := by
        -- sinh u < u cosh u for u > 0
        have hlt : Real.sinh (s * ξ) < (s * ξ) * Real.cosh (s * ξ) := by
          let f : ℝ → ℝ := fun u => u * Real.cosh u - Real.sinh u
          have hf : StrictMonoOn f (Set.Ici 0) := by
            refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by dsimp [f]; fun_prop) ?_
            intro u hu
            rw [interior_Ici] at hu
            have h1' := ((hasDerivAt_id' u).fun_mul (Real.hasDerivAt_cosh u)).fun_sub
              (Real.hasDerivAt_sinh u)
            have h2' : HasDerivAt f (u * Real.sinh u) u := by convert h1' using 1; ring
            rw [h2'.deriv]; exact mul_pos hu (Real.sinh_pos_iff.mpr hu)
          have h0 := hf (le_rfl : (0 : ℝ) ≤ 0) hsξ.le hsξ
          dsimp [f] at h0; rw [zero_mul, Real.sinh_zero] at h0; linarith
        rw [mul_div_assoc', one_lt_div hsh_sξ]; exact hlt
      have h2 : 1 / (s * (w * ξ)) ≤ powerMultiplier w s := by
        rw [hpm, div_le_div_iff₀ (by positivity) hw0]
        have := mul_lt_mul_of_pos_left h1 hw0
        linarith
      -- And w * arccoth w ≤ w_min * arccoth w_min since w ↦ w arccoth w - 1 is strictly decreasing!
      have h3 : w * ξ ≤ w_min * arccoth w_min := by
        rcases eq_or_lt_of_le hw with rfl | hlt
        · exact le_rfl
        · have := w_arccoth_sub_one_strictAnti hwmin hw1 hlt
          dsimp [ξ]; linarith
      have h4 : 1 / (s * (w_min * arccoth w_min)) ≤ 1 / (s * (w * ξ)) := by
        exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left h3 hs0.le)
      exact h4.trans h2
  · -- powerMultiplier w s ≤ 1 / s ↔ s * coth(sξ) ≤ coth(ξ) ↔ sξ * coth(sξ) ≤ ξ * coth(ξ)
    rw [hpm, div_le_div_iff₀ hw0 hs0, one_mul, ← coth_arccoth hw1]
    have hmono : (s * ξ) * (Real.cosh (s * ξ) / Real.sinh (s * ξ)) <
        ξ * (Real.cosh ξ / Real.sinh ξ) :=
      mul_coth_strictMono hsξ hξ (mul_lt_of_lt_one_left hξ hs1)
    have hmul : (Real.cosh (s * ξ) / Real.sinh (s * ξ) * s) * ξ <
        (Real.cosh ξ / Real.sinh ξ) * ξ := by
      have h1 : (Real.cosh (s * ξ) / Real.sinh (s * ξ) * s) * ξ =
          (s * ξ) * (Real.cosh (s * ξ) / Real.sinh (s * ξ)) := by ring
      have h2 : (Real.cosh ξ / Real.sinh ξ) * ξ = ξ * (Real.cosh ξ / Real.sinh ξ) := by ring
      linarith only [hmono, h1, h2]
    exact (lt_of_mul_lt_mul_right hmul hξ.le).le

/-- Exact first and second derivatives of φ(w, s) and dimension-free bounds (eq. 29):
0 < -φ'(w, s) ≤ (1/s) φ(w, s) and 0 < φ''(w, s) ≤ (2/s²) φ(w, s). -/
theorem powerMultiplier_deriv_bounds {w s : ℝ} (hw : 1 < w) (hs : 0 < s) :
    let ξ := arccoth w
    let d1 := -ξ / (w * Real.sinh (s * ξ) ^ 2)
    let d2 := 2 * ξ ^ 2 * Real.cosh (s * ξ) / (w * Real.sinh (s * ξ) ^ 3)
    HasDerivAt (powerMultiplier w) d1 s ∧
    HasDerivAt (fun t => -ξ / (w * Real.sinh (t * ξ) ^ 2)) d2 s ∧
    0 < -d1 ∧ -d1 ≤ powerMultiplier w s / s ∧
    0 < d2 ∧ d2 ≤ 2 * powerMultiplier w s / s ^ 2 := by
  intro ξ d1 d2
  have hw0 : 0 < w := by linarith
  have hξ : 0 < ξ := arccoth_pos_of_one_lt hw
  have hsξ : 0 < s * ξ := mul_pos hs hξ
  have hsh : 0 < Real.sinh (s * ξ) := Real.sinh_pos_iff.mpr hsξ
  have hch : 0 < Real.cosh (s * ξ) := Real.cosh_pos _
  have hd1 : HasDerivAt (powerMultiplier w) d1 s := by
    have hc' : HasDerivAt (fun t => Real.cosh (t * ξ)) (Real.sinh (s * ξ) * ξ) s := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_cosh (s * ξ)).comp s ((hasDerivAt_id' s).mul_const ξ)
    have hs' : HasDerivAt (fun t => Real.sinh (t * ξ)) (Real.cosh (s * ξ) * ξ) s := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_sinh (s * ξ)).comp s ((hasDerivAt_id' s).mul_const ξ)
    have hdiv := (hc'.fun_div hs' hsh.ne').div_const w
    convert hdiv using 1
    · funext t; unfold powerMultiplier; dsimp [ξ]; rw [div_div, mul_comm w]
    · dsimp [d1]
      field_simp [hsh.ne', hw0.ne']
      have hsq := Real.cosh_sq_sub_sinh_sq (ξ * s)
      linarith only [hsq]
  have hd2 : HasDerivAt (fun t => -ξ / (w * Real.sinh (t * ξ) ^ 2)) d2 s := by
    have hs' : HasDerivAt (fun t => Real.sinh (t * ξ)) (Real.cosh (s * ξ) * ξ) s := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_sinh (s * ξ)).comp s ((hasDerivAt_id' s).mul_const ξ)
    have hsq' : HasDerivAt (fun t => Real.sinh (t * ξ) ^ 2)
        (2 * Real.sinh (s * ξ) * (Real.cosh (s * ξ) * ξ)) s := by
      convert hs'.pow 2 using 1
      norm_num
    have hden' : HasDerivAt (fun t => w * Real.sinh (t * ξ) ^ 2)
        (w * (2 * Real.sinh (s * ξ) * (Real.cosh (s * ξ) * ξ))) s := hsq'.const_mul w
    have hdiv := (hasDerivAt_const s (-ξ)).fun_div hden' (by positivity)
    convert hdiv using 1
    dsimp [d2]
    field_simp [hsh.ne', hw0.ne']
    ring
  refine ⟨hd1, hd2, ?_, ?_, ?_, ?_⟩
  · dsimp [d1]; rw [neg_div, neg_neg]; positivity
  · -- -d1 ≤ φ(w, s) / s ↔ ξ / (w sinh²(sξ)) ≤ cosh(sξ) / (s w sinh(sξ)) ↔ sξ ≤ sinh(sξ) cosh(sξ)
    dsimp [d1]; unfold powerMultiplier
    rw [neg_div, neg_neg, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hge := sinh_mul_cosh_ge_self hsξ
    have hmul := mul_le_mul_of_nonneg_left hge (by positivity : 0 ≤ w * Real.sinh (s * ξ))
    linarith
  · dsimp [d2]; positivity
  · -- d2 ≤ 2 φ(w, s) / s² ↔ (sξ)² ≤ sinh²(sξ)
    dsimp [d2]; unfold powerMultiplier
    rw [mul_div_assoc', div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hge : s * ξ < Real.sinh (s * ξ) := sinh_gt_self hsξ
    have hsq : (s * ξ) ^ 2 < Real.sinh (s * ξ) ^ 2 := pow_lt_pow_left₀ hge hsξ.le (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hsq.le
      (by positivity : 0 ≤ 2 * w * Real.cosh (s * ξ) * Real.sinh (s * ξ))
    linarith

/-- Uniform Chernoff gap δ (eq. 32): from the master Loewner margin
λ_ch M_B - L M_E Lᵀ - Γ I ⪰ 0 with M_B ⪯ Λ_B I and L Δ_E = c Δ_B (c² = λ_ch),
we get D_E ≥ (1 + Γ / (λ_ch Λ_B)) D_B ≥ D_B + δ h² where δ = Γ k₀ / (λ_ch Λ_B). -/
theorem uniform_chernoff_gap_delta
    {B E : Type*} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    (M_B : Matrix B B ℝ) (M_E : Matrix E E ℝ) (L : Matrix B E ℝ)
    (hB : M_B.PosDef) (hE : M_E.PosDef)
    (dB : B → ℝ) (dE : E → ℝ) {c Γ Λ_B k₀ hsq : ℝ}
    (hc : c ≠ 0) (hΓ : 0 < Γ) (hΛ : 0 < Λ_B) (hk₀ : 0 ≤ k₀) (hhsq : 0 ≤ hsq)
    (hL : L *ᵥ dE = c • dB)
    (hgap : (c ^ 2 • M_B - L * M_E * Lᵀ - Γ • (1 : Matrix B B ℝ)).PosSemidef)
    (hMB_ub : (Λ_B • (1 : Matrix B B ℝ) - M_B).PosSemidef)
    (hDB_lb : k₀ * hsq ≤ (dB ⬝ᵥ (M_B⁻¹ *ᵥ dB)) / 2)
    (hΓ_lt : Γ < c ^ 2 * Λ_B) :
    let DB := (dB ⬝ᵥ (M_B⁻¹ *ᵥ dB)) / 2
    let DE := (dE ⬝ᵥ (M_E⁻¹ *ᵥ dE)) / 2
    let δ := Γ * k₀ / (c ^ 2 * Λ_B)
    (1 + Γ / (c ^ 2 * Λ_B)) * DB ≤ DE ∧ DB + δ * hsq ≤ DE := by
  intro DB DE δ
  set t := Γ / (c ^ 2 * Λ_B)
  have ht0 : 0 < t := div_pos hΓ (mul_pos (sq_pos_of_ne_zero hc) hΛ)
  have ht1 : t < 1 := (div_lt_one (mul_pos (sq_pos_of_ne_zero hc) hΛ)).mpr hΓ_lt
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  -- Show (c² (1 - t) M_B - L M_E Lᵀ).PosSemidef
  have hloewner : ((c ^ 2 * (1 - t)) • M_B - L * M_E * Lᵀ).PosSemidef := by
    have h1 : ((Γ / Λ_B) • (Λ_B • (1 : Matrix B B ℝ) - M_B)).PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hMB_ub.isHermitian.eq]
      · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        exact mul_nonneg (by positivity) (by simpa using hMB_ub.dotProduct_mulVec_nonneg x)
    have hadd := hgap.add h1
    convert hadd using 1
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    dsimp [t]
    field_simp [hc, hΛ.ne']
    ring
  -- Now apply the variational inverse inequality at v = ((1-t) c)⁻¹ • M_B⁻¹ *ᵥ dB, y = Lᵀ *ᵥ v
  let u := M_B⁻¹ *ᵥ dB
  have hu : M_B *ᵥ u = dB := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit),
      Matrix.one_mulVec]
  let a := (c * (1 - t))⁻¹
  let v := a • u
  let y := Lᵀ *ᵥ v
  have hdot : y ⬝ᵥ dE = (1 - t)⁻¹ * (dB ⬝ᵥ u) := by
    dsimp [y, v, a]
    rw [dotProduct_comm, Matrix.dotProduct_transpose_mulVec, hL,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm u dB]
    field_simp [hc, h1t.ne']
  have hquad_E : y ⬝ᵥ (M_E *ᵥ y) ≤ (1 - t)⁻¹ * (dB ⬝ᵥ u) := by
    have h := hloewner.dotProduct_mulVec_nonneg v
    have htr : v ⬝ᵥ ((L * M_E * Lᵀ) *ᵥ v) = y ⬝ᵥ (M_E *ᵥ y) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.dotProduct_transpose_mulVec L (M_E *ᵥ (Lᵀ *ᵥ v)) v, dotProduct_comm]
    have hBval : (c ^ 2 * (1 - t)) * (v ⬝ᵥ (M_B *ᵥ v)) = (1 - t)⁻¹ * (dB ⬝ᵥ u) := by
      dsimp [v, a]
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, hu, dotProduct_comm u dB,
        smul_eq_mul, smul_eq_mul]
      field_simp [hc, h1t.ne']
    have hv : 0 ≤ (c ^ 2 * (1 - t)) * (v ⬝ᵥ (M_B *ᵥ v)) - y ⬝ᵥ (M_E *ᵥ y) := by
      simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, htr] using h
    linarith
  -- Variational bound: 2 (y ⬝ᵥ dE) - y ⬝ᵥ (M_E *ᵥ y) ≤ dE ⬝ᵥ (M_E⁻¹ *ᵥ dE)
  have hvar : 2 * (y ⬝ᵥ dE) - y ⬝ᵥ (M_E *ᵥ y) ≤ dE ⬝ᵥ (M_E⁻¹ *ᵥ dE) := by
    let z := M_E⁻¹ *ᵥ dE
    have hz : M_E *ᵥ z = dE := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hE.isUnit),
        Matrix.one_mulVec]
    have hsym : M_E.IsSymm := by
      show M_Eᵀ = M_E
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hE.isHermitian.eq
    have he : z ⬝ᵥ (M_E *ᵥ y) = y ⬝ᵥ dE := by rw [hsym.dotProduct_mulVec_comm, hz]
    have hpos : 0 ≤ (z - y) ⬝ᵥ (M_E *ᵥ (z - y)) := by
      simpa using hE.posSemidef.dotProduct_mulVec_nonneg (z - y)
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, he, hz,
      dotProduct_comm z dE] at hpos
    change _ ≤ dE ⬝ᵥ z
    linarith
  have hDE_ge : (1 - t)⁻¹ * DB ≤ DE := by
    dsimp [DB, DE]
    change (1 - t)⁻¹ * ((dB ⬝ᵥ u) / 2) ≤ (dE ⬝ᵥ (M_E⁻¹ *ᵥ dE)) / 2
    linarith
  have h1pt : 1 + t ≤ (1 - t)⁻¹ := by
    rw [← one_div, le_div_iff₀ h1t]
    nlinarith only [sq_nonneg t]
  have hDB0 : 0 ≤ DB := by
    dsimp [DB]
    have : 0 ≤ u ⬝ᵥ (M_B *ᵥ u) := by simpa using hB.posSemidef.dotProduct_mulVec_nonneg u
    rw [hu, dotProduct_comm] at this
    linarith
  have hmain : (1 + t) * DB ≤ DE := (mul_le_mul_of_nonneg_right h1pt hDB0).trans hDE_ge
  refine ⟨hmain, ?_⟩
  have hstep : DB + δ * hsq ≤ (1 + t) * DB := by
    have hmul : t * (k₀ * hsq) ≤ t * DB := mul_le_mul_of_nonneg_left hDB_lb ht0.le
    have hrew : δ * hsq = t * (k₀ * hsq) := by dsimp [δ, t]; ring
    linarith only [hmul, hrew]
  exact hstep.trans hmain

/-! ### 3. Appendix A.3: Monotone Fano inequality and exponent balancing (Theorem 1(b)) -/

/-- Repaired Fano monotonicity (Round 2): for every r ≥ 2, u ↦ h₂(u) + u log₂(r - 1) is
strictly increasing on (0, 1/2]. -/
theorem fano_strictMono_on_half {r : ℕ} (hr : 2 ≤ r) :
    StrictMonoOn (fun u : ℝ => binaryEntropy u + u * Real.logb 2 (r - 1 : ℝ)) (Set.Ioc 0 (1 / 2)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr1 : 1 ≤ (r - 1 : ℝ) := by
    have : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
    linarith
  have hlogr : 0 ≤ Real.log (r - 1 : ℝ) := Real.log_nonneg hr1
  have hd : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt (fun x => binaryEntropy x + x * Real.logb 2 (r - 1 : ℝ))
        ((Real.log ((1 - u) / u) + Real.log (r - 1 : ℝ)) / Real.log 2) u := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have h1u : 0 < 1 - u := by linarith [hu.2]
    have h1 : HasDerivAt (fun x => x * Real.log x) (Real.log u + 1) u := by
      convert (hasDerivAt_id' u).fun_mul (Real.hasDerivAt_log hu0.ne') using 1
      field_simp [hu0.ne']
    have h2 : HasDerivAt (fun x => (1 - x) * Real.log (1 - x)) (-(Real.log (1 - u) + 1)) u := by
      have ha : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
        simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)
      have hb : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - u)) u := by
        simpa [div_eq_mul_inv] using ha.log h1u.ne'
      convert ha.fun_mul hb using 1
      field_simp [h1u.ne']; ring
    have hbin : HasDerivAt binaryEntropy (Real.log ((1 - u) / u) / Real.log 2) u := by
      have h := (h1.fun_add h2).fun_neg.div_const (Real.log 2)
      convert h using 1
      · funext x; unfold binaryEntropy; ring
      · rw [Real.log_div h1u.ne' hu0.ne']; ring
    have hlin : HasDerivAt (fun x : ℝ => x * Real.logb 2 (r - 1 : ℝ)) (Real.logb 2 (r - 1 : ℝ)) u := by
      simpa using (hasDerivAt_id' u).mul_const (Real.logb 2 (r - 1 : ℝ))
    convert hbin.fun_add hlin using 1
    rw [Real.logb]; ring
  have hcont : ContinuousOn (fun u : ℝ => binaryEntropy u + u * Real.logb 2 (r - 1 : ℝ))
      (Set.Ioc 0 (1 / 2)) := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have h1u : 0 < 1 - u := by linarith [hu.2]
    have hbin : ContinuousAt binaryEntropy u := by
      unfold binaryEntropy
      have h1 : ContinuousAt (fun x => x * Real.log x) u :=
        continuousAt_id.mul (Real.continuousAt_log hu0.ne')
      have h2 : ContinuousAt (fun x => (1 - x) * Real.log (1 - x)) u :=
        (continuousAt_const.sub continuousAt_id).mul
          ((Real.continuousAt_log h1u.ne').comp (continuousAt_const.sub continuousAt_id))
      exact (h1.add h2).neg.div_const (Real.log 2)
    exact (hbin.add (continuousAt_id.mul continuousAt_const)).continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (1 / 2)) hcont ?_
  intro u hu
  rw [interior_Ioc] at hu
  rw [(hd u hu).deriv]
  have hgt : 1 < (1 - u) / u := (one_lt_div hu.1).mpr (by linarith [hu.2])
  exact div_pos (by linarith [Real.log_pos hgt]) hlog2

/-- Fano upper bound at ē_E = exp(-J - (3/4) δ d²) < 1/2 (Appendix A.3):
if 0 < e_E ≤ ē_E < 1/2, J ≤ K d², and 2 ≤ r ≤ 1/p_min, then
h₂(e_E) + e_E log₂(r - 1) ≤ (ē_E / ln 2) * (1 + (K + δ) d² + ln(1/p_min)). -/
theorem fano_upper_bound_at_exp {eE J K δ d pmin : ℝ} {r : ℕ}
    (hr : 2 ≤ r) (hpmin : 0 < pmin) (hr_le : (r : ℝ) ≤ 1 / pmin)
    (hδ : 0 < δ) (hJK : J ≤ K * d ^ 2) (heE0 : 0 < eE)
    (heE_le : eE ≤ Real.exp (-J - (3 / 4) * δ * d ^ 2))
    (hbar_lt : Real.exp (-J - (3 / 4) * δ * d ^ 2) < 1 / 2) :
    binaryEntropy eE + eE * Real.logb 2 (r - 1 : ℝ) ≤
      Real.exp (-J - (3 / 4) * δ * d ^ 2) *
        (1 + (K + δ) * d ^ 2 + Real.log (1 / pmin)) / Real.log 2 := by
  set ebar := Real.exp (-J - (3 / 4) * δ * d ^ 2)
  have hebar0 : 0 < ebar := Real.exp_pos _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmono := (fano_strictMono_on_half hr).monotoneOn
  have hstep1 : binaryEntropy eE + eE * Real.logb 2 (r - 1 : ℝ) ≤
      binaryEntropy ebar + ebar * Real.logb 2 (r - 1 : ℝ) :=
    hmono ⟨heE0, heE_le.trans hbar_lt.le⟩ ⟨hebar0, hbar_lt.le⟩ heE_le
  have hbin : binaryEntropy ebar ≤ ebar * (1 - Real.log ebar) / Real.log 2 :=
    binaryEntropy_le hebar0 (by linarith)
  have hlog_ebar : -Real.log ebar = J + (3 / 4) * δ * d ^ 2 := by
    dsimp [ebar]; rw [Real.log_exp]; ring
  have hlog_r : Real.log (r - 1 : ℝ) ≤ Real.log (1 / pmin) := by
    have hr1 : 0 < (r - 1 : ℝ) := by
      have : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr; linarith
    exact Real.log_le_log hr1 (by linarith)
  have hstep2 : binaryEntropy ebar + ebar * Real.logb 2 (r - 1 : ℝ) ≤
      ebar * (1 + (K + δ) * d ^ 2 + Real.log (1 / pmin)) / Real.log 2 := by
    rw [Real.logb]
    have h1 : ebar * (1 - Real.log ebar) / Real.log 2 + ebar * (Real.log (r - 1 : ℝ) / Real.log 2) =
        ebar * (1 + J + (3 / 4) * δ * d ^ 2 + Real.log (r - 1 : ℝ)) / Real.log 2 := by
      rw [show 1 - Real.log ebar = 1 + J + (3 / 4) * δ * d ^ 2 by linarith]; ring
    have h2 : 1 + J + (3 / 4) * δ * d ^ 2 + Real.log (r - 1 : ℝ) ≤
        1 + (K + δ) * d ^ 2 + Real.log (1 / pmin) := by nlinarith [sq_nonneg d]
    have h3 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hebar0.le) hlog2.le
    linarith
  exact hstep1.trans hstep2

/-- Theorem 1(b) exponent-balancing conclusion: for any fixed channel constants,
if C_ch(S) = c₀ S³ / δ(S)² with c₀ sufficiently large, then whenever
d² ≥ C_ch(S) (m + ln(1/p_min)) (with m ≥ 1, S ≥ 1, 0 < δ ≤ 1, 0 < p_min ≤ 1/2),
we have e_B ≥ exp(-J - δ d² / 4), e_E ≤ exp(-J - 3 δ d² / 4) < 1/2, and
H(X|E) < H(X|B), i.e., I_c < 0! -/
theorem theorem1b_exponent_balancing
    {K A₁ A₂ A₃ A₄ A₅ : ℝ}
    (hK : 0 < K) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hA₃ : 0 ≤ A₃) (hA₄ : 0 ≤ A₄) (hA₅ : 0 ≤ A₅) :
    ∃ c₀ > 0, ∀ (S δ d m pmin J eB eE HB HE : ℝ) (r : ℕ),
      1 ≤ S → 0 < δ → δ ≤ 1 → 1 ≤ m → 0 < pmin → pmin ≤ 1 / 2 →
      2 ≤ r → (r : ℝ) ≤ 1 / pmin →
      0 < d → 0 ≤ J → J ≤ K * d ^ 2 →
      c₀ * (S ^ 3 / δ ^ 2) * (m + Real.log (1 / pmin)) ≤ d ^ 2 →
      (pmin / 4) * Real.exp (-J - A₁ * m * S - A₂ * S ^ (3 / 2 : ℝ) * d) ≤ eB →
      eB / Real.log 2 ≤ HB →
      0 < eE →
      eE ≤ Real.exp (-J - δ * d ^ 2 + A₃ * m * Real.log (Real.exp 1 * S) +
          A₄ * Real.log (1 / pmin) + A₅ * Real.log (2 + d)) →
      HE ≤ binaryEntropy eE + eE * Real.logb 2 (r - 1 : ℝ) →
      HE < HB := by
  -- Choose c₀ large enough to absorb every constant
  let c₀ : ℝ := max 64 (max (8 * (A₁ + 4)) (max (64 * A₂ ^ 2)
    (max (8 * (A₃ + A₄ + 2)) (max (256 * A₅ ^ 2) (32 * (K + 2))))))
  refine ⟨c₀, by dsimp [c₀]; positivity, ?_⟩
  intro S δ d m pmin J eB eE HB HE r hS hδ0 hδ1 hm hpmin0 hpmin1 hr hr_le hd hJ0 hJK hd2
    heB hHB heE0 heE hHE
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    linarith
  have hlog_p : Real.log 2 ≤ Real.log (1 / pmin) := by
    have : 2 ≤ 1 / pmin := (le_div_iff₀ hpmin0).mpr (by linarith)
    exact Real.log_le_log (by norm_num) this
  have hlog_p0 : 0 < Real.log (1 / pmin) := lt_of_lt_of_le hlog2 hlog_p
  have hMp : 1 < m + Real.log (1 / pmin) := by linarith
  have hS3_ge : S ≤ S ^ 3 := by
    have hS2 : 1 ≤ S ^ 2 := by nlinarith only [hS]
    nlinarith only [hS, hS2]
  have h1_le_S3 : 1 ≤ S ^ 3 := hS.trans hS3_ge
  have hδd2 : c₀ * (S ^ 3 / δ) * (m + Real.log (1 / pmin)) ≤ δ * d ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hd2 hδ0.le
    have hrew : δ * (c₀ * (S ^ 3 / δ ^ 2) * (m + Real.log (1 / pmin))) =
        c₀ * (S ^ 3 / δ) * (m + Real.log (1 / pmin)) := by field_simp [hδ0.ne']
    linarith only [hmul, hrew]
  have hδ2d2 : c₀ * S ^ 3 * (m + Real.log (1 / pmin)) ≤ δ ^ 2 * d ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hd2 (sq_nonneg δ)
    have hrew : δ ^ 2 * (c₀ * (S ^ 3 / δ ^ 2) * (m + Real.log (1 / pmin))) =
        c₀ * S ^ 3 * (m + Real.log (1 / pmin)) := by field_simp [hδ0.ne']
    linarith only [hmul, hrew]
  have hS_div_δ : S ≤ S ^ 3 / δ := by rw [le_div_iff₀ hδ0]; nlinarith only [hS, hS3_ge, hδ0, hδ1]
  have h1_div_δ : 1 ≤ S ^ 3 / δ := hS.trans hS_div_δ
  have hc0_64 : 64 ≤ c₀ := le_max_left _ _
  have hc0_A1 : 8 * (A₁ + 4) ≤ c₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hc0_A2 : 64 * A₂ ^ 2 ≤ c₀ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hc0_A3 : 8 * (A₃ + A₄ + 2) ≤ c₀ :=
    le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hc0_A5 : 256 * A₅ ^ 2 ≤ c₀ :=
    le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hc0_K : 32 * (K + 2) ≤ c₀ :=
    le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hc0_le_δ2d2 : c₀ ≤ δ ^ 2 * d ^ 2 := by
    have h1 : c₀ * 1 ≤ c₀ * S ^ 3 := mul_le_mul_of_nonneg_left h1_le_S3 (by linarith only [hc0_64])
    have h2 : c₀ * S ^ 3 * 1 ≤ c₀ * S ^ 3 * (m + Real.log (1 / pmin)) :=
      mul_le_mul_of_nonneg_left hMp.le (by positivity)
    linarith only [h1, h2, hδ2d2]
  have hδ2d2_le_d2 : δ ^ 2 * d ^ 2 ≤ d ^ 2 := by
    have hδ2 : δ ^ 2 ≤ 1 := by nlinarith only [hδ0, hδ1]
    have := mul_le_mul_of_nonneg_right hδ2 (sq_nonneg d)
    linarith only [this]
  have hd_ge_2 : 2 ≤ d := by
    have hsq : (2 : ℝ) ^ 2 ≤ d ^ 2 := by linarith only [hc0_64, hc0_le_δ2d2, hδ2d2_le_d2]
    exact le_of_sq_le_sq hsq hd.le
  -- Bound 1: ln(4/pmin) + A₁ m S + A₂ S^(3/2) d ≤ (1/4) δ d²
  have hlog4p : Real.log (4 / pmin) ≤ 3 * Real.log (1 / pmin) := by
    have h4 : (4 : ℝ) / pmin = 4 * (1 / pmin) := by ring
    rw [h4, Real.log_mul (by norm_num) (by positivity)]
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    linarith only [hlog4, hlog_p]
  have hA1_term : Real.log (4 / pmin) + A₁ * m * S ≤ (1 / 8) * δ * d ^ 2 := by
    have h1 : Real.log (4 / pmin) + A₁ * m * S ≤ (A₁ + 4) * S * (m + Real.log (1 / pmin)) := by
      have ha : 3 * Real.log (1 / pmin) ≤ 4 * S * Real.log (1 / pmin) := by
        nlinarith only [hS, hlog_p0]
      have hb : 0 ≤ 4 * S * m := by positivity
      have hc : 0 ≤ A₁ * S * Real.log (1 / pmin) := by positivity
      linarith only [hlog4p, ha, hb, hc]
    have h2 : (A₁ + 4) * S * (m + Real.log (1 / pmin)) ≤
        (c₀ / 8) * (S ^ 3 / δ) * (m + Real.log (1 / pmin)) := by
      have ha : (A₁ + 4) * S ≤ (c₀ / 8) * (S ^ 3 / δ) :=
        mul_le_mul (by linarith only [hc0_A1]) hS_div_δ (by linarith only [hS])
          (by linarith only [hc0_64])
      exact mul_le_mul_of_nonneg_right ha (by linarith only [hMp])
    linarith only [h1, h2, hδd2]
  have hS32_sq : (S ^ (3 / 2 : ℝ)) ^ 2 = S ^ 3 := by
    rw [← Real.rpow_natCast (S ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by linarith only [hS])]
    norm_num
  have hA2_term : A₂ * S ^ (3 / 2 : ℝ) * d ≤ (1 / 8) * δ * d ^ 2 := by
    have hsq : (A₂ * S ^ (3 / 2 : ℝ)) ^ 2 ≤ ((1 / 8) * δ * d) ^ 2 := by
      rw [mul_pow, hS32_sq]
      have h1 : c₀ * S ^ 3 ≤ δ ^ 2 * d ^ 2 := by
        have := mul_le_mul_of_nonneg_left hMp.le (show 0 ≤ c₀ * S ^ 3 by positivity)
        linarith only [this, hδ2d2]
      have h2 : 64 * A₂ ^ 2 * S ^ 3 ≤ c₀ * S ^ 3 :=
        mul_le_mul_of_nonneg_right hc0_A2 (by positivity)
      linarith only [h1, h2]
    have hle : A₂ * S ^ (3 / 2 : ℝ) ≤ (1 / 8) * δ * d :=
      le_of_sq_le_sq hsq (by positivity)
    have := mul_le_mul_of_nonneg_right hle hd.le
    linarith only [this]
  have heB_lb : Real.exp (-J - (1 / 4) * δ * d ^ 2) ≤ eB := by
    have hrew : (pmin / 4) * Real.exp (-J - A₁ * m * S - A₂ * S ^ (3 / 2 : ℝ) * d) =
        Real.exp (-J - Real.log (4 / pmin) - A₁ * m * S - A₂ * S ^ (3 / 2 : ℝ) * d) := by
      have hpos : 0 < 4 / pmin := by positivity
      have hinv : pmin / 4 = Real.exp (-Real.log (4 / pmin)) := by
        rw [Real.exp_neg, Real.exp_log hpos, inv_div]
      rw [hinv, ← Real.exp_add]
      congr 1; ring
    rw [hrew] at heB
    exact (Real.exp_le_exp.mpr (by linarith only [hA1_term, hA2_term])).trans heB
  -- Bound 2: A₃ m ln(e S) + A₄ ln(1/pmin) + A₅ ln(2 + d) ≤ (1/4) δ d²
  have hlog_eS : Real.log (Real.exp 1 * S) ≤ S := by
    rw [Real.log_mul (Real.exp_ne_zero _) (by linarith only [hS]), Real.log_exp]
    have := Real.log_le_sub_one_of_pos (show 0 < S by linarith only [hS])
    linarith only [this]
  have hA34_term : A₃ * m * Real.log (Real.exp 1 * S) + A₄ * Real.log (1 / pmin) ≤
      (1 / 8) * δ * d ^ 2 := by
    have h1 : A₃ * m * Real.log (Real.exp 1 * S) + A₄ * Real.log (1 / pmin) ≤
        (A₃ + A₄ + 2) * S * (m + Real.log (1 / pmin)) := by
      have hmS : A₃ * m * Real.log (Real.exp 1 * S) ≤ A₃ * m * S :=
        mul_le_mul_of_nonneg_left hlog_eS (by positivity)
      have hA4 : A₄ * Real.log (1 / pmin) ≤ A₄ * S * Real.log (1 / pmin) := by
        have := mul_le_mul_of_nonneg_left hS (show 0 ≤ A₄ * Real.log (1 / pmin) by positivity)
        linarith only [this]
      have hrem : 0 ≤ A₃ * S * Real.log (1 / pmin) + A₄ * S * m + 2 * S * (m + Real.log (1 / pmin)) := by
        positivity
      linarith only [hmS, hA4, hrem]
    have h2 : (A₃ + A₄ + 2) * S * (m + Real.log (1 / pmin)) ≤
        (c₀ / 8) * (S ^ 3 / δ) * (m + Real.log (1 / pmin)) := by
      have ha : (A₃ + A₄ + 2) * S ≤ (c₀ / 8) * (S ^ 3 / δ) :=
        mul_le_mul (by linarith only [hc0_A3]) hS_div_δ (by linarith only [hS])
          (by linarith only [hc0_64])
      exact mul_le_mul_of_nonneg_right ha (by linarith only [hMp])
    linarith only [h1, h2, hδd2]
  have hA5_term : A₅ * Real.log (2 + d) ≤ (1 / 8) * δ * d ^ 2 := by
    have hlog2d : Real.log (2 + d) ≤ 2 * d := by
      have := Real.log_le_sub_one_of_pos (show 0 < 2 + d by linarith only [hd])
      linarith only [this, hd_ge_2]
    have hsq : (2 * A₅) ^ 2 ≤ ((1 / 8) * δ * d) ^ 2 := by
      linarith only [hc0_A5, hc0_le_δ2d2]
    have hle : 2 * A₅ ≤ (1 / 8) * δ * d := le_of_sq_le_sq hsq (by positivity)
    have h1 : A₅ * Real.log (2 + d) ≤ (2 * A₅) * d := by
      have := mul_le_mul_of_nonneg_left hlog2d hA₅
      linarith only [this]
    have h2 := mul_le_mul_of_nonneg_right hle hd.le
    linarith only [h1, h2]
  have heE_ub : eE ≤ Real.exp (-J - (3 / 4) * δ * d ^ 2) :=
    heE.trans (Real.exp_le_exp.mpr (by linarith only [hA34_term, hA5_term]))
  -- Show ē_E = exp(-J - (3/4) δ d²) < 1/2
  have hδd2_ge : c₀ ≤ δ * d ^ 2 := by
    have h1 : δ ^ 2 * d ^ 2 ≤ δ * d ^ 2 := by
      have := mul_le_mul_of_nonneg_right hδ1 (mul_nonneg hδ0.le (sq_nonneg d))
      linarith only [this]
    linarith only [hc0_le_δ2d2, h1]
  have hbar_lt : Real.exp (-J - (3 / 4) * δ * d ^ 2) < 1 / 2 := by
    have h1 : Real.log 2 < J + (3 / 4) * δ * d ^ 2 := by linarith only [hlog2_lt1, hJ0, hc0_64, hδd2_ge]
    have h2 : Real.exp (-J - (3 / 4) * δ * d ^ 2) < Real.exp (-Real.log 2) :=
      Real.exp_lt_exp.mpr (by linarith only [h1])
    rw [Real.exp_neg, Real.exp_log (by norm_num), ← one_div] at h2
    exact h2
  -- Apply Fano bound at ē_E
  have hFano := fano_upper_bound_at_exp hr hpmin0 hr_le hδ0 hJK heE0 heE_ub hbar_lt
  have hHE_ub : HE ≤ Real.exp (-J - (3 / 4) * δ * d ^ 2) *
      (1 + (K + δ) * d ^ 2 + Real.log (1 / pmin)) / Real.log 2 := hHE.trans hFano
  -- Finally show 1 + (K + δ) d² + ln(1/pmin) < exp((1/2) δ d²)
  set u := 1 + (K + δ) * d ^ 2 + Real.log (1 / pmin)
  have hu0 : 0 < u := by dsimp [u]; positivity
  have hlu_lt : Real.log u < (1 / 2) * δ * d ^ 2 := by
    set α := δ / (4 * (K + 2))
    have hα0 : 0 < α := by dsimp [α]; positivity
    have hsplit : Real.log u = Real.log (α * u) + Real.log (α⁻¹) := by
      rw [← Real.log_mul (mul_pos hα0 hu0).ne' (inv_pos.mpr hα0).ne']
      congr 1; field_simp [hα0.ne']
    have h1 : Real.log (α * u) ≤ α * u - 1 := Real.log_le_sub_one_of_pos (mul_pos hα0 hu0)
    have h2 : Real.log (α⁻¹) ≤ α⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hα0)
    have hαu : α * u ≤ (1 / 4) * δ * d ^ 2 := by
      have h1p : 1 + Real.log (1 / pmin) ≤ d ^ 2 := by
        have ha : 1 * (m + Real.log (1 / pmin)) ≤ (c₀ * S ^ 3) * (m + Real.log (1 / pmin)) :=
          mul_le_mul_of_nonneg_right (by nlinarith only [hc0_64, h1_le_S3]) (by linarith only [hMp])
        linarith only [hm, ha, hδ2d2, hδ2d2_le_d2]
      have hu_le : u ≤ (K + 2) * d ^ 2 := by
        have hδd : δ * d ^ 2 ≤ 1 * d ^ 2 := mul_le_mul_of_nonneg_right hδ1 (sq_nonneg d)
        dsimp [u]; linarith only [h1p, hδd]
      have hmul := mul_le_mul_of_nonneg_left hu_le hα0.le
      have hrew : α * ((K + 2) * d ^ 2) = (1 / 4) * δ * d ^ 2 := by
        dsimp [α]; field_simp [(show K + 2 ≠ 0 by positivity)]
      linarith only [hmul, hrew]
    have hαinv : α⁻¹ ≤ (1 / 4) * δ * d ^ 2 := by
      have hrew : α⁻¹ = 4 * (K + 2) / δ := by dsimp [α]; rw [inv_div]
      rw [hrew, div_le_iff₀ hδ0]
      have hrew2 : 1 / 4 * δ * d ^ 2 * δ = (1 / 4) * (δ ^ 2 * d ^ 2) := by ring
      linarith only [hc0_64, hc0_K, hc0_le_δ2d2, hrew2]
    linarith only [hsplit, h1, h2, hαu, hαinv]
  have hu_lt_exp : u < Real.exp ((1 / 2) * δ * d ^ 2) := by
    rw [← Real.exp_log hu0]
    exact Real.exp_lt_exp.mpr hlu_lt
  have hstrict : Real.exp (-J - (3 / 4) * δ * d ^ 2) * u <
      Real.exp (-J - (1 / 4) * δ * d ^ 2) := by
    have hmul := mul_lt_mul_of_pos_left hu_lt_exp (Real.exp_pos (-J - (3 / 4) * δ * d ^ 2))
    rw [← Real.exp_add] at hmul
    convert hmul using 2
    ring
  have hHB_lb : Real.exp (-J - (1 / 4) * δ * d ^ 2) / Real.log 2 ≤ HB :=
    (div_le_div_of_nonneg_right heB_lb hlog2.le).trans hHB
  have hdiv := div_lt_div_of_pos_right hstrict hlog2
  linarith

/-- Corollary 1: unboundedly growing squeezing S(d). If S(d) ≥ 1 and
S(d)^p / (d² / (m + ln(1/p_min))) → 0 as d → ∞ (p = 11 at boundary, p = 9 strictly inside),
then for any C > 0, d² ≥ C * S(d)^p * (m + ln(1/p_min)) holds for all sufficiently large d. -/
theorem corollary1_unbounded_squeezing {p : ℕ} {C M : ℝ} (hC : 0 < C) (hM : 0 < M)
    {S : ℝ → ℝ} (hS_littleo : Tendsto (fun d : ℝ => S d ^ p / (d ^ 2 / M)) atTop (𝓝 0)) :
    ∃ d₀ > 0, ∀ d ≥ d₀, C * S d ^ p * M ≤ d ^ 2 := by
  have hev := hS_littleo.eventually (eventually_lt_nhds (inv_pos.mpr hC))
  rcases Filter.eventually_atTop.mp hev with ⟨d₁, hd₁⟩
  refine ⟨max d₁ 1, by positivity, fun d hd => ?_⟩
  have hd0 : 0 < d := lt_of_lt_of_le one_pos (le_trans (le_max_right d₁ 1) hd)
  have hlt : S d ^ p / (d ^ 2 / M) < C⁻¹ := hd₁ d (le_trans (le_max_left d₁ 1) hd)
  have hpos : 0 < d ^ 2 / M := div_pos (sq_pos_of_pos hd0) hM
  have h1 : S d ^ p < C⁻¹ * (d ^ 2 / M) := (div_lt_iff₀ hpos).mp hlt
  have h2 := mul_lt_mul_of_pos_left h1 hC
  rw [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul] at h2
  have h3 := mul_lt_mul_of_pos_right h2 hM
  rw [div_mul_cancel₀ _ hM.ne'] at h3
  exact h3.le

end
end InfoTheory.PaperProofs.BosonicGaussianMixtureThresholds
