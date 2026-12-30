import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GeomAndShortening
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.CitedInputs
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianPackingAchievability

/-!
# Theorem 1 and Corollary 1: Cone-Conditioned Pair-Energy Equivalence and Expurgated Branch Coverage

Proves:
- Exact algebraic identities in Theorem 1:
  - `cone_denom_pos`: `2 * sMax F R P - 4 * F / P > 0` on `[0, P/4]`.
  - `pair_saddle_identity`: `(y₀ - √P)²/2 + (ρ₀² - 1 - ln(ρ₀²))/2 = (P/4)(1 - cos θ) + ln(sin α)`.
  - `gamma0_exact_identity`: `γ₀ / sin² α = 1 - F̃ s / (2 s - d)`.
  - `muP_gt_muUniv`, `psiP_ge_psiUniv`: `ψ_P(F, R) ≥ ψ(F, R) > F(F+R)/(3F+4R) > F/4`.
  - `Fstar_bounds`: `0 < F_*(R) < min((1 + √5) R, 2)` strictly for all `R > 0`.
  - `psiUniv_eq_top_of_ge_two`: `F ≥ 2 → ψ(F, R) = ⊤`.
- **Theorem 1** (`theorem1_cone_pair_energy`):
  Both `F⁻` and `F⁺` satisfy `0 ≤ F± ≤ P/4` and
  `G±(R, P) ≤ F±(R, P) ≤ G±(R, P) + (R - ψ_P(F±, R))_+ ≤ G±(R, P) + (R - ψ(F±, R))_+`,
  with unconditional equality `G± = F±` whenever `ψ_P(F±, R) ≥ R`, whenever `F± ≥ F_*(R)`,
  and in particular whenever `F± ≥ 2`.
- **Corollary 1** (`corollary1_branch_coverage`):
  Initial interval `(0, R_cert(P)]` on `(0, R_x(P)]`, global `t`-parametrization proving
  existence and uniqueness of `P_cone > 0` with `R_cert(P) = R_x(P) ↔ P ≤ P_cone`,
  uniform ceiling `0 ≤ R_x(P) - R_cert(P) < ln 2` for every `P > 0`, and exact limit
  `lim_{P → ∞} (R_x(P) - R_cert(P)) = ln 2`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

open InfoTheory InfoTheory.Problems.AwgnReliabilityLowRate

/-! ### Exact Algebraic & Analytic Lemmas for Theorem 1 -/

/-- Denominator positivity: `2 * sMax F R P - 4 * F / P > 0` for all `P > 0`, `R > 0`, `F ∈ [0, P/4]`. -/
lemma cone_denom_pos {P R F : ℝ} (hP : 0 < P) (hR : 0 < R) (hF0 : 0 ≤ F) (hFP : F ≤ P / 4) :
    0 < 2 * sMax F R P - 4 * F / P := by
  unfold sMax
  have hd_le1 : 4 * F / P ≤ 1 := by rw [div_le_one hP]; linarith
  have hd_nn : 0 ≤ 4 * F / P := by positivity
  split_ifs with h
  · set x := 4 * (F + R) / P with hx
    have hx_le1 : x ≤ 1 := by rw [hx, div_le_one hP]; exact h
    have hx_gt_d : 4 * F / P < x := by
      rw [hx, div_lt_div_iff_of_pos_right hP]; linarith
    have hs_ge_x : x ≤ x * (2 - x) := by nlinarith
    nlinarith
  · linarith

/-- `sMax F R P` is strictly positive for `P > 0`, `R > 0`, `F ≥ 0`. -/
lemma sMax_pos {P R F : ℝ} (hP : 0 < P) (hR : 0 < R) (hF0 : 0 ≤ F) :
    0 < sMax F R P := by
  unfold sMax
  split_ifs with h
  · have hx0 : 0 < 4 * (F + R) / P := by positivity
    have hx1 : 4 * (F + R) / P ≤ 1 := by rw [div_le_one hP]; exact h
    nlinarith
  · norm_num

/-- `sMax F R P < 8 * (F + R) / P` strictly for all `P > 0`, `R > 0`, `F ≥ 0`. -/
lemma sMax_lt_eight {P R F : ℝ} (hP : 0 < P) (hR : 0 < R) (hF0 : 0 ≤ F) :
    sMax F R P < 8 * (F + R) / P := by
  unfold sMax
  split_ifs with h
  · set x := 4 * (F + R) / P
    have hx0 : 0 < x := by positivity
    have h8 : 8 * (F + R) / P = 2 * x := by ring
    rw [h8]; nlinarith
  · push Not at h
    have : 1 < 4 * (F + R) / P := by rw [one_lt_div hP]; exact h
    have : 8 * (F + R) / P = 2 * (4 * (F + R) / P) := by ring
    linarith

/-- Strict domination `F / 2 < muUniv F R < muP F R P` for `F ∈ (0, P/4]`. -/
lemma muP_gt_muUniv {P R F : ℝ} (hP : 0 < P) (hR : 0 < R) (hF0 : 0 < F) (hFP : F ≤ P / 4) :
    F / 2 < muUniv F R ∧ muUniv F R < muP F R P := by
  constructor
  · unfold muUniv
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
    nlinarith
  · unfold muUniv muP
    have hden := cone_denom_pos hP hR hF0.le hFP
    have hs_lt := sMax_lt_eight hP hR hF0.le
    rw [div_lt_div_iff₀ (by linarith) hden]
    have hid : (3 * F + 4 * R) * (F * sMax F R P) -
        2 * F * (F + R) * (2 * sMax F R P - 4 * F / P) =
        F ^ 2 * (8 * (F + R) / P - sMax F R P) := by ring
    have hpos : 0 < F ^ 2 * (8 * (F + R) / P - sMax F R P) := by
      have : 0 < 8 * (F + R) / P - sMax F R P := by linarith
      positivity
    linarith

/-- Elementary logarithm inequality: `u / 2 < -(1/2) * log (1 - u)` for `u ∈ (0, 1)`. -/
lemma half_lt_neg_half_log_one_sub {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    u / 2 < -(1 / 2 : ℝ) * Real.log (1 - u) := by
  have hpos : 0 < 1 - u := by linarith
  have hne : 1 - u ≠ 1 := by linarith
  have hlog : Real.log (1 - u) < (1 - u) - 1 := Real.log_lt_sub_one_of_pos hpos hne
  linarith

/-- `psiP F R P ≥ psiUniv F R > F(F+R)/(3F+4R) > F/4` (with `psiP > psiUniv` when `muP < 1`). -/
lemma psiP_ge_psiUniv {P R F : ℝ} (hP : 0 < P) (hR : 0 < R) (hF0 : 0 < F) (hFP : F ≤ P / 4) :
    psiUniv F R ≤ psiP F R P ∧
    (muP F R P < 1 → psiUniv F R < psiP F R P) ∧
    ((F * (F + R) / (3 * F + 4 * R) : ℝ) : EReal) < psiUniv F R ∧
    F / 4 < F * (F + R) / (3 * F + 4 * R) := by
  have hmu := muP_gt_muUniv hP hR hF0 hFP
  have hmuU_pos : 0 < muUniv F R := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold psiUniv psiP
    split_ifs with h1 h2
    · exact EReal.coe_le_coe_iff.mpr (by
        have := Real.log_lt_log (by linarith) (by linarith : 1 - muP F R P < 1 - muUniv F R)
        linarith)
    · exact le_top
    · exfalso; linarith
    · exact le_rfl
  · intro hlt1
    unfold psiUniv psiP
    have hlt2 : muUniv F R < 1 := lt_trans hmu.2 hlt1
    simp only [hlt1, hlt2, ite_true]
    exact EReal.coe_lt_coe_iff.mpr (by
      have := Real.log_lt_log (by linarith) (by linarith : 1 - muP F R P < 1 - muUniv F R)
      linarith)
  · unfold psiUniv
    split_ifs with h1
    · exact EReal.coe_lt_coe_iff.mpr (by
        have h := half_lt_neg_half_log_one_sub hmuU_pos h1
        have hrew : muUniv F R / 2 = F * (F + R) / (3 * F + 4 * R) := by unfold muUniv; ring
        linarith)
    · exact EReal.coe_lt_top _
  · have hrew : muUniv F R / 2 = F * (F + R) / (3 * F + 4 * R) := by unfold muUniv; ring
    linarith

/-- `coneGapP F R P ≤ coneGapUniv F R` for `F ∈ [0, P/4]`. -/
lemma coneGapP_le_coneGapUniv {P R F : ℝ} (hP : 0 < P) (hR : 0 < R) (hF0 : 0 ≤ F) (hFP : F ≤ P / 4) :
    coneGapP F R P ≤ coneGapUniv F R := by
  rcases hF0.eq_or_lt with rfl | hFpos
  · unfold coneGapP coneGapUniv muP muUniv
    simp [hR.le]
  · have hmu := (muP_gt_muUniv hP hR hFpos hFP).2
    unfold coneGapP coneGapUniv
    split_ifs with h1 h2
    · apply max_le_max_right 0
      have := Real.log_lt_log (by linarith) (by linarith : 1 - muP F R P < 1 - muUniv F R)
      linarith
    · exfalso; linarith
    · exact le_max_right _ _
    · exact le_rfl

/-- `coneGapP F R P = 0 ↔ (R : EReal) ≤ psiP F R P`. -/
lemma coneGapP_eq_zero_iff {P R F : ℝ} :
    coneGapP F R P = 0 ↔ (R : EReal) ≤ psiP F R P := by
  unfold coneGapP psiP
  split_ifs with h
  · rw [max_eq_right_iff, EReal.coe_le_coe_iff]
    constructor <;> intro h1 <;> linarith
  · simp

/-- Exact single-pair saddle-point exponent identity (eq. `eq:pair-saddle-id`). -/
lemma pair_saddle_identity {P θ : ℝ} (hP : 0 < P) :
    let y0 := Real.sqrt P * (Real.cos (θ / 2)) ^ 2
    let rho0sq := 1 + P / 4 * (Real.sin θ) ^ 2
    let sinAsq := 1 / rho0sq
    (y0 - Real.sqrt P) ^ 2 / 2 + (rho0sq - 1 - Real.log rho0sq) / 2 =
      P / 4 * (1 - Real.cos θ) + (1 / 2 : ℝ) * Real.log sinAsq := by
  intro y0 rho0sq sinAsq
  have hlog : Real.log sinAsq = -Real.log rho0sq := by
    simp only [sinAsq, one_div, Real.log_inv]
  rw [hlog]
  have hsin_double : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have := Real.sin_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    exact this
  have hcos_double : 1 - Real.cos θ = 2 * (Real.sin (θ / 2)) ^ 2 := by
    have := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    have hpyth := Real.sin_sq_add_cos_sq (θ / 2)
    linarith
  have hpyth := Real.sin_sq_add_cos_sq (θ / 2)
  have hcos2 : Real.cos (θ / 2) ^ 2 = 1 - Real.sin (θ / 2) ^ 2 := by linarith
  have hy : y0 - Real.sqrt P = -Real.sqrt P * (Real.sin (θ / 2)) ^ 2 := by
    simp only [y0, hcos2]; ring
  rw [hy, hcos_double]
  have hsqP : (Real.sqrt P) ^ 2 = P := Real.sq_sqrt hP.le
  simp only [rho0sq, hsin_double]
  have halg : (-Real.sqrt P * Real.sin (θ / 2) ^ 2) ^ 2 = P * Real.sin (θ / 2) ^ 4 := by
    calc (-Real.sqrt P * Real.sin (θ / 2) ^ 2) ^ 2
        = (Real.sqrt P) ^ 2 * Real.sin (θ / 2) ^ 4 := by ring
      _ = P * Real.sin (θ / 2) ^ 4 := by rw [hsqP]
  rw [halg]
  have hcs : (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) ^ 2 =
      4 * Real.sin (θ / 2) ^ 2 * (1 - Real.sin (θ / 2) ^ 2) := by
    calc (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) ^ 2
        = 4 * Real.sin (θ / 2) ^ 2 * Real.cos (θ / 2) ^ 2 := by ring
      _ = 4 * Real.sin (θ / 2) ^ 2 * (1 - Real.sin (θ / 2) ^ 2) := by rw [hcos2]
  rw [hcs]; ring

/-- Exact two-cap overlap ratio identity (eq. `eq:gamma0-exact`). -/
lemma gamma0_exact_identity {P s d : ℝ} (hP : 0 < P) (hs : 0 < s) (hden : 2 * s - d ≠ 0) :
    let Ftilde := P / 4 * d
    let sinAsq := 1 / (1 + P / 4 * s)
    let cosAsq := P / 4 * s * sinAsq
    let cosPsiHalfSq := (2 * s - d) / (2 * s)
    let gamma0 := 1 - cosAsq / cosPsiHalfSq
    gamma0 / sinAsq = 1 - Ftilde * s / (2 * s - d) := by
  intro Ftilde sinAsq cosAsq cosPsiHalfSq gamma0
  have h1Ps : 0 < 1 + P / 4 * s := by positivity
  simp only [gamma0, cosAsq, cosPsiHalfSq, sinAsq, Ftilde]
  have hden' : s * 2 - d ≠ 0 := by intro h; apply hden; linarith
  field_simp [h1Ps.ne', hs.ne', hden, hden']
  ring

/-- Universal threshold `F_*(R)` satisfies `0 < F_*(R) < min((1 + √5) R, 2)` for all `R > 0`. -/
lemma Fstar_bounds {R : ℝ} (hR : 0 < R) :
    0 < Fstar R ∧ Fstar R < (1 + Real.sqrt 5) * R ∧ Fstar R < 2 := by
  unfold Fstar
  set η := 1 - Real.exp (-2 * R) with hη
  have hη0 : 0 < η := by
    rw [hη]; have : Real.exp (-2 * R) < 1 := Real.exp_lt_one_iff.mpr (by linarith); linarith
  have hη1 : η < 1 := by rw [hη]; linarith [Real.exp_pos (-2 * R)]
  have hη2R : η < 2 * R := by
    rw [hη]
    have h1 := Real.add_one_lt_exp (show (-2 * R : ℝ) ≠ 0 by linarith)
    linarith
  set D := (3 * η - 2 * R) ^ 2 + 32 * R * η with hD
  have hDpos : 0 < D := by positivity
  have hsqrt_gt : |3 * η - 2 * R| < Real.sqrt D := by
    rw [Real.lt_sqrt (abs_nonneg _), sq_abs, hD]; nlinarith
  have hFstar_pos : 0 < (3 * η - 2 * R + Real.sqrt D) / 4 := by
    have := neg_abs_le (3 * η - 2 * R)
    linarith
  have hroot_lt : ∀ B : ℝ, 0 < B → 0 < 2 * B ^ 2 - (3 * η - 2 * R) * B - 4 * R * η →
      (3 * η - 2 * R + Real.sqrt D) / 4 < B := by
    intro B hB hpB
    have h1 : Real.sqrt D < 4 * B - (3 * η - 2 * R) := by
      have hrhs_pos : 0 < 4 * B - (3 * η - 2 * R) := by
        by_contra hle; push Not at hle; nlinarith
      rw [Real.sqrt_lt' hrhs_pos, hD]
      nlinarith
    linarith
  refine ⟨hFstar_pos, ?_, ?_⟩
  · set B := (1 + Real.sqrt 5) * R
    have hB : 0 < B := by positivity
    apply hroot_lt B hB
    have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hval : 2 * B ^ 2 + 2 * R * B = 2 * R * (3 * B + 4 * R) := by
      have h1 : B ^ 2 = (6 + 2 * Real.sqrt 5) * R ^ 2 := by
        simp only [B]; nlinarith [hsq5]
      have h2 : 2 * B ^ 2 + 2 * R * B = (14 + 6 * Real.sqrt 5) * R ^ 2 := by
        rw [h1]; simp only [B]; ring
      have h3 : 2 * R * (3 * B + 4 * R) = (14 + 6 * Real.sqrt 5) * R ^ 2 := by
        simp only [B]; ring
      linarith
    have hpos34 : 0 < 3 * B + 4 * R := by positivity
    nlinarith
  · apply hroot_lt 2 (by norm_num)
    nlinarith

/-- `F ≥ F_*(R)` implies `(R : EReal) ≤ psiUniv F R` (and `coneGapUniv F R = 0`). -/
lemma psiUniv_ge_of_ge_Fstar {R F : ℝ} (hR : 0 < R) (hF : Fstar R ≤ F) :
    (R : EReal) ≤ psiUniv F R ∧ coneGapUniv F R = 0 := by
  have hF0 : 0 < F := lt_of_lt_of_le (Fstar_bounds hR).1 hF
  set η := 1 - Real.exp (-2 * R) with hη
  have hquad : 0 ≤ 2 * F ^ 2 - (3 * η - 2 * R) * F - 4 * R * η := by
    unfold Fstar at hF
    set D := (3 * η - 2 * R) ^ 2 + 32 * R * η
    have h1 : Real.sqrt D ≤ 4 * F - (3 * η - 2 * R) := by linarith
    have hD_nn : 0 ≤ D := by
      have hη0 : 0 < η := by
        rw [hη]; have : Real.exp (-2 * R) < 1 := Real.exp_lt_one_iff.mpr (by linarith); linarith
      positivity
    have hsq : D ≤ (4 * F - (3 * η - 2 * R)) ^ 2 := by
      calc D = (Real.sqrt D) ^ 2 := (Real.sq_sqrt hD_nn).symm
        _ ≤ (4 * F - (3 * η - 2 * R)) ^ 2 := by nlinarith [Real.sqrt_nonneg D]
    nlinarith
  have hmu_ge : η ≤ muUniv F R := by
    unfold muUniv
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  unfold psiUniv coneGapUniv
  split_ifs with hlt
  · have h1m : 1 - muUniv F R ≤ Real.exp (-2 * R) := by linarith
    have hlog : Real.log (1 - muUniv F R) ≤ -2 * R := by
      calc Real.log (1 - muUniv F R) ≤ Real.log (Real.exp (-2 * R)) :=
            Real.log_le_log (by linarith) h1m
        _ = -2 * R := Real.log_exp _
    exact ⟨EReal.coe_le_coe_iff.mpr (by linarith), max_eq_right (by linarith)⟩
  · exact ⟨le_top, rfl⟩

/-- Universal saturation: `F ≥ 2` implies `psiUniv F R = ⊤` for all `R > 0`. -/
lemma psiUniv_eq_top_of_ge_two {R F : ℝ} (hR : 0 < R) (hF : 2 ≤ F) :
    psiUniv F R = ⊤ ∧ coneGapUniv F R = 0 := by
  have hmu : 1 ≤ muUniv F R := by
    unfold muUniv
    rw [one_le_div (by positivity)]
    nlinarith
  unfold psiUniv coneGapUniv
  simp [not_lt.mpr hmu]

/-- Strict monotonicity of `F ↦ muP F R P` on `[0, P/4]`. -/
lemma muP_mono_F {P R F₁ F₂ : ℝ} (hP : 0 < P) (hR : 0 < R)
    (hF₁ : 0 ≤ F₁) (hF₁₂ : F₁ < F₂) (hF₂ : F₂ ≤ P / 4) :
    muP F₁ R P < muP F₂ R P := by
  have hden1 := cone_denom_pos hP hR hF₁ (hF₁₂.le.trans hF₂)
  have hden2 := cone_denom_pos hP hR (hF₁.trans hF₁₂.le) hF₂
  have hs1 := sMax_pos hP hR hF₁
  have hs2 := sMax_pos hP hR (hF₁.trans hF₁₂.le)
  have hratio : (4 * F₁ / P) / sMax F₁ R P < (4 * F₂ / P) / sMax F₂ R P := by
    set c := 4 * R / P with hc
    have hc0 : 0 < c := by positivity
    set x₁ := 4 * (F₁ + R) / P with hx₁
    set x₂ := 4 * (F₂ + R) / P with hx₂
    have hx₁₂ : x₁ < x₂ := by rw [hx₁, hx₂, div_lt_div_iff_of_pos_right hP]; linarith
    have hx₁c : c ≤ x₁ := by rw [hc, hx₁, div_le_div_iff_of_pos_right hP]; linarith
    have h4F1 : 4 * F₁ / P = x₁ - c := by rw [hx₁, hc]; ring
    have h4F2 : 4 * F₂ / P = x₂ - c := by rw [hx₂, hc]; ring
    unfold sMax
    split_ifs with h1 h2
    · have hx2_le1 : x₂ ≤ 1 := by rw [hx₂, div_le_one hP]; exact h2
      have hx1_pos : 0 < x₁ := lt_of_lt_of_le hc0 hx₁c
      have hx2_pos : 0 < x₂ := lt_trans hx1_pos hx₁₂
      rw [h4F1, h4F2, div_lt_div_iff₀ (by nlinarith) (by nlinarith)]
      have hid : (x₂ - c) * (x₁ * (2 - x₁)) - (x₁ - c) * (x₂ * (2 - x₂)) =
          (x₂ - x₁) * (x₁ * x₂ + c * (2 - x₁ - x₂)) := by ring
      have hterm : 0 < x₁ * x₂ + c * (2 - x₁ - x₂) := by
        have h2x : 0 < 2 - x₁ - x₂ := by linarith
        have h1' : 0 < x₁ * x₂ := mul_pos hx1_pos hx2_pos
        have h2' : 0 < c * (2 - x₁ - x₂) := mul_pos hc0 h2x
        linarith
      have hpos : 0 < (x₂ - x₁) * (x₁ * x₂ + c * (2 - x₁ - x₂)) := mul_pos (by linarith) hterm
      linarith
    · have hx1_le1 : x₁ ≤ 1 := by rw [hx₁, div_le_one hP]; exact h1
      have hx1_pos : 0 < x₁ := lt_of_lt_of_le hc0 hx₁c
      have hx2_gt1 : 1 < x₂ := by push Not at h2; rw [hx₂, one_lt_div hP]; exact h2
      have hsx1 : 0 < x₁ * (2 - x₁) := by nlinarith
      rw [h4F1, h4F2, div_one, div_lt_iff₀ hsx1]
      have hstep : x₁ - c ≤ (1 - c) * (x₁ * (2 - x₁)) := by
        have : (1 - c) * (x₁ * (2 - x₁)) - (x₁ - c) =
            x₁ * (1 - x₁) + c * (1 - x₁) ^ 2 := by ring
        nlinarith [sq_nonneg (1 - x₁)]
      have hlt2 : (1 - c) * (x₁ * (2 - x₁)) < (x₂ - c) * (x₁ * (2 - x₁)) :=
        mul_lt_mul_of_pos_right (by linarith) hsx1
      linarith
    · exfalso; push Not at h1; linarith
    · rw [div_one, div_one, div_lt_div_iff_of_pos_right hP]; linarith
  unfold muP
  have hrew1 : F₁ * sMax F₁ R P / (2 * sMax F₁ R P - 4 * F₁ / P) =
      F₁ / (2 - (4 * F₁ / P) / sMax F₁ R P) := by field_simp [hs1.ne', hden1.ne']
  have hrew2 : F₂ * sMax F₂ R P / (2 * sMax F₂ R P - 4 * F₂ / P) =
      F₂ / (2 - (4 * F₂ / P) / sMax F₂ R P) := by field_simp [hs2.ne', hden2.ne']
  rw [hrew1, hrew2]
  have hd1 : 0 < 2 - (4 * F₁ / P) / sMax F₁ R P := by
    have : 2 - (4 * F₁ / P) / sMax F₁ R P = (2 * sMax F₁ R P - 4 * F₁ / P) / sMax F₁ R P := by
      field_simp [hs1.ne']
    rw [this]; exact div_pos hden1 hs1
  have hd2 : 0 < 2 - (4 * F₂ / P) / sMax F₂ R P := by
    have : 2 - (4 * F₂ / P) / sMax F₂ R P = (2 * sMax F₂ R P - 4 * F₂ / P) / sMax F₂ R P := by
      field_simp [hs2.ne']
    rw [this]; exact div_pos hden2 hs2
  rw [div_lt_div_iff₀ hd1 hd2]
  nlinarith

lemma muP_mono_F_le {P R F₁ F₂ : ℝ} (hP : 0 < P) (hR : 0 < R)
    (hF₁ : 0 ≤ F₁) (hF₁₂ : F₁ ≤ F₂) (hF₂ : F₂ ≤ P / 4) :
    muP F₁ R P ≤ muP F₂ R P := by
  rcases hF₁₂.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (muP_mono_F hP hR hF₁ hlt hF₂).le

/-- `muP F R P` is nonincreasing in `R` (since `sMax` is nondecreasing in `R`). -/
lemma muP_anti_R {P F R₁ R₂ : ℝ} (hP : 0 < P) (hF0 : 0 ≤ F) (hFP : F ≤ P / 4)
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ ≤ R₂) :
    muP F R₂ P ≤ muP F R₁ P := by
  have hs_le : sMax F R₁ P ≤ sMax F R₂ P := by
    unfold sMax
    split_ifs with h1 h2
    · set x₁ := 4 * (F + R₁) / P
      set x₂ := 4 * (F + R₂) / P
      have hx₁₂ : x₁ ≤ x₂ := div_le_div_of_nonneg_right (by linarith) hP.le
      have hx2_le1 : x₂ ≤ 1 := (div_le_one hP).mpr h2
      nlinarith
    · set x₁ := 4 * (F + R₁) / P
      nlinarith [sq_nonneg (x₁ - 1)]
    · exfalso; linarith
    · exact le_rfl
  unfold muP
  have hden1 := cone_denom_pos hP hR₁ hF0 hFP
  have hden2 := cone_denom_pos hP (lt_of_lt_of_le hR₁ hR₁₂) hF0 hFP
  rw [div_le_div_iff₀ hden2 hden1]
  have hid : F * sMax F R₁ P * (2 * sMax F R₂ P - 4 * F / P) -
      F * sMax F R₂ P * (2 * sMax F R₁ P - 4 * F / P) =
      (4 * F ^ 2 / P) * (sMax F R₂ P - sMax F R₁ P) := by ring
  have hnn : 0 ≤ (4 * F ^ 2 / P) * (sMax F R₂ P - sMax F R₁ P) := by
    have : 0 ≤ sMax F R₂ P - sMax F R₁ P := by linarith
    positivity
  linarith

/-- Joint continuity of `(F, r) ↦ muP F r P` on `[0, P/4] × (0, ∞)`. -/
lemma continuousOn_muP {P : ℝ} (hP : 0 < P) :
    ContinuousOn (fun p : ℝ × ℝ => muP p.1 p.2 P) (Set.Icc 0 (P / 4) ×ˢ Set.Ioi 0) := by
  have hs_cont : Continuous (fun p : ℝ × ℝ => sMax p.1 p.2 P) := by
    have heq : (fun p : ℝ × ℝ => sMax p.1 p.2 P) =
        fun p => let x := min (4 * (p.1 + p.2) / P) 1; x * (2 - x) := by
      ext ⟨F, r⟩
      unfold sMax
      split_ifs with h
      · have : 4 * (F + r) / P ≤ 1 := (div_le_one hP).mpr h
        simp [min_eq_left this]
      · push Not at h
        have : 1 ≤ 4 * (F + r) / P := (one_le_div hP).mpr h.le
        simp [min_eq_right this]; norm_num
    rw [heq]
    fun_prop
  unfold muP
  refine ContinuousOn.div (continuous_fst.continuousOn.mul hs_cont.continuousOn) ?_ ?_
  · exact (continuousOn_const.mul hs_cont.continuousOn).sub
      ((continuousOn_const.mul continuous_fst.continuousOn).div_const P)
  · intro p hp
    exact (cone_denom_pos hP hp.2 hp.1.1 hp.1.2).ne'

/-! ### Helper: Bounds on `Gn` and `Fn` -/

/-- The exact-message-count spherical energy has a positive infimum. -/
lemma smin_pos_rate {n : ℕ} {R P : ℝ} (hn : 1 ≤ n) (hR : 0 < R) (hP : 0 < P) :
    0 < Smin n (Mn n R) P := by
  have hM2 : 2 ≤ Mn n R := InfoTheory.PaperProofs.AwgnReliabilityFinite.two_le_ceil_exp hn hR
  have hlb : Real.exp (-(n : ℝ) * P / 2) ≤ Smin n (Mn n R) P := by
    refine le_csInf ?_ ?_
    · refine ⟨_, fun _ i => if i.1 = 0 then Real.sqrt ((n : ℝ) * P) else 0, ?_, rfl⟩
      intro m
      unfold sqNorm
      rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp only [↓reduceIte, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) * P)]
      · intro b _ hb
        have : b.1 ≠ 0 := fun h => hb (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rintro s ⟨x, hx, rfl⟩
      unfold pairEnergy
      have hMpos : (0 : ℝ) < Mn n R := by exact_mod_cast (by omega : 0 < Mn n R)
      have hterm : ∀ i : Fin (Mn n R), ∀ j ∈ Finset.univ.erase i,
          Real.exp (-(n : ℝ) * P / 2) ≤ Real.exp (-sqDist (x i) (x j) / 8) := by
        intro i j _
        apply Real.exp_le_exp.mpr
        have h4 := InfoTheory.PaperProofs.AwgnReliabilityFinite.sqDist_le (x i) (x j)
          (hx i).le (hx j).le
        unfold sqDist; linarith
      have hsum1 : ∀ i : Fin (Mn n R),
          Real.exp (-(n : ℝ) * P / 2) ≤
          ∑ j ∈ Finset.univ.erase i, Real.exp (-sqDist (x i) (x j) / 8) := by
        intro i
        have hcard : 1 ≤ (Finset.univ.erase i).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          omega
        calc Real.exp (-(n : ℝ) * P / 2)
            ≤ ((Finset.univ.erase i).card : ℝ) * Real.exp (-(n : ℝ) * P / 2) := by
              have : (1 : ℝ) ≤ (Finset.univ.erase i).card := by exact_mod_cast hcard
              nlinarith [Real.exp_pos (-(n : ℝ) * P / 2)]
          _ = ∑ _j ∈ Finset.univ.erase i, Real.exp (-(n : ℝ) * P / 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum (hterm i)
      have hsum2 : (Mn n R : ℝ) * Real.exp (-(n : ℝ) * P / 2) ≤
          ∑ i : Fin (Mn n R), ∑ j ∈ Finset.univ.erase i, Real.exp (-sqDist (x i) (x j) / 8) := by
        calc (Mn n R : ℝ) * Real.exp (-(n : ℝ) * P / 2)
            = ∑ _i : Fin (Mn n R), Real.exp (-(n : ℝ) * P / 2) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum (fun i _ => hsum1 i)
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hMpos]
      linarith
  exact lt_of_lt_of_le (Real.exp_pos _) hlb

lemma Gn_ge_neg_R {n : ℕ} {R P : ℝ} (hn : 1 ≤ n) (hR : 0 < R) (hP : 0 < P) :
    -R ≤ Gn n R P := by
  unfold Gn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hM2 : 2 ≤ Mn n R := InfoTheory.PaperProofs.AwgnReliabilityFinite.two_le_ceil_exp hn hR
  have hSmin_pos := smin_pos_rate hn hR hP
  have hSmin_le : Smin n (Mn n R) P ≤ Real.exp ((n : ℝ) * R) := by
    have hconst : IsSphericalCode n (Mn n R) P
        (fun _ i => if i.1 = 0 then Real.sqrt ((n : ℝ) * P) else 0) := by
      intro m; unfold sqNorm
      rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp only [↓reduceIte, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) * P)]
      · intro b _ hb; have : b.1 ≠ 0 := fun h => hb (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hbdd : BddBelow { s : ℝ | ∃ y : Fin (Mn n R) → Fin n → ℝ,
        IsSphericalCode n (Mn n R) P y ∧ s = pairEnergy y } :=
      ⟨0, by rintro s ⟨y, _, rfl⟩; unfold pairEnergy
             exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ =>
               Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)))⟩
    have hle : Smin n (Mn n R) P ≤ pairEnergy (fun (_ : Fin (Mn n R)) (i : Fin n) =>
        if i.1 = 0 then Real.sqrt ((n : ℝ) * P) else 0) :=
      csInf_le hbdd ⟨_, hconst, rfl⟩
    have hpe : pairEnergy (fun (_ : Fin (Mn n R)) (i : Fin n) =>
        if i.1 = 0 then Real.sqrt ((n : ℝ) * P) else 0) = (Mn n R : ℝ) - 1 := by
      unfold pairEnergy
      have hMpos : (0 : ℝ) < Mn n R := by exact_mod_cast (by omega : 0 < Mn n R)
      simp only [sqDist_self, neg_zero, zero_div, Real.exp_zero, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ Mn n R), Nat.cast_one]
      field_simp [hMpos.ne']
    have hM_lt : (Mn n R : ℝ) - 1 < Real.exp ((n : ℝ) * R) := by
      have := Nat.ceil_lt_add_one (Real.exp_pos ((n : ℝ) * R)).le
      unfold Mn; linarith
    linarith
  have hlog : Real.log (Smin n (Mn n R) P) ≤ (n : ℝ) * R :=
    (Real.log_le_log hSmin_pos hSmin_le).trans (by rw [Real.log_exp])
  have hdiv : -(1 / (n : ℝ)) * ((n : ℝ) * R) ≤ -(1 / (n : ℝ)) * Real.log (Smin n (Mn n R) P) :=
    mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (by positivity))
  have hsimp : -(1 / (n : ℝ)) * ((n : ℝ) * R) = -R := by field_simp [hnR.ne']
  linarith

lemma awgnMinError_le_one_local {n M : ℕ} {P : ℝ} (hP : 0 ≤ P) (hM : 1 ≤ M) :
    awgnMinError n M P ≤ 1 := by
  let C : AwgnCode n M :=
    { encoder := fun _ _ => 0, decoder := fun _ => ⟨0, hM⟩, measurable_decoder := measurable_const }
  have hC : C.SatisfiesPower P := fun m => by simp [C]; positivity
  refine le_trans (sInf_le ⟨C, hC, rfl⟩) ?_
  unfold awgnAvgErrorProb
  have hM0 : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  calc (M : ℝ≥0∞)⁻¹ * ∑ m : Fin M, awgnErrorProb C 1 m
      ≤ (M : ℝ≥0∞)⁻¹ * ∑ _m : Fin M, (1 : ℝ≥0∞) := by
        gcongr with m; exact Known.GaussianChannel.awgnErrorProb_le_one C 1 m
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          ENNReal.inv_mul_cancel hM0 (ENNReal.natCast_ne_top _)]

lemma Fn_nonneg {n : ℕ} {R P : ℝ} (hn : 1 ≤ n) (hR : 0 < R) (hP : 0 < P) :
    0 ≤ Fn n R P := by
  unfold Fn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hM2 : 2 ≤ Mn n R := InfoTheory.PaperProofs.AwgnReliabilityFinite.two_le_ceil_exp hn hR
  have hle1_enn : awgnMinError n (Mn n R) P ≤ 1 := awgnMinError_le_one_local hP.le (by omega)
  have hne : awgnMinError n (Mn n R) P ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle1_enn
  have hpos : 0 < (awgnMinError n (Mn n R) P).toReal := by
    have hge := InfoTheory.PaperProofs.AwgnReliabilityFinite.awgnMinError_ge (n := n) (P := P) hM2
    have hreal := ENNReal.toReal_mono hne hge
    rw [ENNReal.toReal_ofReal (by positivity)] at hreal
    exact lt_of_lt_of_le (by positivity) hreal
  have hle1 : (awgnMinError n (Mn n R) P).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hle1_enn
    simpa using this
  have hlog : Real.log (awgnMinError n (Mn n R) P).toReal ≤ 0 := Real.log_nonpos hpos.le hle1
  nlinarith [div_pos one_pos hnR]

lemma Fn_le_four_mul_add {n : ℕ} {R P : ℝ} (hn : 1 ≤ n) (hR : 0 < R) (hP : 0 < P) :
    Fn n R P ≤ 4 * P + (2 + Real.log 2) / (n : ℝ) := by
  unfold Fn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hM2 : 2 ≤ Mn n R := InfoTheory.PaperProofs.AwgnReliabilityFinite.two_le_ceil_exp hn hR
  have hge := InfoTheory.PaperProofs.AwgnReliabilityFinite.awgnMinError_ge (n := n) (P := P) hM2
  have hne : awgnMinError n (Mn n R) P ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (awgnMinError_le_one_local hP.le (by omega))
  have hreal := ENNReal.toReal_mono hne hge
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  have hlog := Real.log_le_log (by positivity) hreal
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, one_div, Real.log_inv] at hlog
  have hmul : -(1 / (n : ℝ)) * Real.log (awgnMinError n (Mn n R) P).toReal ≤
      -(1 / (n : ℝ)) * (-Real.log 2 + -(4 * ((n : ℝ) * P) + 2)) :=
    mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (by positivity))
  have hrew : -(1 / (n : ℝ)) * (-Real.log 2 + -(4 * ((n : ℝ) * P) + 2)) =
      4 * P + (2 + Real.log 2) / (n : ℝ) := by field_simp [hnR.ne']; ring
  linarith

lemma isBoundedUnder_Fn {R P : ℝ} (hR : 0 < R) (hP : 0 < P) :
    IsBoundedUnder (· ≤ ·) atTop (fun n => Fn n R P) ∧
    IsBoundedUnder (· ≥ ·) atTop (fun n => Fn n R P) := by
  constructor
  · refine ⟨4 * P + (2 + Real.log 2), Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)⟩
    have h1 := Fn_le_four_mul_add hn hR hP
    have h2 : (2 + Real.log 2) / (n : ℝ) ≤ 2 + Real.log 2 := by
      have : 0 ≤ 2 + Real.log 2 := by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      exact div_le_self this (by exact_mod_cast hn)
    linarith
  · exact ⟨0, Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨1, fun n hn => Fn_nonneg hn hR hP⟩)⟩

/-- The sharp finite-block zero-rate converse bounds the upper reliability function. -/
theorem Fplus_le_quarter {R P : ℝ} (hR : 0 < R) (hP : 0 < P) : Fplus R P ≤ P / 4 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  apply limsup_le_of_le (isBoundedUnder_Fn hR hP).2.isCoboundedUnder_le
  let a := ε / (2 * (P + 1))
  have ha : 0 < a := by dsimp [a]; positivity
  have haP : a * P ≤ ε / 2 := by
    dsimp [a]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  let C := P / (2 * R) + 1 / a + Real.log 16
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 * C / ε)
  filter_upwards [Filter.eventually_ge_atTop 1, Filter.eventually_ge_atTop n₀] with n hn hn'
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hnC : 2 * C ≤ ε * (n : ℝ) := by
    have hn'R : (n₀ : ℝ) ≤ n := by exact_mod_cast hn'
    simpa [mul_comm] using (div_le_iff₀ hε).mp (hn₀.le.trans hn'R)
  let M := Mn n R
  have hM : 2 ≤ M := InfoTheory.PaperProofs.AwgnReliabilityFinite.two_le_ceil_exp hn hR
  have hMnR : (n : ℝ) * R ≤ (M : ℝ) - 1 := by
    have h1 := Real.add_one_le_exp ((n : ℝ) * R)
    have h2 : Real.exp ((n : ℝ) * R) ≤ (M : ℝ) := Nat.le_ceil _
    linarith
  have hterm : (n : ℝ) * P / (2 * ((M : ℝ) - 1)) ≤ P / (2 * R) := by
    have hMR : (0 : ℝ) < (M : ℝ) - 1 := lt_of_lt_of_le (mul_pos hnpos hR) hMnR
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hMnR hP.le]
  let X := (n : ℝ) * P / 4 + (n : ℝ) * P / (2 * ((M : ℝ) - 1)) +
    a * ((n : ℝ) * P) + 1 / a
  have hne : awgnMinError n M P ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (awgnMinError_le_one_local hP.le (by omega))
  have hpe : (1 / 16 : ℝ) * Real.exp (-X) ≤ (awgnMinError n M P).toReal := by
    have h := ENNReal.toReal_mono hne
      (InfoTheory.PaperProofs.AwgnZeroRateConverse.awgnMinError_ge_sharp hP.le hM ha)
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hlog := Real.log_le_log (by positivity) hpe
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, one_div, Real.log_inv] at hlog
  have hapn : a * ((n : ℝ) * P) ≤ (n : ℝ) * (ε / 2) := by
    simpa [mul_left_comm] using mul_le_mul_of_nonneg_left haP hnpos.le
  change -(1 / (n : ℝ)) * Real.log (awgnMinError n M P).toReal ≤ P / 4 + ε
  rw [neg_mul, one_div, inv_mul_eq_div, ← neg_div]
  apply (div_le_iff₀ hnpos).2
  dsimp [X] at hlog
  dsimp [C] at hnC
  nlinarith

lemma isBoundedUnder_Gn {R P : ℝ} (hR : 0 < R) (hP : 0 < P) :
    IsBoundedUnder (· ≤ ·) atTop (fun n => Gn n R P) ∧
    IsBoundedUnder (· ≥ ·) atTop (fun n => Gn n R P) := by
  constructor
  · obtain ⟨B, hB⟩ := (isBoundedUnder_Fn hR hP).1
    rw [Filter.eventually_map] at hB
    refine ⟨B, Filter.eventually_map.mpr ?_⟩
    filter_upwards [hB, Filter.eventually_ge_atTop 1] with n hnB hn1
    exact (union_bound_Gn_le_Fn hn1 hR hP).trans hnB
  · exact ⟨-R, Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨1, fun n hn => Gn_ge_neg_R hn hR hP⟩)⟩

lemma Fminus_le_Fplus {R P : ℝ} (hR : 0 < R) (hP : 0 < P) :
    Fminus R P ≤ Fplus R P :=
  liminf_le_limsup (isBoundedUnder_Fn hR hP).1 (isBoundedUnder_Fn hR hP).2

lemma Gminus_le_Gplus {R P : ℝ} (hR : 0 < R) (hP : 0 < P) :
    Gminus R P ≤ Gplus R P :=
  liminf_le_limsup (isBoundedUnder_Gn hR hP).1 (isBoundedUnder_Gn hR hP).2

lemma Gminus_le_Fminus {R P : ℝ} (hR : 0 < R) (hP : 0 < P) :
    Gminus R P ≤ Fminus R P := by
  refine liminf_le_liminf ?_ (isBoundedUnder_Gn hR hP).2
    (isBoundedUnder_Fn hR hP).1.isCoboundedUnder_ge
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact union_bound_Gn_le_Fn hn hR hP

lemma Gplus_le_Fplus {R P : ℝ} (hR : 0 < R) (hP : 0 < P) :
    Gplus R P ≤ Fplus R P := by
  refine limsup_le_limsup ?_ (isBoundedUnder_Gn hR hP).2.isCoboundedUnder_le
    (isBoundedUnder_Fn hR hP).1
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact union_bound_Gn_le_Fn hn hR hP

lemma Fminus_nonneg {R P : ℝ} (hR : 0 < R) (hP : 0 < P) : 0 ≤ Fminus R P :=
  le_liminf_of_le (isBoundedUnder_Fn hR hP).1.isCoboundedUnder_ge
    (Filter.eventually_atTop.mpr ⟨1, fun n hn => Fn_nonneg hn hR hP⟩)

lemma Gminus_ge_neg_R {R P : ℝ} (hR : 0 < R) (hP : 0 < P) :
    -R ≤ Gminus R P :=
  le_liminf_of_le (isBoundedUnder_Gn hR hP).1.isCoboundedUnder_ge
    (Filter.eventually_atTop.mpr ⟨1, fun n hn => Gn_ge_neg_R hn hR hP⟩)

/-- Shift invariance of `liminf` and `limsup` for `n ↦ f (n - k)`. -/
lemma liminf_sub_const (f : ℕ → ℝ) (k : ℕ) :
    liminf (fun n => f (n - k)) atTop = liminf f atTop := by
  rw [Filter.liminf_eq, Filter.liminf_eq]
  congr 1; ext a
  simp only [Set.mem_setOf_eq, Filter.eventually_atTop]
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨N, fun n hn => by have := hN (n + k) (by omega); simpa using this⟩
  · rintro ⟨N, hN⟩
    exact ⟨N + k, fun n hn => hN (n - k) (by omega)⟩

lemma limsup_sub_const (f : ℕ → ℝ) (k : ℕ) :
    limsup (fun n => f (n - k)) atTop = limsup f atTop := by
  rw [Filter.limsup_eq, Filter.limsup_eq]
  congr 1; ext a
  simp only [Set.mem_setOf_eq, Filter.eventually_atTop]
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨N, fun n hn => by have := hN (n + k) (by omega); simpa using this⟩
  · rintro ⟨N, hN⟩
    exact ⟨N + k, fun n hn => hN (n - k) (by omega)⟩

/-- `Tendsto (fun n : ℕ => log (n + 1) / n) atTop (𝓝 0)`. -/
lemma tendsto_log_add_one_div_nat :
    Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h3 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    h1.comp h2
  have h4 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
    have heq : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) / (n : ℝ) = 1 + 1 / (n : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      field_simp [hn0]
    rw [Filter.tendsto_congr' heq]
    simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hprod := h3.mul h4
  rw [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have h1p : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [h1p]

/-- Passing `τ ↓ 0` in `max(R + ½ ln max(1 - μ, (1 + P/4) τ), 0)` recovers `coneGapP`. -/
lemma coneGapP_of_forall_tau {P R F G : ℝ} (hP : 0 < P)
    (h : ∀ τ : ℝ, 0 < τ →
      F - max (R + (1 / 2 : ℝ) * Real.log (max (1 - muP F R P) ((1 + P / 4) * τ))) 0 ≤ G) :
    F ≤ G + coneGapP F R P := by
  unfold coneGapP
  split_ifs with hlt
  · have h1m : 0 < 1 - muP F R P := by linarith
    set τ := (1 - muP F R P) / (2 * (1 + P / 4))
    have hτ : 0 < τ := div_pos h1m (by positivity)
    have hmax : max (1 - muP F R P) ((1 + P / 4) * τ) = 1 - muP F R P := by
      apply max_eq_left
      have : (1 + P / 4) * τ = (1 - muP F R P) / 2 := by simp only [τ]; field_simp
      linarith
    have h1 := h τ hτ
    rw [hmax] at h1
    linarith
  · set τ := Real.exp (-2 * R) / (1 + P / 4)
    have hτ : 0 < τ := div_pos (Real.exp_pos _) (by positivity)
    have h1m : 1 - muP F R P ≤ 0 := by linarith
    have hmax : max (1 - muP F R P) ((1 + P / 4) * τ) = Real.exp (-2 * R) := by
      have heq : (1 + P / 4) * τ = Real.exp (-2 * R) := by simp only [τ]; field_simp
      rw [heq]; exact max_eq_right (h1m.trans (Real.exp_pos _).le)
    have h1 := h τ hτ
    rw [hmax, Real.log_exp] at h1
    have h0 : R + (1 / 2 : ℝ) * (-2 * R) = 0 := by ring
    rw [h0, max_self] at h1
    linarith

/-! ### Theorem 1: Cone-Conditioned Pair-Energy Equivalence and Universal Saturation -/

/-- **Theorem 1 (Cone-Conditioned Pair-Energy Equivalence and Universal Saturation):**
    For every `P > 0` and `R > 0`:
    1. `0 ≤ F⁻(R, P) ≤ F⁺(R, P) ≤ P/4`,
    2. Both `F⁻` and `F⁺` satisfy the cone sandwich:
       `G±(R, P) ≤ F±(R, P) ≤ G±(R, P) + (R - ψ_P(F±, R))_+ ≤ G±(R, P) + (R - ψ(F±, R))_+`,
    3. In particular, `G± = F±` whenever `ψ_P(F±, R) ≥ R`, whenever `F± ≥ F_*(R)`
       (where `F_*(R) < min((1 + √5) R, 2)`), and whenever `F± ≥ 2`. -/
theorem theorem1_cone_pair_energy (hS : SphericalDisintegrationInput)
    {P R : ℝ} (hP : 0 < P) (hR : 0 < R) :
    (0 ≤ Fminus R P ∧ Fminus R P ≤ Fplus R P ∧ Fplus R P ≤ P / 4) ∧
    (Gminus R P ≤ Fminus R P ∧
      Fminus R P ≤ Gminus R P + coneGapP (Fminus R P) R P ∧
      Gminus R P + coneGapP (Fminus R P) R P ≤ Gminus R P + coneGapUniv (Fminus R P) R) ∧
    (Gplus R P ≤ Fplus R P ∧
      Fplus R P ≤ Gplus R P + coneGapP (Fplus R P) R P ∧
      Gplus R P + coneGapP (Fplus R P) R P ≤ Gplus R P + coneGapUniv (Fplus R P) R) ∧
    ((R : EReal) ≤ psiP (Fminus R P) R P → Gminus R P = Fminus R P) ∧
    ((R : EReal) ≤ psiP (Fplus R P) R P → Gplus R P = Fplus R P) ∧
    (Fstar R ≤ Fminus R P → Gminus R P = Fminus R P) ∧
    (Fstar R ≤ Fplus R P → Gplus R P = Fplus R P) ∧
    (2 ≤ Fminus R P → Gminus R P = Fminus R P) ∧
    (2 ≤ Fplus R P → Gplus R P = Fplus R P) := by
  have hF0 : 0 ≤ Fminus R P := Fminus_nonneg hR hP
  have hFmp : Fminus R P ≤ Fplus R P := Fminus_le_Fplus hR hP
  have hFpP : Fplus R P ≤ P / 4 := Fplus_le_quarter hR hP
  have hGmFm : Gminus R P ≤ Fminus R P := Gminus_le_Fminus hR hP
  have hGpFp : Gplus R P ≤ Fplus R P := Gplus_le_Fplus hR hP
  have hFm_ub : Fminus R P ≤ Gminus R P + coneGapP (Fminus R P) R P := by
    rcases hF0.eq_or_lt with hzero | hpos
    · rw [← hzero]
      have hgap0 : coneGapP 0 R P = R := by unfold coneGapP muP; simp [hR.le]
      rw [hgap0]; linarith [Gminus_ge_neg_R hR hP]
    · set Fm := Fminus R P with hFmdef
      apply coneGapP_of_forall_tau hP
      intro τ hτ
      have hstep_eps : ∀ ε : ℝ, 0 < ε → ε < Fm / 2 →
          Fm - max (R + (1 / 2 : ℝ) * Real.log
            (max (1 - muP (Fm - 2 * ε) (R + ε) P) ((1 + P / 4) * τ))) 0 ≤ Gminus R P := by
        intro ε hε hε2
        set η₀ := Fm - ε with hη₀
        have hη₀_pos : 0 < η₀ := by linarith
        obtain ⟨C, N₀, hCpos, hcone⟩ := hS.cone_shell_finite_ineq hP hR hη₀_pos hτ
        set k := Nat.ceil (Real.log 8 / R)
        set M_gap := max (R + (1 / 2 : ℝ) * Real.log
          (max (1 - muP (Fm - 2 * ε) (R + ε) P) ((1 + P / 4) * τ))) 0
        have hev_Fn : ∀ᶠ n : ℕ in atTop, η₀ ≤ Fn n R P :=
          (Filter.eventually_lt_of_lt_liminf (by linarith : η₀ < Fm)
            (isBoundedUnder_Fn hR hP).2).mono (fun _ h => h.le)
        have hev_err : ∀ᶠ n : ℕ in atTop, C * Real.log ((n : ℝ) + 1) / (n : ℝ) ≤ ε := by
          have ht : Tendsto (fun n : ℕ => C * Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
            have := tendsto_log_add_one_div_nat.const_mul C
            simpa [mul_div_assoc] using this
          exact (ht.eventually (gt_mem_nhds hε)).mono (fun _ h => h.le)
        have hev_ineq : ∀ᶠ n : ℕ in atTop,
            Fn n R P - M_gap - C * Real.log ((n : ℝ) + 1) / (n : ℝ) ≤ Gn (n - k) R P := by
          filter_upwards [Filter.eventually_ge_atTop N₀, hev_Fn, hev_err] with n hnN hFn hErr
          obtain ⟨Ftilde, hFt0, hFtP, hFt_le, hFt_diff, hineq⟩ := hcone n hnN hFn
          have hFt_ge : Fm - 2 * ε ≤ Ftilde := by linarith
          have hR_le : R + (Fn n R P - Ftilde) ≤ R + ε := by linarith
          have hmu_ge : muP (Fm - 2 * ε) (R + ε) P ≤ muP Ftilde (R + (Fn n R P - Ftilde)) P := by
            have h1 := muP_anti_R hP (by linarith : 0 ≤ Fm - 2 * ε) (by linarith : Fm - 2 * ε ≤ P / 4)
              (by linarith : 0 < R + (Fn n R P - Ftilde)) hR_le
            have h2 := muP_mono_F_le hP (by linarith : 0 < R + (Fn n R P - Ftilde))
              (by linarith : 0 ≤ Fm - 2 * ε) hFt_ge hFtP
            exact h1.trans h2
          have hlam_le : max (1 - muP Ftilde (R + (Fn n R P - Ftilde)) P) ((1 + P / 4) * τ) ≤
              max (1 - muP (Fm - 2 * ε) (R + ε) P) ((1 + P / 4) * τ) :=
            max_le_max_right _ (by linarith)
          have hlam_pos : 0 < max (1 - muP Ftilde (R + (Fn n R P - Ftilde)) P) ((1 + P / 4) * τ) :=
            lt_of_lt_of_le (by positivity) (le_max_right _ _)
          have hgap_le : max (R + (1 / 2 : ℝ) * Real.log
              (max (1 - muP Ftilde (R + (Fn n R P - Ftilde)) P) ((1 + P / 4) * τ))) 0 ≤ M_gap :=
            max_le_max_right 0 (by linarith [Real.log_le_log hlam_pos hlam_le])
          linarith
        have hlim_rhs : liminf (fun n => Gn (n - k) R P) atTop = Gminus R P :=
          liminf_sub_const (fun n => Gn n R P) k
        have hbdd_G : IsBoundedUnder (· ≤ ·) atTop (fun n => Gn (n - k) R P) := by
          obtain ⟨B, hB⟩ := (isBoundedUnder_Gn hR hP).1
          rw [Filter.eventually_map, Filter.eventually_atTop] at hB; obtain ⟨N, hN⟩ := hB
          exact ⟨B, Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨N + k, fun n hn => hN (n - k) (by omega)⟩)⟩
        have hlim_ge : ∀ δ : ℝ, 0 < δ → Fm - M_gap - δ ≤ Gminus R P := by
          intro δ hδ
          have hev1 := Filter.eventually_lt_of_lt_liminf (by linarith : Fm - δ / 2 < Fm)
            (isBoundedUnder_Fn hR hP).2
          have hev2 : ∀ᶠ n : ℕ in atTop, C * Real.log ((n : ℝ) + 1) / (n : ℝ) < δ / 2 := by
            have ht : Tendsto (fun n : ℕ => C * Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
              have := tendsto_log_add_one_div_nat.const_mul C
              simpa [mul_div_assoc] using this
            exact ht.eventually (gt_mem_nhds (by linarith : 0 < δ / 2))
          rw [← hlim_rhs]
          apply le_liminf_of_le hbdd_G.isCoboundedUnder_ge
          filter_upwards [hev_ineq, hev1, hev2] with n h1 h2 h3
          linarith
        by_contra hlt; push Not at hlt
        have := hlim_ge ((Fm - M_gap - Gminus R P) / 2) (by linarith)
        linarith
      let g : ℝ → ℝ := fun ε =>
        Fm - max (R + (1 / 2 : ℝ) * Real.log
          (max (1 - muP (Fm - 2 * ε) (R + ε) P) ((1 + P / 4) * τ))) 0
      have hg_tendsto : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := by
        have hmu_cont : ContinuousWithinAt (fun ε : ℝ => muP (Fm - 2 * ε) (R + ε) P) (Set.Ioo 0 (Fm / 2)) 0 := by
          have hcomp : ContinuousOn (fun ε : ℝ => muP (Fm - 2 * ε) (R + ε) P) (Set.Icc 0 (Fm / 2)) := by
            refine (continuousOn_muP hP).comp (f := fun ε => (Fm - 2 * ε, R + ε))
              (by fun_prop) (fun ε hε => ?_)
            exact ⟨⟨by linarith [hε.2], by linarith [hε.1, hFmp, hFpP]⟩,
              Set.mem_Ioi.mpr (by linarith [hε.1])⟩
          exact (hcomp 0 ⟨le_rfl, by linarith⟩).mono (fun ε hε => ⟨hε.1.le, hε.2.le⟩)
        have h1 : Tendsto (fun ε : ℝ => muP (Fm - 2 * ε) (R + ε) P) (𝓝[>] 0) (𝓝 (muP Fm R P)) := by
          have hnhds : 𝓝[Set.Ioo 0 (Fm / 2)] (0 : ℝ) = 𝓝[>] 0 :=
            nhdsWithin_Ioo_eq_nhdsGT (by linarith)
          rw [← hnhds]; simpa using hmu_cont.tendsto
        have h2 : Tendsto (fun ε : ℝ => max (1 - muP (Fm - 2 * ε) (R + ε) P) ((1 + P / 4) * τ))
            (𝓝[>] 0) (𝓝 (max (1 - muP Fm R P) ((1 + P / 4) * τ))) :=
          (tendsto_const_nhds.sub h1).max tendsto_const_nhds
        have hpos_lim : 0 < max (1 - muP Fm R P) ((1 + P / 4) * τ) :=
          lt_of_lt_of_le (by positivity) (le_max_right _ _)
        have h3 := (Real.continuousAt_log hpos_lim.ne').tendsto.comp h2
        have h4 := ((tendsto_const_nhds (x := R)).add
          ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul h3)).max (tendsto_const_nhds (x := (0 : ℝ)))
        simpa [g] using (tendsto_const_nhds (x := Fm)).sub h4
      have hev_g : ∀ᶠ ε in 𝓝[>] (0 : ℝ), g ε ≤ Gminus R P := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : (0 : ℝ) < Fm / 2))]
          with ε hε0 hε2
        exact hstep_eps ε hε0 hε2
      simpa [g] using le_of_tendsto hg_tendsto hev_g
  have hFp_ub : Fplus R P ≤ Gplus R P + coneGapP (Fplus R P) R P := by
    have hFp0 : 0 ≤ Fplus R P := hF0.trans hFmp
    rcases hFp0.eq_or_lt with hzero | hpos
    · rw [← hzero]
      have hgap0 : coneGapP 0 R P = R := by unfold coneGapP muP; simp [hR.le]
      rw [hgap0]; linarith [Gminus_ge_neg_R hR hP, Gminus_le_Gplus hR hP]
    · set Fp := Fplus R P with hFpdef
      apply coneGapP_of_forall_tau hP
      intro τ hτ
      have hstep_eps : ∀ ε : ℝ, 0 < ε → ε < Fp / 2 →
          Fp - ε - max (R + (1 / 2 : ℝ) * Real.log
            (max (1 - muP (Fp - 2 * ε) (R + ε) P) ((1 + P / 4) * τ))) 0 ≤ Gplus R P := by
        intro ε hε hε2
        set η₀ := Fp - ε with hη₀
        have hη₀_pos : 0 < η₀ := by linarith
        obtain ⟨C, N₀, hCpos, hcone⟩ := hS.cone_shell_finite_ineq hP hR hη₀_pos hτ
        set k := Nat.ceil (Real.log 8 / R)
        set M_gap := max (R + (1 / 2 : ℝ) * Real.log
          (max (1 - muP (Fp - 2 * ε) (R + ε) P) ((1 + P / 4) * τ))) 0
        have hfreq_Fn : ∃ᶠ n : ℕ in atTop, η₀ < Fn n R P :=
          Filter.frequently_lt_of_lt_limsup (isBoundedUnder_Fn hR hP).2.isCoboundedUnder_le
            (by linarith : η₀ < Fp)
        have hev_err : ∀ᶠ n : ℕ in atTop, C * Real.log ((n : ℝ) + 1) / (n : ℝ) ≤ ε := by
          have ht : Tendsto (fun n : ℕ => C * Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
            have := tendsto_log_add_one_div_nat.const_mul C
            simpa [mul_div_assoc] using this
          exact (ht.eventually (gt_mem_nhds hε)).mono (fun _ h => h.le)
        have hlim_rhs : limsup (fun n => Gn (n - k) R P) atTop = Gplus R P :=
          limsup_sub_const (fun n => Gn n R P) k
        have hlim_ge : ∀ δ : ℝ, 0 < δ → Fp - ε - M_gap - δ ≤ Gplus R P := by
          intro δ hδ
          have hev_d : ∀ᶠ n : ℕ in atTop, C * Real.log ((n : ℝ) + 1) / (n : ℝ) ≤ δ := by
            have ht : Tendsto (fun n : ℕ => C * Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
              have := tendsto_log_add_one_div_nat.const_mul C
              simpa [mul_div_assoc] using this
            exact (ht.eventually (gt_mem_nhds hδ)).mono (fun _ h => h.le)
          have hfreq_G : ∃ᶠ n : ℕ in atTop, Fp - ε - M_gap - δ ≤ Gn (n - k) R P := by
            refine (hfreq_Fn.and_eventually
              ((Filter.eventually_ge_atTop N₀).and (hev_err.and hev_d))).mono ?_
            rintro n ⟨hFn, hnN, hErr, hErrd⟩
            obtain ⟨Ftilde, hFt0, hFtP, hFt_le, hFt_diff, hineq⟩ := hcone n hnN hFn.le
            have hFt_ge : Fp - 2 * ε ≤ Ftilde := by linarith
            have hR_le : R + (Fn n R P - Ftilde) ≤ R + ε := by linarith
            have hmu_ge : muP (Fp - 2 * ε) (R + ε) P ≤ muP Ftilde (R + (Fn n R P - Ftilde)) P := by
              have h1 := muP_anti_R hP (by linarith : 0 ≤ Fp - 2 * ε) (by linarith : Fp - 2 * ε ≤ P / 4)
                (by linarith : 0 < R + (Fn n R P - Ftilde)) hR_le
              have h2 := muP_mono_F_le hP (by linarith : 0 < R + (Fn n R P - Ftilde))
                (by linarith : 0 ≤ Fp - 2 * ε) hFt_ge hFtP
              exact h1.trans h2
            have hlam_le : max (1 - muP Ftilde (R + (Fn n R P - Ftilde)) P) ((1 + P / 4) * τ) ≤
                max (1 - muP (Fp - 2 * ε) (R + ε) P) ((1 + P / 4) * τ) :=
              max_le_max_right _ (by linarith)
            have hlam_pos : 0 < max (1 - muP Ftilde (R + (Fn n R P - Ftilde)) P) ((1 + P / 4) * τ) :=
              lt_of_lt_of_le (by positivity) (le_max_right _ _)
            have hgap_le : max (R + (1 / 2 : ℝ) * Real.log
                (max (1 - muP Ftilde (R + (Fn n R P - Ftilde)) P) ((1 + P / 4) * τ))) 0 ≤ M_gap :=
              max_le_max_right 0 (by linarith [Real.log_le_log hlam_pos hlam_le])
            linarith
          rw [← hlim_rhs]
          have hbdd_G : IsBoundedUnder (· ≤ ·) atTop (fun n => Gn (n - k) R P) := by
            obtain ⟨B, hB⟩ := (isBoundedUnder_Gn hR hP).1
            rw [Filter.eventually_map, Filter.eventually_atTop] at hB; obtain ⟨N, hN⟩ := hB
            exact ⟨B, Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨N + k, fun n hn => hN (n - k) (by omega)⟩)⟩
          exact Filter.le_limsup_of_frequently_le hfreq_G hbdd_G
        by_contra hlt; push Not at hlt
        have := hlim_ge ((Fp - ε - M_gap - Gplus R P) / 2) (by linarith)
        linarith
      let g : ℝ → ℝ := fun ε =>
        Fp - ε - max (R + (1 / 2 : ℝ) * Real.log
          (max (1 - muP (Fp - 2 * ε) (R + ε) P) ((1 + P / 4) * τ))) 0
      have hg_tendsto : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := by
        have hmu_cont : ContinuousWithinAt (fun ε : ℝ => muP (Fp - 2 * ε) (R + ε) P) (Set.Ioo 0 (Fp / 2)) 0 := by
          have hcomp : ContinuousOn (fun ε : ℝ => muP (Fp - 2 * ε) (R + ε) P) (Set.Icc 0 (Fp / 2)) := by
            refine (continuousOn_muP hP).comp (f := fun ε => (Fp - 2 * ε, R + ε))
              (by fun_prop) (fun ε hε => ?_)
            exact ⟨⟨by linarith [hε.2], by linarith [hε.1, hFpP]⟩,
              Set.mem_Ioi.mpr (by linarith [hε.1])⟩
          exact (hcomp 0 ⟨le_rfl, by linarith⟩).mono (fun ε hε => ⟨hε.1.le, hε.2.le⟩)
        have h1 : Tendsto (fun ε : ℝ => muP (Fp - 2 * ε) (R + ε) P) (𝓝[>] 0) (𝓝 (muP Fp R P)) := by
          have hnhds : 𝓝[Set.Ioo 0 (Fp / 2)] (0 : ℝ) = 𝓝[>] 0 :=
            nhdsWithin_Ioo_eq_nhdsGT (by linarith)
          rw [← hnhds]; simpa using hmu_cont.tendsto
        have h2 : Tendsto (fun ε : ℝ => max (1 - muP (Fp - 2 * ε) (R + ε) P) ((1 + P / 4) * τ))
            (𝓝[>] 0) (𝓝 (max (1 - muP Fp R P) ((1 + P / 4) * τ))) :=
          (tendsto_const_nhds.sub h1).max tendsto_const_nhds
        have hpos_lim : 0 < max (1 - muP Fp R P) ((1 + P / 4) * τ) :=
          lt_of_lt_of_le (by positivity) (le_max_right _ _)
        have h3 := (Real.continuousAt_log hpos_lim.ne').tendsto.comp h2
        have h4 := ((tendsto_const_nhds (x := R)).add
          ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul h3)).max (tendsto_const_nhds (x := (0 : ℝ)))
        have h5 : Tendsto (fun ε : ℝ => Fp - ε) (𝓝[>] 0) (𝓝 (Fp - 0)) :=
          ((tendsto_const_nhds (x := Fp)).sub tendsto_id).mono_left nhdsWithin_le_nhds
        simpa [g] using h5.sub h4
      have hev_g : ∀ᶠ ε in 𝓝[>] (0 : ℝ), g ε ≤ Gplus R P := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : (0 : ℝ) < Fp / 2))]
          with ε hε0 hε2
        exact hstep_eps ε hε0 hε2
      simpa [g] using le_of_tendsto hg_tendsto hev_g
  have hFm_univ : coneGapP (Fminus R P) R P ≤ coneGapUniv (Fminus R P) R :=
    coneGapP_le_coneGapUniv hP hR hF0 (hFmp.trans hFpP)
  have hFp_univ : coneGapP (Fplus R P) R P ≤ coneGapUniv (Fplus R P) R :=
    coneGapP_le_coneGapUniv hP hR (hF0.trans hFmp) hFpP
  refine ⟨⟨hF0, hFmp, hFpP⟩,
    ⟨hGmFm, hFm_ub, by linarith⟩,
    ⟨hGpFp, hFp_ub, by linarith⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hpsi; have h0 := coneGapP_eq_zero_iff.mpr hpsi; linarith
  · intro hpsi; have h0 := coneGapP_eq_zero_iff.mpr hpsi; linarith
  · intro hFs; have h0 := (psiUniv_ge_of_ge_Fstar hR hFs).2; linarith
  · intro hFs; have h0 := (psiUniv_ge_of_ge_Fstar hR hFs).2; linarith
  · intro h2; have h0 := (psiUniv_eq_top_of_ge_two hR h2).2; linarith
  · intro h2; have h0 := (psiUniv_eq_top_of_ge_two hR h2).2; linarith

/-! ### Corollary 1: Unconditional Coverage of Gallager's Expurgated Branch -/

lemma Eex_strictAnti {P R₁ R₂ : ℝ} (hP : 0 < P) (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    Eex R₂ P < Eex R₁ P := by
  unfold Eex awgnExpurgatedExponent
  have he : Real.exp (-2 * R₂) < Real.exp (-2 * R₁) := Real.exp_lt_exp.mpr (by linarith)
  have hs : Real.sqrt (1 - Real.exp (-2 * R₁)) < Real.sqrt (1 - Real.exp (-2 * R₂)) :=
    Real.sqrt_lt_sqrt (by linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * R₁ < 0)]) (by linarith)
  nlinarith

lemma Eex_le_quarter {P R : ℝ} (hP : 0 < P) (hR : 0 < R) : Eex R P ≤ P / 4 := by
  unfold Eex awgnExpurgatedExponent
  have : 0 ≤ Real.sqrt (1 - Real.exp (-2 * R)) := Real.sqrt_nonneg _
  nlinarith

lemma Eex_pos {P R : ℝ} (hP : 0 < P) (hR : 0 < R) : 0 < Eex R P := by
  unfold Eex awgnExpurgatedExponent
  have he : Real.exp (-2 * R) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs : Real.sqrt (1 - Real.exp (-2 * R)) < 1 := by
    rw [Real.sqrt_lt' one_pos]; linarith [Real.exp_pos (-2 * R)]
  nlinarith

lemma Rx_pos {P : ℝ} (hP : 0 < P) : 0 < Rx P := by
  unfold Rx awgnExpurgatedRateLimit
  have hs : 1 < Real.sqrt (1 + P ^ 2 / 4) := by rw [Real.lt_sqrt zero_le_one]; nlinarith
  have hlog : 0 < Real.log (1 / 2 + 1 / 2 * Real.sqrt (1 + P ^ 2 / 4)) := Real.log_pos (by linarith)
  linarith

/-- Global `t`-parametrization `P(t) = 4t / (1 - t²)` for `t ∈ (0, 1)`. -/
def paramP (t : ℝ) : ℝ := 4 * t / (1 - t ^ 2)

lemma paramP_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : 0 < paramP t := by
  unfold paramP; exact div_pos (by linarith) (by nlinarith)

lemma paramP_strictMono : StrictMonoOn paramP (Set.Ioo 0 1) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  unfold paramP
  rw [div_lt_div_iff₀ (by nlinarith [ht₁.1, ht₁.2]) (by nlinarith [ht₂.1, ht₂.2])]
  have hid : 4 * t₂ * (1 - t₁ ^ 2) - 4 * t₁ * (1 - t₂ ^ 2) = 4 * (t₂ - t₁) * (1 + t₁ * t₂) := by ring
  have h1t : 0 < 1 + t₁ * t₂ := by nlinarith [ht₁.1, ht₂.1]
  have hpos : 0 < 4 * (t₂ - t₁) * (1 + t₁ * t₂) := by nlinarith
  linarith

lemma paramP_surj {P : ℝ} (hP : 0 < P) : ∃ t ∈ Set.Ioo (0 : ℝ) 1, paramP t = P := by
  set S := Real.sqrt (1 + P ^ 2 / 4) with hS
  have hS1 : 1 < S := by rw [hS, Real.lt_sqrt zero_le_one]; nlinarith
  set t := (S - 1) / (P / 2) with ht
  have hSsq : S ^ 2 = 1 + P ^ 2 / 4 := Real.sq_sqrt (by positivity)
  have ht0 : 0 < t := div_pos (by linarith) (by linarith)
  have ht1 : t < 1 := by
    rw [ht, div_lt_one (by linarith)]
    have : S < 1 + P / 2 := by rw [hS, Real.sqrt_lt' (by linarith)]; nlinarith
    linarith
  refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
  unfold paramP
  have h1t2 : 1 - t ^ 2 = 2 * (S - 1) / (P ^ 2 / 4) := by
    rw [ht]; field_simp [hP.ne']; nlinarith [hSsq]
  rw [h1t2, ht]
  field_simp [hP.ne', (show S - 1 ≠ 0 by linarith)]

lemma Rx_paramP {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Rx (paramP t) = -(1 / 2 : ℝ) * Real.log (1 - t ^ 2) := by
  unfold Rx awgnExpurgatedRateLimit paramP
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  have hsq : 1 + (4 * t / (1 - t ^ 2)) ^ 2 / 4 = ((1 + t ^ 2) / (1 - t ^ 2)) ^ 2 := by
    field_simp [h1t.ne']; ring
  rw [hsq, Real.sqrt_sq (by positivity)]
  have harg : 1 / 2 + 1 / 2 * ((1 + t ^ 2) / (1 - t ^ 2)) = (1 - t ^ 2)⁻¹ := by
    field_simp [h1t.ne']; ring
  rw [harg, Real.log_inv]; ring

lemma Eex_Rx_paramP {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Eex (Rx (paramP t)) (paramP t) = t / (1 + t) := by
  unfold Eex awgnExpurgatedExponent
  rw [Rx_paramP ht0 ht1]
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  have hexp : Real.exp (-2 * (-(1 / 2 : ℝ) * Real.log (1 - t ^ 2))) = 1 - t ^ 2 := by
    rw [show -2 * (-(1 / 2 : ℝ) * Real.log (1 - t ^ 2)) = Real.log (1 - t ^ 2) by ring,
      Real.exp_log h1t]
  rw [hexp, show 1 - (1 - t ^ 2) = t ^ 2 by ring, Real.sqrt_sq ht0.le]
  unfold paramP
  field_simp [h1t.ne', (show 1 + t ≠ 0 by linarith)]; ring

/-- Helper function `x(t) = 1 - t - ((1 - t²)/(2t)) log(1 - t²)` in the `t`-parametrization. -/
def xParam (t : ℝ) : ℝ := 1 - t - (1 - t ^ 2) / (2 * t) * Real.log (1 - t ^ 2)

lemma xParam_mem_Ioo {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < xParam t ∧ xParam t < 1 := by
  unfold xParam
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  have hlog_neg : Real.log (1 - t ^ 2) < 0 := Real.log_neg h1t (by nlinarith)
  have hlog_lb : -(t ^ 2 / (1 - t ^ 2)) ≤ Real.log (1 - t ^ 2) := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1t)
    rw [Real.log_inv] at h1
    have h2 : (1 - t ^ 2)⁻¹ - 1 = t ^ 2 / (1 - t ^ 2) := by field_simp [h1t.ne']; ring
    linarith
  constructor
  · have : 0 < -((1 - t ^ 2) / (2 * t) * Real.log (1 - t ^ 2)) := by
      have hpos : 0 < (1 - t ^ 2) / (2 * t) := div_pos h1t (by linarith)
      nlinarith
    linarith
  · have hbound : -((1 - t ^ 2) / (2 * t) * Real.log (1 - t ^ 2)) ≤ t / 2 := by
      have h1 : (1 - t ^ 2) / (2 * t) * (-(t ^ 2 / (1 - t ^ 2))) ≤
          (1 - t ^ 2) / (2 * t) * Real.log (1 - t ^ 2) :=
        mul_le_mul_of_nonneg_left hlog_lb (div_nonneg h1t.le (by linarith))
      have h2 : (1 - t ^ 2) / (2 * t) * (-(t ^ 2 / (1 - t ^ 2))) = -t / 2 := by
        field_simp [h1t.ne', ht0.ne']
      linarith
    linarith

lemma xParam_strictAnti : StrictAntiOn xParam (Set.Ioo 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) ?_ ?_
  · unfold xParam
    refine ContinuousOn.sub (continuousOn_const.sub continuousOn_id) ?_
    refine ContinuousOn.mul ?_ ?_
    · exact (continuousOn_const.sub (continuousOn_pow 2)).div
        (continuousOn_const.mul continuousOn_id) (fun t ht => mul_ne_zero two_ne_zero ht.1.ne')
    · exact Real.continuousOn_log.comp (continuousOn_const.sub (continuousOn_pow 2))
        (fun t ht => Set.mem_compl_singleton_iff.mpr (by
          have : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
          exact this.ne'))
  · intro t ht
    rw [interior_Ioo] at ht
    have ht0 : 0 < t := ht.1; have ht1 : t < 1 := ht.2
    have h1t : 0 < 1 - t ^ 2 := by nlinarith
    have hd : HasDerivAt xParam ((1 + t ^ 2) / (2 * t ^ 2) * Real.log (1 - t ^ 2)) t := by
      unfold xParam
      have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) t :=
        (hasDerivAt_id t).const_sub 1
      have h2 : HasDerivAt (fun u : ℝ => (1 - u ^ 2) / (2 * u))
          (-(1 + t ^ 2) / (2 * t ^ 2)) t := by
        have ha : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-2 * t) t := by
          have := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)
          convert this using 1; ring
        have hb : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by
          simpa using (hasDerivAt_id t).const_mul 2
        convert ha.div hb (by linarith : 2 * t ≠ 0) using 1
        field_simp [ht0.ne']; ring
      have h3 : HasDerivAt (fun u : ℝ => Real.log (1 - u ^ 2)) (-2 * t / (1 - t ^ 2)) t := by
        have ha : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-2 * t) t := by
          have := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)
          convert this using 1; ring
        exact ha.log h1t.ne'
      convert h1.sub (h2.mul h3) using 1
      field_simp [ht0.ne', h1t.ne']; ring
    rw [hd.deriv]
    have hlog_neg : Real.log (1 - t ^ 2) < 0 := Real.log_neg h1t (by nlinarith)
    have hpos : 0 < (1 + t ^ 2) / (2 * t ^ 2) := by positivity
    nlinarith

lemma neg_log_div_t_strictMono :
    StrictMonoOn (fun t : ℝ => -Real.log (1 - t ^ 2) / t) (Set.Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ ?_
  · refine ContinuousOn.div ?_ continuousOn_id (fun t ht => ht.1.ne')
    exact (Real.continuousOn_log.comp (continuousOn_const.sub (continuousOn_pow 2))
      (fun t ht => Set.mem_compl_singleton_iff.mpr (by
        have : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        exact this.ne'))).neg
  · intro t ht
    rw [interior_Ioo] at ht
    have ht0 : 0 < t := ht.1; have ht1 : t < 1 := ht.2
    have h1t : 0 < 1 - t ^ 2 := by nlinarith
    have hd : HasDerivAt (fun u : ℝ => -Real.log (1 - u ^ 2) / u)
        ((2 * t ^ 2 / (1 - t ^ 2) + Real.log (1 - t ^ 2)) / t ^ 2) t := by
      have ha : HasDerivAt (fun u : ℝ => -Real.log (1 - u ^ 2)) (2 * t / (1 - t ^ 2)) t := by
        have h1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-2 * t) t := by
          have := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)
          convert this using 1; ring
        have h := (h1.log h1t.ne').neg
        convert h using 1; ring
      have hq : HasDerivAt (fun u : ℝ => -Real.log (1 - u ^ 2) / u)
          ((2 * t / (1 - t ^ 2) * t - -Real.log (1 - t ^ 2) * 1) / t ^ 2) t :=
        ha.div (hasDerivAt_id t) ht0.ne'
      convert hq using 1
      field_simp [ht0.ne', h1t.ne']; ring
    rw [hd.deriv]
    have hlog_lb : -(t ^ 2 / (1 - t ^ 2)) ≤ Real.log (1 - t ^ 2) := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1t)
      rw [Real.log_inv] at h1
      have h2 : (1 - t ^ 2)⁻¹ - 1 = t ^ 2 / (1 - t ^ 2) := by field_simp [h1t.ne']; ring
      linarith
    have hnum : 0 < 2 * t ^ 2 / (1 - t ^ 2) + Real.log (1 - t ^ 2) := by
      have hpos : 0 < t ^ 2 / (1 - t ^ 2) := div_pos (by positivity) h1t
      have h2eq : 2 * t ^ 2 / (1 - t ^ 2) = 2 * (t ^ 2 / (1 - t ^ 2)) := by ring
      linarith
    exact div_pos hnum (by positivity)

lemma muP_branch_ratio_formula {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    muP (Eex (Rx (paramP t)) (paramP t)) (Rx (paramP t)) (paramP t) / t ^ 2 =
      1 / (t * (1 + t) * (2 - (1 - t) / (xParam t * (2 - xParam t)))) := by
  have hP := paramP_pos ht0 ht1
  have hRx := Rx_paramP ht0 ht1
  have hFx := Eex_Rx_paramP ht0 ht1
  have hx_eq : 4 * (Eex (Rx (paramP t)) (paramP t) + Rx (paramP t)) / paramP t = xParam t := by
    rw [hFx, hRx]; unfold paramP xParam
    have h1t : 1 - t ^ 2 ≠ 0 := by nlinarith
    field_simp [h1t, ht0.ne', (show 1 + t ≠ 0 by linarith)]; ring
  have hx_mem := xParam_mem_Ioo ht0 ht1
  have hs_eq : sMax (Eex (Rx (paramP t)) (paramP t)) (Rx (paramP t)) (paramP t) =
      xParam t * (2 - xParam t) := by
    unfold sMax
    have hle : 4 * (Eex (Rx (paramP t)) (paramP t) + Rx (paramP t)) ≤ paramP t := by
      rw [← div_le_one hP, hx_eq]; exact hx_mem.2.le
    rw [if_pos hle, hx_eq]
  have hd_eq : 4 * Eex (Rx (paramP t)) (paramP t) / paramP t = 1 - t := by
    rw [hFx]; unfold paramP
    have h1t : 1 - t ^ 2 ≠ 0 := by nlinarith
    field_simp [h1t, ht0.ne', (show 1 + t ≠ 0 by linarith)]; ring
  unfold muP
  rw [hs_eq, hd_eq, hFx]
  have hspos : 0 < xParam t * (2 - xParam t) := by nlinarith [hx_mem.1, hx_mem.2]
  have hden : 0 < 2 * (xParam t * (2 - xParam t)) - (1 - t) := by
    have h1t : 1 - t ≤ xParam t := by
      unfold xParam
      have h1 : 0 < 1 - t ^ 2 := by nlinarith
      have hlog : Real.log (1 - t ^ 2) < 0 := Real.log_neg h1 (by nlinarith)
      have : 0 < (1 - t ^ 2) / (2 * t) := div_pos h1 (by linarith)
      nlinarith
    nlinarith [hx_mem.1, hx_mem.2]
  have hden2_eq : 2 - (1 - t) / (xParam t * (2 - xParam t)) =
      (2 * (xParam t * (2 - xParam t)) - (1 - t)) / (xParam t * (2 - xParam t)) := by
    rw [eq_div_iff hspos.ne', sub_mul, div_mul_cancel₀ _ hspos.ne']
  rw [hden2_eq]
  field_simp [ht0.ne', (show 1 + t ≠ 0 by linarith), hspos.ne', hden.ne']

/-- `t ↦ muP (Eex (Rx (paramP t)) (paramP t)) (Rx (paramP t)) (paramP t) / t²` is
    globally strictly decreasing on `(0, 1)`. -/
lemma muP_branch_ratio_strictAnti :
    StrictAntiOn (fun t : ℝ =>
      muP (Eex (Rx (paramP t)) (paramP t)) (Rx (paramP t)) (paramP t) / t ^ 2) (Set.Ioo 0 1) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  dsimp only
  rw [muP_branch_ratio_formula ht₁.1 ht₁.2, muP_branch_ratio_formula ht₂.1 ht₂.2]
  have h1m1 : 0 < 1 - t₁ := by linarith [ht₁.2]
  have h1m2 : 0 < 1 - t₂ := by linarith [ht₂.2]
  have hx1 := xParam_mem_Ioo ht₁.1 ht₁.2
  have hx2 := xParam_mem_Ioo ht₂.1 ht₂.2
  have hdiv_inc : xParam t₁ / (1 - t₁) < xParam t₂ / (1 - t₂) := by
    have heq : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        xParam t / (1 - t) = 1 + ((1 + t) / 2) * (-Real.log (1 - t ^ 2) / t) := by
      intro t ht; unfold xParam
      have h1t : 1 - t ≠ 0 := by linarith [ht.2]
      field_simp [h1t, ht.1.ne']; ring
    rw [heq t₁ ht₁, heq t₂ ht₂]
    have hg := neg_log_div_t_strictMono ht₁ ht₂ hlt
    have hg1_pos : 0 < -Real.log (1 - t₁ ^ 2) / t₁ := by
      have h1t : 0 < 1 - t₁ ^ 2 := by nlinarith [ht₁.1, ht₁.2]
      exact div_pos (neg_pos.mpr (Real.log_neg h1t (by nlinarith [ht₁.1]))) ht₁.1
    nlinarith [ht₁.1, ht₂.1]
  have h2x_inc : 2 - xParam t₁ < 2 - xParam t₂ := by linarith [xParam_strictAnti ht₁ ht₂ hlt]
  have hs_div_inc : xParam t₁ * (2 - xParam t₁) / (1 - t₁) <
      xParam t₂ * (2 - xParam t₂) / (1 - t₂) := by
    have h1 : xParam t₁ * (2 - xParam t₁) / (1 - t₁) = (xParam t₁ / (1 - t₁)) * (2 - xParam t₁) := by ring
    have h2 : xParam t₂ * (2 - xParam t₂) / (1 - t₂) = (xParam t₂ / (1 - t₂)) * (2 - xParam t₂) := by ring
    rw [h1, h2]
    have ha : 0 < xParam t₁ / (1 - t₁) := div_pos hx1.1 h1m1
    have hb : 0 < 2 - xParam t₁ := by linarith [hx1.2]
    nlinarith
  have hrec_dec : (1 - t₂) / (xParam t₂ * (2 - xParam t₂)) <
      (1 - t₁) / (xParam t₁ * (2 - xParam t₁)) := by
    have hs1 : 0 < xParam t₁ * (2 - xParam t₁) := by nlinarith [hx1.1, hx1.2]
    have hs2 : 0 < xParam t₂ * (2 - xParam t₂) := by nlinarith [hx2.1, hx2.2]
    rw [div_lt_div_iff₀ hs2 hs1]
    rw [div_lt_div_iff₀ h1m1 h1m2] at hs_div_inc
    linarith
  have hden1 : 0 < 2 - (1 - t₁) / (xParam t₁ * (2 - xParam t₁)) := by
    have h1t : 1 - t₁ ≤ xParam t₁ := by
      unfold xParam
      have h1 : 0 < 1 - t₁ ^ 2 := by nlinarith [ht₁.1, ht₁.2]
      have hlog : Real.log (1 - t₁ ^ 2) < 0 := Real.log_neg h1 (by nlinarith [ht₁.1])
      have : 0 < (1 - t₁ ^ 2) / (2 * t₁) := div_pos h1 (by linarith [ht₁.1])
      nlinarith
    have hs1 : 0 < xParam t₁ * (2 - xParam t₁) := by nlinarith [hx1.1, hx1.2]
    have : (1 - t₁) / (xParam t₁ * (2 - xParam t₁)) ≤ 1 := by
      rw [div_le_one hs1]; nlinarith [hx1.1, hx1.2]
    linarith
  have hprod_lt : t₁ * (1 + t₁) * (2 - (1 - t₁) / (xParam t₁ * (2 - xParam t₁))) <
      t₂ * (1 + t₂) * (2 - (1 - t₂) / (xParam t₂ * (2 - xParam t₂))) := by
    have ht_lt : t₁ * (1 + t₁) < t₂ * (1 + t₂) := by nlinarith [ht₁.1, ht₂.1]
    have hpos1 : 0 < t₁ * (1 + t₁) := mul_pos ht₁.1 (by linarith [ht₁.1])
    nlinarith
  exact one_div_lt_one_div_of_lt (mul_pos (mul_pos ht₁.1 (by linarith [ht₁.1])) hden1) hprod_lt

private lemma psiP_Eex_anti {P R₁ R₂ : ℝ} (hP : 0 < P) (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    psiP (Eex R₂ P) R₂ P ≤ psiP (Eex R₁ P) R₁ P := by
  have hE2 := Eex_pos hP (lt_trans hR₁ hR₁₂)
  have hE12 := Eex_strictAnti hP hR₁ hR₁₂
  have hE1P := Eex_le_quarter hP hR₁
  have hmu : muP (Eex R₂ P) R₂ P < muP (Eex R₁ P) R₁ P :=
    lt_of_le_of_lt (muP_anti_R hP hE2.le (hE12.le.trans hE1P) hR₁ hR₁₂.le)
      (muP_mono_F hP hR₁ hE2.le hE12 hE1P)
  unfold psiP
  split_ifs with h1 h2
  · exact EReal.coe_le_coe_iff.mpr (by
      have := Real.log_lt_log (by linarith) (by linarith : 1 - muP (Eex R₁ P) R₁ P < 1 - muP (Eex R₂ P) R₂ P)
      linarith)
  · exact le_top
  · exfalso; linarith
  · exact le_rfl

private lemma Rcert_mem {P : ℝ} (hP : 0 < P) :
    0 < Rcert P ∧ Rcert P ≤ Rx P ∧ (Rcert P : EReal) ≤ psiP (Eex (Rcert P) P) (Rcert P) P := by
  set R₀ := min (Rx P) (min (1 / 8 : ℝ) (P / 32))
  have hR₀_pos : 0 < R₀ := lt_min (Rx_pos hP) (lt_min (by norm_num) (by positivity))
  have hR₀_le_Rx : R₀ ≤ Rx P := min_le_left _ _
  have hR₀_le_18 : R₀ ≤ 1 / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hR₀_le_P32 : R₀ ≤ P / 32 := (min_le_right _ _).trans (min_le_right _ _)
  have hE_ge : P / 8 ≤ Eex R₀ P := by
    unfold Eex awgnExpurgatedExponent
    have h1 : 1 - Real.exp (-2 * R₀) ≤ 2 * R₀ := by linarith [Real.add_one_le_exp (-2 * R₀)]
    have h2 : Real.sqrt (1 - Real.exp (-2 * R₀)) ≤ 1 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    nlinarith
  have hpsi := psiP_ge_psiUniv hP hR₀_pos (Eex_pos hP hR₀_pos) (Eex_le_quarter hP hR₀_pos)
  have hR₀_psi : (R₀ : EReal) ≤ psiP (Eex R₀ P) R₀ P := by
    have h1 : (R₀ : EReal) ≤ ((Eex R₀ P * (Eex R₀ P + R₀) / (3 * Eex R₀ P + 4 * R₀) : ℝ) : EReal) :=
      EReal.coe_le_coe_iff.mpr (by linarith [hpsi.2.2.2])
    exact h1.trans (hpsi.2.2.1.le.trans hpsi.1)
  set S_cert := { R : ℝ | 0 < R ∧ R ≤ Rx P ∧ (R : EReal) ≤ psiP (Eex R P) R P }
  have hne : S_cert.Nonempty := ⟨R₀, hR₀_pos, hR₀_le_Rx, hR₀_psi⟩
  have hbdd : BddAbove S_cert := ⟨Rx P, fun R hR => hR.2.1⟩
  have hRc_pos : 0 < Rcert P := lt_of_lt_of_le hR₀_pos (le_csSup hbdd ⟨hR₀_pos, hR₀_le_Rx, hR₀_psi⟩)
  have hRc_le : Rcert P ≤ Rx P := csSup_le hne (fun R hR => hR.2.1)
  refine ⟨hRc_pos, hRc_le, ?_⟩
  have hiff : ∀ R : ℝ, 0 < R → ((R : EReal) ≤ psiP (Eex R P) R P ↔
      1 - Real.exp (-2 * R) ≤ muP (Eex R P) R P) := by
    intro R hR; unfold psiP; split_ifs with hlt
    · rw [EReal.coe_le_coe_iff]
      constructor
      · intro h
        have h1 : Real.log (1 - muP (Eex R P) R P) ≤ -2 * R := by linarith
        have h2 : 1 - muP (Eex R P) R P ≤ Real.exp (-2 * R) := by
          rw [← Real.exp_log (by linarith : 0 < 1 - muP (Eex R P) R P)]
          exact Real.exp_le_exp.mpr h1
        linarith
      · intro h
        have h1 : Real.log (1 - muP (Eex R P) R P) ≤ Real.log (Real.exp (-2 * R)) :=
          Real.log_le_log (by linarith) (by linarith)
        rw [Real.log_exp] at h1; linarith
    · push Not at hlt; simp only [le_top, true_iff]; linarith [Real.exp_pos (-2 * R)]
  rw [hiff (Rcert P) hRc_pos]
  by_contra hlt; push Not at hlt
  have hcont_E : ContinuousOn (fun R : ℝ => Eex R P) (Set.Ioi 0) := by
    unfold Eex awgnExpurgatedExponent; fun_prop
  have hcont_mu : ContinuousOn (fun R : ℝ => muP (Eex R P) R P) (Set.Ioi 0) := by
    refine (continuousOn_muP hP).comp (f := fun R => (Eex R P, R))
      (hcont_E.prodMk continuousOn_id) (fun R hR => ⟨⟨(Eex_pos hP hR).le, Eex_le_quarter hP hR⟩, hR⟩)
  have hcont_diff : ContinuousAt (fun R : ℝ => (1 - Real.exp (-2 * R)) - muP (Eex R P) R P) (Rcert P) :=
    ((continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousAt).sub
      (hcont_mu.continuousAt (Ioi_mem_nhds hRc_pos))
  obtain ⟨δ, hδpos, hball⟩ := Metric.continuousAt_iff.mp hcont_diff
    (((1 - Real.exp (-2 * Rcert P)) - muP (Eex (Rcert P) P) (Rcert P) P) / 2) (by linarith)
  obtain ⟨R₁, hR₁_mem, hR₁_gt⟩ := exists_lt_of_lt_csSup hne (by linarith : Rcert P - δ < Rcert P)
  have hR₁_le : R₁ ≤ Rcert P := le_csSup hbdd hR₁_mem
  have hdist : dist R₁ (Rcert P) < δ := by
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
  have hdiff := hball hdist
  rw [Real.dist_eq] at hdiff
  have hR₁_ineq := (hiff R₁ hR₁_mem.1).mp hR₁_mem.2.2
  linarith [(abs_lt.mp hdiff).1]

private lemma corollary1_part2 :
    ∃! Pcone : ℝ, 0 < Pcone ∧ ∀ P : ℝ, 0 < P → (Rcert P = Rx P ↔ P ≤ Pcone) := by
  let φ : ℝ → ℝ := fun t =>
    muP (Eex (Rx (paramP t)) (paramP t)) (Rx (paramP t)) (paramP t) / t ^ 2
  have hiff_t : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (Rcert (paramP t) = Rx (paramP t) ↔ 1 ≤ φ t) := by
    intro t ht
    have hP := paramP_pos ht.1 ht.2
    have hRx := Rx_paramP ht.1 ht.2
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have h1e : 1 - Real.exp (-2 * Rx (paramP t)) = t ^ 2 := by
      rw [hRx, show -2 * (-(1 / 2 : ℝ) * Real.log (1 - t ^ 2)) = Real.log (1 - t ^ 2) by ring,
        Real.exp_log h1t]; ring
    have hpsi_iff : (Rx (paramP t) : EReal) ≤
        psiP (Eex (Rx (paramP t)) (paramP t)) (Rx (paramP t)) (paramP t) ↔ 1 ≤ φ t := by
      unfold psiP φ; split_ifs with hlt
      · rw [EReal.coe_le_coe_iff, one_le_div (sq_pos_of_pos ht.1)]
        constructor
        · intro h
          have h1 : Real.log (1 - muP (Eex (Rx (paramP t)) (paramP t)) (Rx (paramP t)) (paramP t)) ≤
              -2 * Rx (paramP t) := by linarith
          have h2 : 1 - muP (Eex (Rx (paramP t)) (paramP t)) (Rx (paramP t)) (paramP t) ≤
              Real.exp (-2 * Rx (paramP t)) := by
            rw [← Real.exp_log (by linarith : 0 < 1 - muP (Eex (Rx (paramP t)) (paramP t)) (Rx (paramP t)) (paramP t))]
            exact Real.exp_le_exp.mpr h1
          linarith
        · intro h
          have h1 : Real.log (1 - muP (Eex (Rx (paramP t)) (paramP t)) (Rx (paramP t)) (paramP t)) ≤
              Real.log (Real.exp (-2 * Rx (paramP t))) := Real.log_le_log (by linarith) (by linarith)
          rw [Real.log_exp] at h1; linarith
      · push Not at hlt; simp only [le_top, true_iff]
        rw [one_le_div (sq_pos_of_pos ht.1)]; nlinarith [ht.1, ht.2]
    constructor
    · intro heq; have hm := (Rcert_mem hP).2.2; rw [heq] at hm; exact hpsi_iff.mp hm
    · intro h1; have hm := hpsi_iff.mpr h1
      exact le_antisymm (Rcert_mem hP).2.1
        (le_csSup ⟨Rx (paramP t), fun _ h => h.2.1⟩ ⟨Rx_pos hP, le_rfl, hm⟩)
  have hcont_φ : ContinuousOn φ (Set.Ioo 0 1) := by
    refine ContinuousOn.congr ?_ (fun t ht => muP_branch_ratio_formula ht.1 ht.2)
    have hcont_x : ContinuousOn xParam (Set.Ioo 0 1) := by
      unfold xParam
      refine (continuousOn_const.sub continuousOn_id).sub ?_
      exact ((continuousOn_const.sub (continuousOn_pow 2)).div
        (continuousOn_const.mul continuousOn_id)
        (fun t (ht : t ∈ Set.Ioo (0 : ℝ) 1) => mul_ne_zero two_ne_zero ht.1.ne')).mul
        (Real.continuousOn_log.comp (continuousOn_const.sub (continuousOn_pow 2))
          (fun t ht => Set.mem_compl_singleton_iff.mpr (by
            have : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
            exact this.ne')))
    refine continuousOn_const.div ?_ ?_
    · exact (continuousOn_id.mul (continuousOn_const.add continuousOn_id)).mul
        (continuousOn_const.sub ((continuousOn_const.sub continuousOn_id).div
          (hcont_x.mul (continuousOn_const.sub hcont_x))
          (fun t ht => by
            dsimp only
            have hx := xParam_mem_Ioo ht.1 ht.2
            exact (show 0 < xParam t * (2 - xParam t) by nlinarith [hx.1, hx.2]).ne')))
    · intro t ht
      dsimp only
      have hx := xParam_mem_Ioo ht.1 ht.2
      have hspos : 0 < xParam t * (2 - xParam t) := by nlinarith [hx.1, hx.2]
      have h1t : 1 - t ≤ xParam t := by
        unfold xParam
        have h1 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        have hlog : Real.log (1 - t ^ 2) < 0 := Real.log_neg h1 (by nlinarith [ht.1])
        have : 0 < (1 - t ^ 2) / (2 * t) := div_pos h1 (by linarith [ht.1])
        nlinarith
      have hden : 0 < 2 - (1 - t) / (xParam t * (2 - xParam t)) := by
        have : (1 - t) / (xParam t * (2 - xParam t)) ≤ 1 := by
          rw [div_le_one hspos]; nlinarith [hx.1, hx.2]
        linarith
      have h1pt : 0 < 1 + t := by linarith [ht.1]
      exact (mul_pos (mul_pos ht.1 h1pt) hden).ne'
  have hφ_lo : 1 < φ (1 / 4) := by
    have ht : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hP := paramP_pos ht.1 ht.2
    have hF := Eex_Rx_paramP ht.1 ht.2
    have hmu := muP_gt_muUniv hP (Rx_pos hP) (Eex_pos hP (Rx_pos hP)) (Eex_le_quarter hP (Rx_pos hP))
    unfold φ; rw [one_lt_div (by norm_num)]
    have : Eex (Rx (paramP (1 / 4))) (paramP (1 / 4)) / 2 = 1 / 10 := by rw [hF]; norm_num
    linarith [hmu.1, hmu.2]
  have hφ_hi : φ (9 / 10) < 1 := by
    have ht : (9 / 10 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hx_mem := xParam_mem_Ioo ht.1 ht.2
    change muP (Eex (Rx (paramP (9 / 10))) (paramP (9 / 10))) (Rx (paramP (9 / 10))) (paramP (9 / 10)) /
      (9 / 10 : ℝ) ^ 2 < 1
    rw [muP_branch_ratio_formula ht.1 ht.2]
    have hspos : 0 < xParam (9 / 10) * (2 - xParam (9 / 10)) := by nlinarith [hx_mem.1, hx_mem.2]
    have h1t : 1 - (9 / 10 : ℝ) ≤ xParam (9 / 10) := by
      unfold xParam
      have hlog : Real.log (1 - (9 / 10 : ℝ) ^ 2) < 0 := Real.log_neg (by norm_num) (by norm_num)
      nlinarith
    have hfrac : (1 - (9 / 10 : ℝ)) / (xParam (9 / 10) * (2 - xParam (9 / 10))) ≤ 1 := by
      rw [div_le_one hspos]; nlinarith [hx_mem.1, hx_mem.2]
    rw [div_lt_one (by nlinarith)]; nlinarith
  have hivt := intermediate_value_Icc' (a := (1 / 4 : ℝ)) (b := (9 / 10 : ℝ)) (by norm_num)
    (hcont_φ.mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩))
  obtain ⟨tstar, htstar_Icc, htstar_eq⟩ := hivt ⟨hφ_hi.le, hφ_lo.le⟩
  have htstar_Ioo : tstar ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [htstar_Icc.1], by linarith [htstar_Icc.2]⟩
  refine ⟨paramP tstar, ⟨paramP_pos htstar_Ioo.1 htstar_Ioo.2, ?_⟩, ?_⟩
  · intro P hP
    obtain ⟨t, ht, rfl⟩ := paramP_surj hP
    rw [hiff_t t ht]
    constructor
    · intro h1
      have hle : t ≤ tstar := by
        by_contra hgt; push Not at hgt
        have := muP_branch_ratio_strictAnti htstar_Ioo ht hgt
        change φ t < φ tstar at this; linarith
      rcases hle.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (paramP_strictMono ht htstar_Ioo hlt).le
    · intro hPle
      have hle : t ≤ tstar := by
        by_contra hgt; push Not at hgt
        have := paramP_strictMono htstar_Ioo ht hgt; linarith
      rcases hle.eq_or_lt with rfl | hlt
      · exact htstar_eq.ge
      · have := muP_branch_ratio_strictAnti ht htstar_Ioo hlt
        change φ tstar < φ t at this; linarith
  · rintro P' ⟨hP'pos, hP'iff⟩
    have h1 := (hP'iff (paramP tstar) (paramP_pos htstar_Ioo.1 htstar_Ioo.2)).mp
      ((hiff_t tstar htstar_Ioo).mpr htstar_eq.ge)
    obtain ⟨t', ht', rfl⟩ := paramP_surj hP'pos
    have h2 := (hiff_t t' ht').mp ((hP'iff (paramP t') hP'pos).mpr le_rfl)
    have hle : t' ≤ tstar := by
      by_contra hgt; push Not at hgt
      have := muP_branch_ratio_strictAnti htstar_Ioo ht' hgt
      change φ t' < φ tstar at this; linarith
    have hge : paramP t' ≤ paramP tstar := by
      rcases hle.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (paramP_strictMono ht' htstar_Ioo hlt).le
    linarith

private lemma corollary1_part3 {P : ℝ} (hP : 0 < P) :
    0 ≤ Rx P - Rcert P ∧ Rx P - Rcert P < Real.log 2 := by
  obtain ⟨hRc_pos, hRc_le, _⟩ := Rcert_mem hP
  refine ⟨by linarith, ?_⟩
  by_cases hRx_le : Rx P ≤ Real.log 2
  · linarith
  · push Not at hRx_le
    set S := Real.sqrt (1 + P ^ 2 / 4) with hS
    have hS_gt7 : 7 < S := by
      unfold Rx awgnExpurgatedRateLimit at hRx_le
      have h1 : Real.log 4 < Real.log (1 / 2 + 1 / 2 * S) := by
        have : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
        linarith
      have h2 : 4 < 1 / 2 + 1 / 2 * S := (Real.log_lt_log_iff (by norm_num) (by positivity)).mp h1
      linarith
    have hP_gt8 : 8 < P := by
      by_contra hle; push Not at hle
      have : 1 + P ^ 2 / 4 ≤ 17 := by nlinarith
      have : S ≤ Real.sqrt 17 := Real.sqrt_le_sqrt this
      have : Real.sqrt 17 < 7 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    set R := Rx P - Real.log 2
    have hR_pos : 0 < R := by linarith
    have hE_gt2 : 2 < Eex R P := by
      unfold Eex awgnExpurgatedExponent
      have hS_lt : S < P / 2 + 1 / P := by
        rw [hS, Real.sqrt_lt' (by positivity)]
        have : (P / 2 + 1 / P) ^ 2 = 1 + P ^ 2 / 4 + 1 / P ^ 2 := by field_simp [hP.ne']; ring
        have : 0 < 1 / P ^ 2 := by positivity
        linarith
      have hprod : (16 * P - 64) * (1 + S) < 8 * P ^ 2 := by
        have h1 : (16 * P - 64) * (1 + S) < (16 * P - 64) * (1 + P / 2 + 1 / P) :=
          mul_lt_mul_of_pos_left (by linarith) (by linarith)
        have h2 : (16 * P - 64) * (1 + P / 2 + 1 / P) = 8 * P ^ 2 - 16 * P - 48 - 64 / P := by
          field_simp [hP.ne']; ring
        have : 0 < 64 / P := by positivity
        linarith
      have hexp_Rx : Real.exp (-2 * Rx P) = 2 / (1 + S) := by
        unfold Rx awgnExpurgatedRateLimit
        rw [show -2 * ((1 / 2 : ℝ) * Real.log (1 / 2 + 1 / 2 * S)) =
            -Real.log (1 / 2 + 1 / 2 * S) by ring, Real.exp_neg, Real.exp_log (by positivity)]
        field_simp [(show 1 + S ≠ 0 by positivity)]
      have hexp_R : Real.exp (-2 * R) = 8 / (1 + S) := by
        rw [show -2 * R = -2 * Rx P + 2 * Real.log 2 by ring, Real.exp_add, hexp_Rx,
          show 2 * Real.log 2 = Real.log (2 ^ 2) by rw [Real.log_pow]; ring,
          Real.exp_log (by norm_num)]; ring
      have h1m : 1 - Real.exp (-2 * R) < (1 - 8 / P) ^ 2 := by
        rw [hexp_R]
        have hdiv : 16 / P - 64 / P ^ 2 < 8 / (1 + S) := by
          rw [show 16 / P - 64 / P ^ 2 = (16 * P - 64) / P ^ 2 by field_simp [hP.ne'],
            div_lt_div_iff₀ (by positivity) (by positivity)]
          linarith
        have hsq : (1 - 8 / P) ^ 2 = 1 - (16 / P - 64 / P ^ 2) := by ring
        linarith
      have hsqrt : Real.sqrt (1 - Real.exp (-2 * R)) < 1 - 8 / P := by
        have h8P : 8 / P < 1 := (div_lt_one hP).mpr hP_gt8
        rw [Real.sqrt_lt' (by linarith)]
        exact h1m
      have hrew : P / 4 * (1 - (1 - 8 / P)) = 2 := by field_simp [hP.ne']; ring
      nlinarith
    have hcont : ContinuousAt (fun r => Eex r P) R := by
      unfold Eex awgnExpurgatedExponent; fun_prop
    obtain ⟨δ, hδpos, hball⟩ := Metric.continuousAt_iff.mp hcont ((Eex R P - 2) / 2) (by linarith)
    set R' := min (Rx P) (R + δ / 2)
    have hR'_gt : R < R' := lt_min (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]) (by linarith)
    have hR'_le : R' ≤ Rx P := min_le_left _ _
    have hR'_pos : 0 < R' := lt_trans hR_pos hR'_gt
    have hdist : dist R' R < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      have : R' ≤ R + δ / 2 := min_le_right _ _; linarith
    have hE'_ge2 : 2 ≤ Eex R' P := by linarith [(abs_lt.mp (hball hdist)).1]
    have hpsi_top : (R' : EReal) ≤ psiP (Eex R' P) R' P := by
      have h1 := (psiUniv_eq_top_of_ge_two hR'_pos hE'_ge2).1
      have h2 := (psiP_ge_psiUniv hP hR'_pos (Eex_pos hP hR'_pos) (Eex_le_quarter hP hR'_pos)).1
      rw [h1] at h2; exact le_top.trans h2
    have hR'_le_Rc : R' ≤ Rcert P :=
      le_csSup ⟨Rx P, fun _ h => h.2.1⟩ ⟨hR'_pos, hR'_le, hpsi_top⟩
    linarith

private lemma corollary1_part4_mu_lt {P R c μ_cap δc u : ℝ}
    (hP : 0 < P) (hR : 0 < R) (hc_pos : 0 < c) (hc_lt1 : c < 1)
    (hμ_lt1 : μ_cap < 1) (hδc_eq : δc = μ_cap - c) (hδc_pos : 0 < δc)
    (hu_nn : 0 ≤ u) (hu_le_δ : u ≤ δc / 16) (hu_le_half : u ≤ 1 / 4)
    (hR_ge : 16 / δc < R) (hP_ge : 64 / δc ≤ P)
    (hE_ub : Eex R P ≤ 2 * c + 2 * c * u) :
    muP (Eex R P) R P < μ_cap := by
  set F := Eex R P
  have hF0 : 0 < F := Eex_pos hP hR
  have hFP : F ≤ P / 4 := Eex_le_quarter hP hR
  have hF_le3 : F ≤ 3 := by nlinarith
  have hspos := sMax_pos hP hR hF0.le
  have hden := cone_denom_pos hP hR hF0.le hFP
  have hratio : (4 * F / P) / sMax F R P ≤ max (F / R) (4 * F / P) := by
    unfold sMax; split_ifs with h
    · set x := 4 * (F + R) / P
      have hx1 : x ≤ 1 := (div_le_one hP).mpr h
      have hx0 : 0 < x := by positivity
      have hs_ge : x ≤ x * (2 - x) := by nlinarith
      have h1 : (4 * F / P) / (x * (2 - x)) ≤ (4 * F / P) / x :=
        div_le_div_of_nonneg_left (by positivity) hx0 hs_ge
      have h2 : (4 * F / P) / x = F / (F + R) := by
        simp only [x]; field_simp [hP.ne', (show F + R ≠ 0 by linarith)]
      have h3 : F / (F + R) ≤ F / R := div_le_div_of_nonneg_left hF0.le hR (by linarith)
      exact (h1.trans (h2.le.trans h3)).trans (le_max_left _ _)
    · rw [div_one]; exact le_max_right _ _
  have hFR_le : F / R ≤ δc / 4 := by
    rw [div_le_iff₀ hR]
    have h1 : 16 < R * δc := (div_lt_iff₀ hδc_pos).mp hR_ge
    calc F ≤ 3 := hF_le3
      _ ≤ 16 / 4 := by norm_num
      _ ≤ (R * δc) / 4 := by linarith [h1]
      _ = δc / 4 * R := by ring
  have h4FP_le : 4 * F / P ≤ δc / 4 := by
    rw [div_le_iff₀ hP]
    have h1 : 64 ≤ P * δc := (div_le_iff₀ hδc_pos).mp hP_ge
    calc 4 * F ≤ 4 * 3 := by linarith [hF_le3]
      _ ≤ 64 / 4 := by norm_num
      _ ≤ (P * δc) / 4 := by linarith [h1]
      _ = δc / 4 * P := by ring
  have hrat_le : (4 * F / P) / sMax F R P ≤ δc / 4 := hratio.trans (max_le hFR_le h4FP_le)
  have hrew : muP F R P = F / (2 - (4 * F / P) / sMax F R P) := by
    unfold muP; field_simp [hspos.ne', hden.ne']
  rw [hrew, div_lt_iff₀ (by linarith)]
  have h1 : 2 * c * u ≤ δc / 8 := by
    calc 2 * c * u ≤ 2 * 1 * (δc / 16) :=
          mul_le_mul (by linarith : 2 * c ≤ 2 * 1) hu_le_δ hu_nn (by norm_num)
      _ = δc / 8 := by ring
  have h2 : μ_cap * ((4 * F / P) / sMax F R P) ≤ δc / 4 := by
    calc μ_cap * ((4 * F / P) / sMax F R P) ≤ 1 * (δc / 4) :=
          mul_le_mul hμ_lt1.le hrat_le (by positivity) zero_le_one
      _ = δc / 4 := one_mul _
  linarith

private lemma corollary1_part4 :
    Tendsto (fun P : ℝ => Rx P - Rcert P) atTop (𝓝 (Real.log 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set Δ := max (Real.log 2 - ε / 2) (Real.log 2 / 2)
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hΔ_lt : Δ < Real.log 2 := max_lt (by linarith) (by linarith)
  have hΔ_ge : Real.log 2 - ε < Δ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  set c := (1 / 4 : ℝ) * Real.exp (2 * Δ) with hc
  have hc_lt1 : c < 1 := by
    have : Real.exp (2 * Δ) < 4 := by
      have h4 : Real.exp (2 * Real.log 2) = 4 := by
        rw [show 2 * Real.log 2 = Real.log (2 ^ 2) by rw [Real.log_pow]; ring, Real.exp_log (by norm_num)]
        norm_num
      rw [← h4]; exact Real.exp_lt_exp.mpr (by linarith)
    rw [hc]; linarith
  have hc_pos : 0 < c := by positivity
  set μ_cap := (1 + c) / 2 with hμ_cap
  have hμ_lt1 : μ_cap < 1 := by rw [hμ_cap]; linarith
  have hμ_gt_c : c < μ_cap := by rw [hμ_cap]; linarith
  set B := -(1 / 2 : ℝ) * Real.log (1 - μ_cap) with hB
  set δc := μ_cap - c with hδc
  have hδc_pos : 0 < δc := by rw [hδc]; linarith
  set M_R := max 1 (16 / δc)
  set K := max (64 * Real.exp (2 * Δ) / δc) (max (4 * Real.exp (2 * (B + Δ + M_R))) 16)
  refine ⟨K, fun P hP_ge => ?_⟩
  have hP16 : 16 ≤ P := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hP_ge
  have hP : 0 < P := by linarith
  have hP_exp : 4 * Real.exp (2 * (B + Δ + M_R)) ≤ P :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hP_ge
  have hP_c : 64 * Real.exp (2 * Δ) / δc ≤ P := le_trans (le_max_left _ _) hP_ge
  set S := Real.sqrt (1 + P ^ 2 / 4) with hS
  have hS_ge : P / 2 < S := by rw [hS, Real.lt_sqrt (by positivity)]; nlinarith
  have hRx_ge : (1 / 2 : ℝ) * Real.log (P / 4) < Rx P := by
    unfold Rx awgnExpurgatedRateLimit
    have h1 : P / 4 < 1 / 2 + 1 / 2 * S := by linarith
    have := Real.log_lt_log (by positivity) h1; linarith
  set R := Rx P - Δ
  have hR_gt_B : B < R ∧ M_R < R := by
    have hlogP : 2 * (B + Δ + M_R) ≤ Real.log (P / 4) := by
      have h1 : Real.exp (2 * (B + Δ + M_R)) ≤ P / 4 := by linarith
      calc 2 * (B + Δ + M_R) = Real.log (Real.exp (2 * (B + Δ + M_R))) := (Real.log_exp _).symm
        _ ≤ Real.log (P / 4) := Real.log_le_log (Real.exp_pos _) h1
    have hB_nn : 0 ≤ B := by
      have hlog : Real.log (1 - μ_cap) < 0 := Real.log_neg (by linarith) (by linarith)
      rw [hB]; linarith
    have hMR_pos : 0 < M_R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    constructor <;> linarith
  have hR_pos : 0 < R := lt_trans (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) hR_gt_B.2
  have hexp_R : Real.exp (-2 * R) ≤ 4 * Real.exp (2 * Δ) / P := by
    have hexp_Rx : Real.exp (-2 * Rx P) = 2 / (1 + S) := by
      unfold Rx awgnExpurgatedRateLimit
      rw [show -2 * ((1 / 2 : ℝ) * Real.log (1 / 2 + 1 / 2 * S)) =
          -Real.log (1 / 2 + 1 / 2 * S) by ring, Real.exp_neg, Real.exp_log (by positivity)]
      field_simp [(show 1 + S ≠ 0 by positivity)]
    rw [show -2 * R = -2 * Rx P + 2 * Δ by ring, Real.exp_add, hexp_Rx]
    have h1 : 2 / (1 + S) ≤ 4 / P := by rw [div_le_div_iff₀ (by positivity) hP]; linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (2 * Δ)).le
    linarith [show 4 / P * Real.exp (2 * Δ) = 4 * Real.exp (2 * Δ) / P by ring]
  set u := 4 * Real.exp (2 * Δ) / P with hu
  have hu_le_δ : u ≤ δc / 16 := by
    have h1 : 64 * Real.exp (2 * Δ) ≤ P * δc := (div_le_iff₀ hδc_pos).mp hP_c
    rw [hu, div_le_iff₀ hP]; linarith
  have hu_nn : 0 ≤ u := by positivity
  have hu_le_half : u ≤ 1 / 4 := by
    have : δc < 1 := by linarith
    linarith
  have hE_ub : Eex R P ≤ 2 * c + 2 * c * u := by
    unfold Eex awgnExpurgatedExponent
    have hsqrt_ge : 1 - u / 2 - u ^ 2 / 2 ≤ Real.sqrt (1 - Real.exp (-2 * R)) := by
      have hlhs_nn : 0 ≤ 1 - u / 2 - u ^ 2 / 2 := by nlinarith
      rw [Real.le_sqrt hlhs_nn (by linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * R < 0)])]
      have hsq : (1 - u / 2 - u ^ 2 / 2) ^ 2 ≤ 1 - u := by
        have hid : (1 - u) - (1 - u / 2 - u ^ 2 / 2) ^ 2 = u ^ 2 / 4 * (3 - 2 * u - u ^ 2) := by ring
        have h3 : 0 ≤ 3 - 2 * u - u ^ 2 := by nlinarith
        have hnn : 0 ≤ u ^ 2 / 4 * (3 - 2 * u - u ^ 2) := by positivity
        linarith
      linarith
    have hPu : P / 4 * (u / 2) = 2 * c := by rw [hu, hc]; field_simp [hP.ne']; ring
    have hPu2 : P / 4 * (u ^ 2 / 2) = 2 * c * u := by rw [hu, hc]; field_simp [hP.ne']; ring
    have h1 : P / 4 * (1 - Real.sqrt (1 - Real.exp (-2 * R))) ≤ P / 4 * (u / 2 + u ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hmu_lt : muP (Eex R P) R P < μ_cap := by
    have hR_ge : 16 / δc < R := lt_of_le_of_lt (le_max_right _ _) hR_gt_B.2
    have hP_ge' : 64 / δc ≤ P := by
      have : 1 ≤ Real.exp (2 * Δ) := Real.one_le_exp (by positivity)
      have h1 : 64 / δc ≤ 64 * Real.exp (2 * Δ) / δc :=
        div_le_div_of_nonneg_right (by linarith) hδc_pos.le
      exact h1.trans hP_c
    exact corollary1_part4_mu_lt hP hR_pos hc_pos hc_lt1 hμ_lt1 hδc hδc_pos
      hu_nn hu_le_δ hu_le_half hR_ge hP_ge' hE_ub
  have hpsi_lt_R : psiP (Eex R P) R P < (R : EReal) := by
    unfold psiP; rw [if_pos (lt_trans hmu_lt hμ_lt1)]
    exact EReal.coe_lt_coe_iff.mpr (by
      have hlog : Real.log (1 - μ_cap) < Real.log (1 - muP (Eex R P) R P) :=
        Real.log_lt_log (by linarith) (by linarith)
      linarith [hR_gt_B.1])
  have hRc_lt_R : Rcert P < R := by
    by_contra hge; push Not at hge
    obtain ⟨_, _, hRc_psi⟩ := Rcert_mem hP
    have hR_psi : (R : EReal) ≤ psiP (Eex R P) R P := by
      rcases hge.eq_or_lt with heq | hlt
      · rw [heq]; exact hRc_psi
      · exact (EReal.coe_le_coe_iff.mpr hlt.le).trans (hRc_psi.trans (psiP_Eex_anti hP hR_pos hlt))
    exact not_lt_of_ge hR_psi hpsi_lt_R
  have hlt_ln2 := (corollary1_part3 hP).2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The nonnegative expurgated cone criterion holds on the closed-right
initial interval in Corollary 1, including its supremum. -/
theorem corollary1_certificate_interval {P : ℝ} (hP : 0 < P) :
    {R : ℝ | 0 < R ∧ R ≤ Rx P ∧ (R : EReal) ≤ psiP (Eex R P) R P} =
      Set.Ioc 0 (Rcert P) := by
  obtain ⟨_, hRc_le, hRc_psi⟩ := Rcert_mem hP
  let S := {R : ℝ | 0 < R ∧ R ≤ Rx P ∧ (R : EReal) ≤ psiP (Eex R P) R P}
  have hS : BddAbove S := ⟨Rx P, fun R hR => hR.2.1⟩
  change S = Set.Ioc 0 (Rcert P)
  ext R
  constructor
  · intro hR
    exact ⟨hR.1, le_csSup hS hR⟩
  · intro hR
    refine ⟨hR.1, hR.2.trans hRc_le, ?_⟩
    rcases hR.2.eq_or_lt with heq | hlt
    · simpa only [heq] using hRc_psi
    · exact (EReal.coe_le_coe_iff.mpr hlt.le).trans
        (hRc_psi.trans (psiP_Eex_anti hP hR.1 hlt))

/-- The expurgated cone criterion transfers to either operational exponent
in Corollary 1 and in the first example of Theorem 3(3). -/
theorem cone_certificate_of_expurgated_interval (hSG : ShannonGallagerInput)
    {P R : ℝ} (hP : 0 < P) (hR : 0 < R) (hRc : R ≤ Rcert P) :
    (R : EReal) ≤ psiP (Fminus R P) R P ∧ (R : EReal) ≤ psiP (Fplus R P) R P := by
  have hMem : R ∈ {r : ℝ | 0 < r ∧ r ≤ Rx P ∧ (r : EReal) ≤ psiP (Eex r P) r P} := by
    rw [corollary1_certificate_interval hP]
    exact ⟨hR, hRc⟩
  have hFm := hSG.gallager_expurgated hP hR hMem.2.1
  have hFmFp := Fminus_le_Fplus hR hP
  have hFp := Fplus_le_quarter hR hP
  have hTransfer {F : ℝ} (hEF : Eex R P ≤ F) (hF : F ≤ P / 4) :
      (R : EReal) ≤ psiP F R P := by
    apply hMem.2.2.trans
    have hmu := muP_mono_F_le hP hR (Eex_pos hP hR).le hEF hF
    unfold psiP
    split_ifs with ha hb
    · exact EReal.coe_le_coe_iff.mpr (by
        have := Real.log_le_log (by linarith) (by linarith : 1 - muP F R P ≤ 1 - muP (Eex R P) R P)
        linarith)
    · exact le_top
    · exfalso; linarith
    · exact le_rfl
  exact ⟨hTransfer hFm (hFmFp.trans hFp), hTransfer (hFm.trans hFmFp) hFp⟩

/-- **Corollary 1 (Unconditional Coverage of Gallager's Expurgated Branch):**
    1. For every `P > 0`, `0 < R_cert(P) ≤ R_x(P)` and `G⁻(R, P) = F⁻(R, P) ∧ G⁺(R, P) = F⁺(R, P)`
       on `(0, R_cert(P)]`.
    2. There exists a unique threshold `P_cone > 0` such that `R_cert(P) = R_x(P) ↔ P ≤ P_cone`.
    3. For every `P > 0`, `0 ≤ R_x(P) - R_cert(P) < ln 2`, and
       `lim_{P → ∞} (R_x(P) - R_cert(P)) = ln 2`. -/
theorem corollary1_branch_coverage (hS : SphericalDisintegrationInput) (hSG : ShannonGallagerInput) :
    (∀ {P : ℝ}, 0 < P →
      0 < Rcert P ∧ Rcert P ≤ Rx P ∧
      (∀ R : ℝ, 0 < R → R ≤ Rcert P →
        Gminus R P = Fminus R P ∧ Gplus R P = Fplus R P)) ∧
    (∃! Pcone : ℝ, 0 < Pcone ∧
      ∀ P : ℝ, 0 < P → (Rcert P = Rx P ↔ P ≤ Pcone)) ∧
    (∀ {P : ℝ}, 0 < P → 0 ≤ Rx P - Rcert P ∧ Rx P - Rcert P < Real.log 2) ∧
    Tendsto (fun P : ℝ => Rx P - Rcert P) atTop (𝓝 (Real.log 2)) := by
  refine ⟨?_, corollary1_part2, fun hP => corollary1_part3 hP, corollary1_part4⟩
  intro P hP
  obtain ⟨hRc_pos, hRc_le, _⟩ := Rcert_mem hP
  refine ⟨hRc_pos, hRc_le, fun R hR hRRc => ?_⟩
  have hThm1 := theorem1_cone_pair_energy hS hP hR
  obtain ⟨hFm, hFp⟩ := cone_certificate_of_expurgated_interval hSG hP hR hRRc
  exact ⟨hThm1.2.2.2.1 hFm, hThm1.2.2.2.2.1 hFp⟩

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
