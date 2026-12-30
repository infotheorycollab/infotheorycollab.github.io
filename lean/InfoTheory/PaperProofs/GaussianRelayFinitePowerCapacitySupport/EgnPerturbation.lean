import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.EgnBound
import Mathlib.Tactic.FunProp

/-! Feasible first-order perturbations of Gaussian decode-and-forward auxiliaries. -/

noncomputable section

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity

/-- A Gaussian auxiliary that moves in relay correlation while revealing a small
amount of relay noise. Its squared residual amplitude is written as a smooth
coefficient times the perturbation size. -/
theorem egn_lt_improvement_of_perturbation {a b P₁ P₂ ρ₀ γ c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (hρ₀ : ρ₀ ∈ Set.Ico (0 : ℝ) 1) (hγ : 0 ≤ γ) (hc : 0 ≤ c)
    (hFeasible : relaySnr a ρ₀ ≤ destinationSnr (relayStrength b P₁ P₂) ρ₀)
    (hObjective : let F₀ := (1 - ρ₀ ^ 2) * P₁
      let K := 1 + a ^ 2 * F₀
      0 < -(2 * a ^ 2 * ρ₀ * P₁ * γ) + K * (F₀ - (a * Real.sqrt F₀ - Real.sqrt c) ^ 2))
    (hConstraint : let F₀ := (1 - ρ₀ ^ 2) * P₁
      let K := 1 + a ^ 2 * F₀
      let s := relayStrength b P₁ P₂
      relaySnr a ρ₀ < destinationSnr s ρ₀ ∨
        (relaySnr a ρ₀ = destinationSnr s ρ₀ ∧
          0 < 2 * (s + a ^ 2 * ρ₀) * P₁ * γ +
            K * ((a * Real.sqrt F₀ - Real.sqrt c) ^ 2 - c - F₀))) :
    gaussianRate (relaySnr a ρ₀ * P₁) < egnRate a b P₁ P₂ := by
  let s := relayStrength b P₁ P₂
  let ρ : ℝ → ℝ := fun ε ↦ ρ₀ + γ * ε
  let F : ℝ → ℝ := fun ε ↦ (1 - (ρ ε) ^ 2) * P₁
  let K := 1 + a ^ 2 * F 0
  let R : ℝ → ℝ := fun ε ↦ 1 + a ^ 2 * F ε
  let D : ℝ → ℝ := fun ε ↦ 1 + destinationSnr s (ρ ε) * P₁
  let x : ℝ → ℝ := fun ε ↦ 1 - c * ε
  let g : ℝ → ℝ := fun ε ↦ (a * Real.sqrt (F ε) - Real.sqrt ((1 - ε) * c)) ^ 2
  let N : ℝ → ℝ := fun ε ↦ 1 + ε * F ε
  let B : ℝ → ℝ := fun ε ↦ x ε + ε * g ε
  let J : ℝ → ℝ := fun ε ↦
    -(2 * a ^ 2 * ρ₀ * P₁ * γ + a ^ 2 * P₁ * γ ^ 2 * ε) * x ε +
      R ε * F ε * x ε - K * g ε
  let T : ℝ → ℝ := fun ε ↦
    2 * (s + a ^ 2 * ρ₀) * P₁ * γ + a ^ 2 * P₁ * γ ^ 2 * ε +
      D ε * (g ε - c) - R ε * F ε
  let t : ℝ → EgnTuple := fun ε ↦
    ⟨P₁, P₂, ρ ε, ε, x ε, -Real.sqrt ((1 - ε) * c * ε)⟩
  let Q : ℝ → ℝ := fun ε ↦
    (1 + a ^ 2 * P₁) * (N ε / B ε) ^ 2 -
      (b ^ 2 * P₂ * a ^ 2 * F ε + D ε + a ^ 2 * P₁ + 1) * (N ε / B ε) + D ε
  have hρcont : Continuous ρ := by unfold ρ; fun_prop
  have hFcont : Continuous F := by unfold F; fun_prop
  have hRcont : Continuous R := by unfold R; fun_prop
  have hDcont : Continuous D := by unfold D destinationSnr; fun_prop
  have hxcont : Continuous x := by unfold x; fun_prop
  have hgcont : Continuous g := by unfold g; fun_prop
  have hNcont : Continuous N := by unfold N; fun_prop
  have hBcont : Continuous B := by unfold B; fun_prop
  have hJcont : Continuous J := by unfold J; fun_prop
  have hTcont : Continuous T := by unfold T; fun_prop
  have hB0 : B 0 = 1 := by simp [B, x]
  have hN0 : N 0 = 1 := by simp [N]
  have hQcont : ContinuousAt Q 0 := by
    have hRatio : ContinuousAt (fun ε ↦ N ε / B ε) 0 :=
      hNcont.continuousAt.div hBcont.continuousAt (by rw [hB0]; exact one_ne_zero)
    have hLinear : Continuous (fun ε ↦ b ^ 2 * P₂ * a ^ 2 * F ε + D ε + a ^ 2 * P₁ + 1) := by
      fun_prop
    exact ((continuousAt_const.mul (hRatio.pow 2)).sub (hLinear.continuousAt.mul hRatio)).add
      hDcont.continuousAt
  have hF₀ : 0 < F 0 := by
    have hρ₀sq : ρ₀ ^ 2 < 1 := by
      simpa only [one_pow] using (sq_lt_sq₀ hρ₀.1 zero_le_one).mpr hρ₀.2
    simpa only [F, ρ, mul_zero, add_zero] using mul_pos (sub_pos.mpr hρ₀sq) hP₁
  have hQ0 : Q 0 < 0 := by
    have hTerm : 0 < b ^ 2 * P₂ * a ^ 2 * F 0 :=
      mul_pos (mul_pos (mul_pos (pow_pos hb _) hP₂) (pow_pos ha _)) hF₀
    dsimp only [Q]
    simp only [hN0, hB0, div_one, one_pow, mul_one]
    linarith only [hTerm]
  have hJ0 : 0 < J 0 := by
    simp only [J, R, g, K, F, ρ, x, mul_zero, add_zero, sub_zero, one_mul, mul_one]
    dsimp only at hObjective
    nlinarith only [hObjective]
  have hBase : 0 ≤ D 0 - R 0 := by
    dsimp only [D, R, F, ρ, relaySnr] at *
    simp only [mul_zero, add_zero]
    nlinarith only [mul_le_mul_of_nonneg_right hFeasible hP₁.le]
  have hObjIdentity (ε : ℝ) :
      R ε * N ε * x ε - K * B ε = ε * J ε := by
    dsimp only [R, N, B, F, ρ, J, K, x]
    ring
  have hFeasIdentity (ε : ℝ) :
      D ε * B ε - R ε * N ε = D 0 - R 0 + ε * T ε := by
    dsimp only [B, R, D, N, F, ρ, destinationSnr, x, T]
    ring
  have hEventuallyFirst : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < D ε * B ε - R ε * N ε := by
    rcases hConstraint with hStrict | ⟨hEqual, hSlope⟩
    · have hBase' : 0 < D 0 * B 0 - R 0 * N 0 := by
        rw [hN0, hB0, mul_one, mul_one]
        dsimp only [D, R, F, ρ, relaySnr] at *
        simp only [mul_zero, add_zero]
        nlinarith only [mul_lt_mul_of_pos_right hStrict hP₁]
      have hDiffCont := (hDcont.mul hBcont).sub (hRcont.mul hNcont)
      exact (hDiffCont.continuousAt.eventually (eventually_gt_nhds hBase')).filter_mono
        nhdsWithin_le_nhds
    · have hT0 : 0 < T 0 := by
        have hEq : D 0 = R 0 := by
          dsimp only [D, R, F, ρ, relaySnr] at hEqual ⊢
          simp only [mul_zero, add_zero]
          nlinarith only [congrArg (· * P₁) hEqual]
        dsimp only [T]
        rw [hEq]
        simp only [R, g, F, ρ, mul_zero, add_zero, sub_zero, one_mul]
        nlinarith only [hSlope]
      filter_upwards [(hTcont.continuousAt.eventually (eventually_gt_nhds hT0)).filter_mono
        nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε hTε (hε : 0 < ε)
      rw [hFeasIdentity]
      exact add_pos_of_nonneg_of_pos hBase (mul_pos hε hTε)
  have hEventually : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      0 < ε ∧ ε < 1 ∧ ρ ε < 1 ∧ 0 < x ε ∧ 0 < J ε ∧ Q ε < 0 ∧
        0 < D ε * B ε - R ε * N ε := by
    have hρ0 : ρ 0 < 1 := by simpa [ρ] using hρ₀.2
    have hx0 : 0 < x 0 := by simp [x]
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (zero_lt_one' ℝ)).filter_mono
      nhdsWithin_le_nhds, (hρcont.continuousAt.eventually (eventually_lt_nhds hρ0)).filter_mono
      nhdsWithin_le_nhds, (hxcont.continuousAt.eventually (eventually_gt_nhds hx0)).filter_mono
      nhdsWithin_le_nhds, (hJcont.continuousAt.eventually (eventually_gt_nhds hJ0)).filter_mono
      nhdsWithin_le_nhds, (hQcont.eventually (eventually_lt_nhds hQ0)).filter_mono
      nhdsWithin_le_nhds, hEventuallyFirst] with ε hPos hLt hRho hX hJ hQ hFirst
    exact ⟨hPos, hLt, hRho, hX, hJ, hQ, hFirst⟩
  obtain ⟨ε, hε, hε₁, hρε, hxε, hJε, hQε, hFirstε⟩ := hEventually.exists
  have hρpos : 0 ≤ ρ ε := add_nonneg hρ₀.1 (mul_nonneg hγ hε.le)
  have hρε' : (t ε).ρ ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hρpos, hρε.le⟩
  have hFε : 0 ≤ F ε := EgnTuple.F_nonneg (t := t ε) hP₁.le hρε'
  have hX₁ : x ε ≤ 1 := sub_le_self _ (mul_nonneg hc hε.le)
  have hW : 1 + (t ε).w ^ 2 = N ε := by
    change 1 + (Real.sqrt (ε * F ε)) ^ 2 = 1 + ε * F ε
    rw [Real.sq_sqrt (mul_nonneg hε.le hFε)]
  have hR : (t ε).residual a = B ε := by
    change (a * Real.sqrt (ε * F ε) - Real.sqrt ((1 - ε) * c * ε)) ^ 2 + x ε = B ε
    rw [Real.sqrt_mul hε.le, mul_comm ((1 - ε) * c) ε, Real.sqrt_mul hε.le]
    rw [show a * (Real.sqrt ε * Real.sqrt (F ε)) - Real.sqrt ε * Real.sqrt ((1 - ε) * c) =
        Real.sqrt ε * (a * Real.sqrt (F ε) - Real.sqrt ((1 - ε) * c)) by ring,
      mul_pow, Real.sq_sqrt hε.le]
    exact add_comm _ _
  have hFD : 1 + (t ε).F + (t ε).G b = D ε := by
    have h := EgnTuple.F_add_G (t := t ε) b hP₁.le hP₂.le
    have hDest := destinationSnr_relayStrength b (ρ ε) hP₁ hP₂.le
    change 1 + (t ε).F + (t ε).G b = 1 + destinationSnr s (ρ ε) * P₁
    linarith only [h, hDest]
  have hR₀ : 0 < R ε := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg _) hFε)
  have hBε : 0 < B ε := hR ▸ EgnTuple.residual_pos (t := t ε) hxε
  have hNε : 0 < N ε := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hε.le hFε)
  have hFirstBound : N ε / B ε ≤ (t ε).firstBound a b := by
    unfold EgnTuple.firstBound
    rw [hFD]
    apply (div_le_div_iff₀ hBε hR₀).mpr
    linarith only [hFirstε]
  have hQuad : (t ε).quadratic a b (N ε / B ε) = Q ε := by
    unfold EgnTuple.quadratic EgnTuple.quadraticLead EgnTuple.quadraticLinear
    change (1 + a ^ 2 * P₁) * (N ε / B ε) ^ 2 -
      (b ^ 2 * P₂ * a ^ 2 * F ε + (t ε).F + (t ε).G b + a ^ 2 * P₁ + 2) *
        (N ε / B ε) + (1 + (t ε).F + (t ε).G b) = Q ε
    rw [hFD]
    dsimp only [Q]
    nlinarith only [congrArg (fun v ↦ v * (N ε / B ε)) hFD]
  have hSecondBound : N ε / B ε ≤ (t ε).secondBound a b :=
    EgnTuple.le_secondBound_of_quadratic_nonpos hP₁.le (by rw [hQuad]; exact hQε.le)
  have hPSD : (t ε).u ^ 2 ≤ (1 - (t ε).α) * (1 - (t ε).x) := by
    change (-Real.sqrt ((1 - ε) * c * ε)) ^ 2 ≤ (1 - ε) * (1 - x ε)
    rw [neg_sq, Real.sq_sqrt (mul_nonneg (mul_nonneg (sub_nonneg.mpr hε₁.le) hc) hε.le)]
    dsimp only [x]
    nlinarith only []
  have ht : (t ε).Feasible a b P₁ P₂ := by
    refine ⟨⟨hP₁.le, le_rfl⟩, ⟨hP₂.le, le_rfl⟩, hρε', ⟨hε.le, hε₁.le⟩,
      ⟨hxε, hX₁⟩, hPSD, ?_⟩
    rw [hW, hR]
    exact le_min hFirstBound hSecondBound
  have hK : 0 < K := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg _) hF₀.le)
  have hImprove : K < R ε * N ε * x ε / B ε := by
    apply (lt_div_iff₀ hBε).mpr
    have h := mul_pos hε hJε
    linarith only [hObjIdentity ε, h]
  have hLog := Real.log_lt_log hK hImprove
  rw [Real.log_div (mul_pos (mul_pos hR₀ hNε) hxε).ne' hBε.ne',
    Real.log_mul (mul_pos hR₀ hNε).ne' hxε.ne', Real.log_mul hR₀.ne' hNε.ne'] at hLog
  have hObj : (t ε).objective a = Real.log (R ε) + Real.log (N ε) + Real.log (x ε) -
      Real.log (B ε) := by
    unfold EgnTuple.objective
    rw [hW, hR]
    rfl
  have hBaseK : 1 + relaySnr a ρ₀ * P₁ = K := by
    unfold relaySnr
    dsimp only [K, F, ρ]
    ring
  have hLog₂ : 0 < 2 * Real.log 2 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  apply lt_of_lt_of_le (b := (t ε).objective a / (2 * Real.log 2))
  · unfold gaussianRate
    rw [hBaseK, hObj]
    exact div_lt_div_of_pos_right hLog hLog₂
  · unfold egnRate
    exact le_csSup (egn_objectives_bddAbove hb.le hP₁) ⟨t ε, ht, rfl⟩

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
