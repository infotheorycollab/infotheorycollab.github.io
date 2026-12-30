import InfoTheory.PaperProofs.ComputeAndForwardMacBoundsSupport.EpiAsymp

/-!
# Analytical Core for Lemma 3 (Step 1), Theorem 3(b)–(d), and Proposition 2

Pure real analysis and algebra proving:
- `deficit_step1_feasibility`: all feasibility and power-deficit assembly inequalities of Lemma 3.
- `transport_strict_all_snr`: Theorem 3(b) explicit all-SNR witness `L(P, t, 1) ≥ Pt / (2B) > 0`.
- `transport_low_snr_cubic`: Theorem 3(c) `γ(P, t_max(P), 1) = (1/8) P³ + O(P⁴)` as `P → 0⁺`.
- `transport_P1_closed_eq`: Theorem 3(d) closed-form algebraic evaluation at `P = 1, t = 1/6, σ² = 1`.
- `prop2_low_snr_L`: Proposition 2 conditional wideband-slope expansion `L(P, cP, 1) = c P² + O(P³)`.
-/

open Real Filter Asymptotics
open scoped Topology

namespace InfoTheory.PaperProofs.ComputeAndForwardMacBounds

/-! ### Parameters for Lemma 3 and Theorem 3 (eqs. (14) and (19)) -/

noncomputable def rSigma (t s2 : ℝ) : ℝ := s2 - (1 - t) ^ 2

noncomputable def uParam (P t : ℝ) : ℝ := max 0 ((1 + t) ^ 2 - (1 - t) ^ 2 * (1 + P))

noncomputable def VSigma (P t s2 : ℝ) : ℝ := s2 + ((1 + t) ^ 2 + (1 - t) ^ 2) * P

noncomputable def V0Param (P t : ℝ) : ℝ :=
  (1 - t) ^ 2 + uParam P t + ((1 + t) ^ 2 + (1 - t) ^ 2) * P

noncomputable def alphaParam (P t : ℝ) : ℝ := (1 + t) ^ 2 * (1 + P) / V0Param P t

noncomputable def LFunc (P t s2 : ℝ) : ℝ :=
  CapR ((1 + t) ^ 2 * P / (s2 + (1 - t) ^ 2 * P)) - CapR (P / (1 + P)) - P * t ^ 2 / s2

noncomputable def gammaFunc (P t s2 : ℝ) : ℝ :=
  LFunc P t s2 /
    (1 + alphaParam P t + ((1 + t) ^ 2 - uParam P t) / (rSigma t s2 - uParam P t))

/-- Admissibility condition for Lemma 3 and Theorem 3. -/
def TransportAdm (P t s2 : ℝ) : Prop :=
  0 < P ∧ 0 < t ∧ t < 1 ∧ 1 ≤ s2 ∧ s2 < (1 + t) ^ 2 + (1 - t) ^ 2 ∧
    (1 + t) ^ 2 < s2 + (1 - t) ^ 2 * P

/-! ### Lemma 3, Step 1: Feasibility and Assembly Inequalities -/

structure DeficitFeasibility (P t s2 : ℝ) : Prop where
  u_nonneg : 0 ≤ uParam P t
  u_lt_r : uParam P t < rSigma t s2
  r_lt_a2 : rSigma t s2 < (1 + t) ^ 2
  s2p_pos : 0 < ((1 + t) ^ 2 - uParam P t) / (1 - t) ^ 2
  s2p_le_B : ((1 + t) ^ 2 - uParam P t) / (1 - t) ^ 2 ≤ 1 + P
  V0_pos : 0 < V0Param P t
  V0_lt_Vs : V0Param P t < VSigma P t s2
  alpha_pos : 0 < alphaParam P t
  alpha_le_one : alphaParam P t ≤ 1
  ratio_gt_one : 1 < ((1 + t) ^ 2 - uParam P t) / (rSigma t s2 - uParam P t)
  a2_coeff_lt : (1 + t) ^ 2 / (2 * VSigma P t s2) < alphaParam P t / (2 * (1 + P))
  b2_coeff_lt : (1 - t) ^ 2 / (2 * VSigma P t s2) <
    (((1 + t) ^ 2 - uParam P t) / (rSigma t s2 - uParam P t)) / (2 * (1 + P))

theorem deficit_step1_feasibility {P t s2 : ℝ} (hadm : TransportAdm P t s2) :
    DeficitFeasibility P t s2 := by
  rcases hadm with ⟨hP, ht0, ht1, hs1, hs_ub, ha2_lt⟩
  have hb_pos : 0 < 1 - t := by linarith
  have ha_pos : 0 < 1 + t := by linarith
  have hB_pos : 0 < 1 + P := by linarith
  have hb2_lt1 : (1 - t) ^ 2 < 1 := by nlinarith
  have hr_pos : 0 < rSigma t s2 := by unfold rSigma; linarith
  have hr_lt_a2 : rSigma t s2 < (1 + t) ^ 2 := by unfold rSigma; linarith
  have hu_nn : 0 ≤ uParam P t := le_max_left _ _
  have hu_lt_r : uParam P t < rSigma t s2 := by
    unfold uParam rSigma
    exact max_lt hr_pos (by linarith)
  have hu_lt_a2 : uParam P t < (1 + t) ^ 2 := hu_lt_r.trans hr_lt_a2
  have hs2p_pos : 0 < ((1 + t) ^ 2 - uParam P t) / (1 - t) ^ 2 :=
    div_pos (by linarith) (sq_pos_of_pos hb_pos)
  have hs2p_le_B : ((1 + t) ^ 2 - uParam P t) / (1 - t) ^ 2 ≤ 1 + P := by
    rw [div_le_iff₀ (sq_pos_of_pos hb_pos)]
    have hge : (1 + t) ^ 2 - (1 - t) ^ 2 * (1 + P) ≤ uParam P t := le_max_right _ _
    linarith
  have hV0_eq : V0Param P t =
      (1 + t) ^ 2 * (1 + P) + (1 - t) ^ 2 * ((1 + P) - ((1 + t) ^ 2 - uParam P t) / (1 - t) ^ 2) := by
    unfold V0Param
    have hb2_ne : (1 - t) ^ 2 ≠ 0 := (sq_pos_of_pos hb_pos).ne'
    field_simp [hb2_ne]; ring
  have hV0_ge : (1 + t) ^ 2 * (1 + P) ≤ V0Param P t := by
    rw [hV0_eq]
    have : 0 ≤ (1 - t) ^ 2 * ((1 + P) - ((1 + t) ^ 2 - uParam P t) / (1 - t) ^ 2) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  have hV0_pos : 0 < V0Param P t := lt_of_lt_of_le (by positivity) hV0_ge
  have hVs_eq : VSigma P t s2 = V0Param P t + (rSigma t s2 - uParam P t) := by
    unfold VSigma V0Param rSigma; ring
  have hV0_lt_Vs : V0Param P t < VSigma P t s2 := by linarith
  have hVs_pos : 0 < VSigma P t s2 := hV0_pos.trans hV0_lt_Vs
  have halpha_pos : 0 < alphaParam P t := div_pos (by positivity) hV0_pos
  have halpha_le : alphaParam P t ≤ 1 := (div_le_one hV0_pos).mpr hV0_ge
  have hratio_gt : 1 < ((1 + t) ^ 2 - uParam P t) / (rSigma t s2 - uParam P t) := by
    rw [one_lt_div (by linarith)]; linarith
  have ha2_coeff : (1 + t) ^ 2 / (2 * VSigma P t s2) < alphaParam P t / (2 * (1 + P)) := by
    unfold alphaParam
    have heq : (1 + t) ^ 2 * (1 + P) / V0Param P t / (2 * (1 + P)) =
        (1 + t) ^ 2 / (2 * V0Param P t) := by
      field_simp [hB_pos.ne', hV0_pos.ne']
    rw [heq]
    exact div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
  have hb2_coeff : (1 - t) ^ 2 / (2 * VSigma P t s2) <
      (((1 + t) ^ 2 - uParam P t) / (rSigma t s2 - uParam P t)) / (2 * (1 + P)) := by
    have hVs_gt : (1 - t) ^ 2 * (1 + P) < VSigma P t s2 := by
      have : VSigma P t s2 - (1 - t) ^ 2 * (1 + P) = rSigma t s2 + (1 + t) ^ 2 * P := by
        unfold VSigma rSigma; ring
      have : 0 < rSigma t s2 + (1 + t) ^ 2 * P := by positivity
      linarith
    have h1 : (1 - t) ^ 2 / (2 * VSigma P t s2) < 1 / (2 * (1 + P)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h2 : 1 / (2 * (1 + P)) <
        (((1 + t) ^ 2 - uParam P t) / (rSigma t s2 - uParam P t)) / (2 * (1 + P)) :=
      div_lt_div_of_pos_right hratio_gt (by positivity)
    exact h1.trans h2
  exact ⟨hu_nn, hu_lt_r, hr_lt_a2, hs2p_pos, hs2p_le_B, hV0_pos, hV0_lt_Vs,
    halpha_pos, halpha_le, hratio_gt, ha2_coeff, hb2_coeff⟩

/-! ### Theorem 3(b): All-SNR Strict Witness -/

/-- Explicit all-SNR witness for Theorem 3(b): `σ² = 1`, `t = min(P / (2P + 4), 1 / (2P + 3))`. -/
theorem transport_strict_all_snr {P : ℝ} (hP : 0 < P) :
    let t := min (P / (2 * P + 4)) (1 / (2 * P + 3))
    TransportAdm P t 1 ∧ uParam P t = 0 ∧
      P * t / (2 * (1 + P)) ≤ LFunc P t 1 ∧
      0 < P * t / (2 * (1 + P)) ∧ 0 < gammaFunc P t 1 := by
  intro t
  have hB : 0 < 1 + P := by linarith
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have ht_le1 : t ≤ P / (2 * P + 4) := min_le_left _ _
  have ht_le2 : t ≤ 1 / (2 * P + 3) := min_le_right _ _
  have ht_lt_third : t < 1 / 3 := by
    have : 1 / (2 * P + 3) < 1 / 3 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    exact lt_of_le_of_lt ht_le2 this
  have ht_lt1 : t < 1 := by linarith
  have h1_lt : (1 : ℝ) < (1 + t) ^ 2 + (1 - t) ^ 2 := by nlinarith
  have hb2B_gt_a2 : (1 + t) ^ 2 < (1 - t) ^ 2 * (1 + P) := by
    have hmul : (2 * P + 4) * t ≤ P := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * P + 4)).mp ht_le1
      linarith
    have hdiff : (1 - t) ^ 2 * (1 + P) - (1 + t) ^ 2 = P - (2 * P + 4) * t + P * t ^ 2 := by ring
    have : 0 < P * t ^ 2 := by positivity
    linarith
  have hu0 : uParam P t = 0 := max_eq_left (by linarith)
  have ha2_lt : (1 + t) ^ 2 < 1 + (1 - t) ^ 2 * P := by
    have : (1 - t) ^ 2 * (1 + P) < 1 + (1 - t) ^ 2 * P := by nlinarith
    exact hb2B_gt_a2.trans this
  have hadm : TransportAdm P t 1 := ⟨hP, ht_pos, ht_lt1, le_rfl, h1_lt, ha2_lt⟩
  -- Lower bound on L(P, t, 1):
  set r := 1 - (1 - t) ^ 2
  have hr_eq : r = 2 * t - t ^ 2 := by dsimp only [r]; ring
  have hr_pos : 0 < r := by rw [hr_eq]; nlinarith
  have hr_lt1 : r < 1 := by dsimp only [r]; nlinarith
  have hden_pos : 0 < 1 + (1 - t) ^ 2 * P := by positivity
  have hratio_ge : (1 - r * P / (1 + P))⁻¹ ≤
      (1 + (1 + t) ^ 2 * P / (1 + (1 - t) ^ 2 * P)) / (1 + P / (1 + P)) := by
    have h1 : 1 - r * P / (1 + P) = (1 + (1 - t) ^ 2 * P) / (1 + P) := by
      dsimp only [r]; field_simp [hB.ne']; ring
    rw [h1, inv_div]
    have h2 : (1 + (1 + t) ^ 2 * P / (1 + (1 - t) ^ 2 * P)) / (1 + P / (1 + P)) =
        (1 + P) * (1 + ((1 + t) ^ 2 + (1 - t) ^ 2) * P) / ((1 + (1 - t) ^ 2 * P) * (1 + 2 * P)) := by
      field_simp [hB.ne', hden_pos.ne', (by linarith : (1 : ℝ) + 2 * P ≠ 0)]; ring
    rw [h2, div_le_div_iff₀ hden_pos (by positivity)]
    have hgt2 : 1 + 2 * P ≤ 1 + ((1 + t) ^ 2 + (1 - t) ^ 2) * P := by
      have : 2 ≤ (1 + t) ^ 2 + (1 - t) ^ 2 := by nlinarith
      nlinarith
    have hprod := mul_le_mul_of_nonneg_left hgt2 (mul_pos hB hden_pos).le
    linarith
  have hx_lt1 : r * P / (1 + P) < 1 := by
    rw [div_lt_one hB]; nlinarith
  have hlog_ge : r * P / (1 + P) ≤ -Real.log (1 - r * P / (1 + P)) := by
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - r * P / (1 + P))
    linarith
  have hL_ge : P * t / (2 * (1 + P)) ≤ LFunc P t 1 := by
    unfold LFunc CapR
    have hnum_pos : 0 < 1 + (1 + t) ^ 2 * P / (1 + (1 - t) ^ 2 * P) := by positivity
    have hden2_pos : 0 < 1 + P / (1 + P) := by positivity
    have hlog_diff : Real.log (1 + (1 + t) ^ 2 * P / (1 + (1 - t) ^ 2 * P)) -
        Real.log (1 + P / (1 + P)) =
        Real.log ((1 + (1 + t) ^ 2 * P / (1 + (1 - t) ^ 2 * P)) / (1 + P / (1 + P))) :=
      (Real.log_div hnum_pos.ne' hden2_pos.ne').symm
    have hlog_inv : -Real.log (1 - r * P / (1 + P)) = Real.log ((1 - r * P / (1 + P))⁻¹) :=
      (Real.log_inv _).symm
    have hlog_mono := Real.log_le_log (inv_pos.mpr (by linarith)) hratio_ge
    have hL1 : r * P / (2 * (1 + P)) - P * t ^ 2 ≤
        (1 / 2) * Real.log (1 + (1 + t) ^ 2 * P / (1 + (1 - t) ^ 2 * P)) -
        (1 / 2) * Real.log (1 + P / (1 + P)) - P * t ^ 2 / 1 := by
      rw [div_one]
      have hhalf : r * P / (2 * (1 + P)) = (1 / 2) * (r * P / (1 + P)) := by
        field_simp [hB.ne']
      linarith
    have hmul2 : (P + 3 / 2) * t ≤ 1 / 2 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * P + 3)).mp ht_le2
      linarith
    have halg : r * P / (2 * (1 + P)) - P * t ^ 2 =
        (P * t / (1 + P)) * (1 - (P + 3 / 2) * t) := by
      rw [hr_eq]; field_simp [hB.ne']; ring
    have hfinal : P * t / (2 * (1 + P)) ≤ (P * t / (1 + P)) * (1 - (P + 3 / 2) * t) := by
      have hhalf2 : P * t / (2 * (1 + P)) = (P * t / (1 + P)) * (1 / 2) := by
        field_simp [hB.ne']
      rw [hhalf2]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hpos_lb : 0 < P * t / (2 * (1 + P)) := by positivity
  have hfeas := deficit_step1_feasibility hadm
  have hdenom_pos : 0 < 1 + alphaParam P t +
      ((1 + t) ^ 2 - uParam P t) / (rSigma t 1 - uParam P t) := by
    linarith [hfeas.alpha_pos, hfeas.ratio_gt_one]
  have hgamma_pos : 0 < gammaFunc P t 1 := div_pos (hpos_lb.trans_le hL_ge) hdenom_pos
  exact ⟨hadm, hu0, hL_ge, hpos_lb, hgamma_pos⟩

/-! ### Theorem 3(c): Low-SNR Cubic Separation `γ(P, t_max(P), 1) = (1/8) P³ + O(P⁴)` -/

/-- Optimal boundary perturbation `t_max(P) = (√(1+P) - 1) / (√(1+P) + 1)`. -/
noncomputable def tMax (P : ℝ) : ℝ := (√(1 + P) - 1) / (√(1 + P) + 1)

theorem tMax_adm {P : ℝ} (hP : 0 < P) :
    TransportAdm P (tMax P) 1 ∧ uParam P (tMax P) = 0 ∧ alphaParam P (tMax P) = 1 := by
  have hB : 0 < 1 + P := by linarith
  have hsB : 1 < √(1 + P) := by
    rw [Real.lt_sqrt zero_le_one]; linarith
  have hsp : 0 < √(1 + P) + 1 := by linarith
  have ht0 : 0 < tMax P := div_pos (by linarith) hsp
  have ht1 : tMax P < 1 := by
    unfold tMax; rw [div_lt_one hsp]; linarith
  have ha : 1 + tMax P = 2 * √(1 + P) / (√(1 + P) + 1) := by
    unfold tMax; field_simp [hsp.ne']; ring
  have hb : 1 - tMax P = 2 / (√(1 + P) + 1) := by
    unfold tMax; field_simp [hsp.ne']; ring
  have ha2_eq : (1 + tMax P) ^ 2 = (1 - tMax P) ^ 2 * (1 + P) := by
    rw [ha, hb, div_pow, div_pow, mul_pow, Real.sq_sqrt hB.le]
    ring
  have hu0 : uParam P (tMax P) = 0 := by unfold uParam; rw [ha2_eq]; simp
  have hV0 : V0Param P (tMax P) = (1 + tMax P) ^ 2 * (1 + P) := by
    unfold V0Param; rw [hu0, ha2_eq]; ring
  have halpha : alphaParam P (tMax P) = 1 := by
    unfold alphaParam
    rw [hV0, div_self (by positivity)]
  have ha2_lt : (1 + tMax P) ^ 2 < 1 + (1 - tMax P) ^ 2 * P := by
    rw [ha2_eq]
    have : (1 - tMax P) ^ 2 < 1 := by nlinarith
    linarith
  exact ⟨⟨hP, ht0, ht1, le_rfl, by nlinarith, ha2_lt⟩, hu0, halpha⟩

/-- **Theorem 3(c) low-SNR expansion**: `γ(P, t_max(P), 1) = (1/8) P³ + O(P⁴)` as `P → 0⁺`. -/
theorem transport_low_snr_cubic :
    (fun P : ℝ => gammaFunc P (tMax P) 1 - (1 / 8 : ℝ) * P ^ 3) =O[𝓝[>] (0 : ℝ)]
      (fun P : ℝ => P ^ 4) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with P hP
  rcases hP with ⟨hP0, hP4⟩
  have ⟨hadm, hu0, halpha⟩ := tMax_adm hP0
  have hB : 0 < 1 + P := by linarith
  have hsB_pos : 0 < √(1 + P) := Real.sqrt_pos.mpr hB
  -- Put s = √(1 + P) - 1 as an opaque variable so tactics never unfold √(1+P)
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = √(1 + P) - 1 := ⟨_, rfl⟩
  have hs0 : 0 < s := by
    rw [hs_def, sub_pos, Real.lt_sqrt zero_le_one]; linarith
  have hP_eq : P = 2 * s + s ^ 2 := by
    have hsq : (s + 1) ^ 2 = 1 + P := by
      have : s + 1 = √(1 + P) := by linarith
      rw [this, Real.sq_sqrt hB.le]
    linarith
  have hs_le : s ≤ P / 2 := by nlinarith
  have hs_lt : s < 1 / 8 := by linarith
  have hs2 : 0 < s + 2 := by linarith
  have ht_eq : tMax P = s / (s + 2) := by
    unfold tMax; rw [show √(1 + P) - 1 = s by linarith, show √(1 + P) + 1 = s + 2 by linarith]
  have ha_eq : 1 + tMax P = 2 * (s + 1) / (s + 2) := by
    rw [ht_eq]; field_simp [hs2.ne']; ring
  have hb_eq : 1 - tMax P = 2 / (s + 2) := by
    rw [ht_eq]; field_simp [hs2.ne']; ring
  have hr_eq : rSigma (tMax P) 1 = s * (s + 4) / (s + 2) ^ 2 := by
    unfold rSigma; rw [hb_eq]; field_simp [hs2.ne']; ring
  have hdenom_eq : 1 + alphaParam P (tMax P) +
      ((1 + tMax P) ^ 2 - uParam P (tMax P)) / (rSigma (tMax P) 1 - uParam P (tMax P)) =
      (6 * s ^ 2 + 16 * s + 4) / (s * (s + 4)) := by
    rw [halpha, hu0, sub_zero, sub_zero, ha_eq, hr_eq]
    field_simp [hs2.ne', hs0.ne', (by linarith : s + 4 ≠ 0)]; ring
  -- Compute the log argument ratio Q = (1 + a²P/(1+b²P)) / (1 + P/(1+P)) = 1 + x
  have hden1 : 0 < 1 + (1 - tMax P) ^ 2 * P := by positivity
  have hden2 : 0 < (1 + 2 * P) * ((s + 2) ^ 2 + 4 * P) := by positivity
  -- Exact identity: (1 + a²P/(1+b²P)) / (1 + P/(1+P)) = 1 + x (with x opaque)
  obtain ⟨x, hx_def⟩ : ∃ x : ℝ, x = s ^ 2 * (8 + 42 * s + 51 * s ^ 2 + 24 * s ^ 3 + 4 * s ^ 4) /
    ((1 + 2 * P) * ((s + 2) ^ 2 + 4 * P)) := ⟨_, rfl⟩
  have hratio : (1 + (1 + tMax P) ^ 2 * P / (1 + (1 - tMax P) ^ 2 * P)) / (1 + P / (1 + P)) =
      1 + x := by
    rw [hx_def, ha_eq, hb_eq, hP_eq]
    have h1 : (s + 2) ^ 2 + 4 * (2 * s + s ^ 2) ≠ 0 := by positivity
    have h2 : 1 + 2 * (2 * s + s ^ 2) ≠ 0 := by positivity
    have h3 : 1 + (2 * s + s ^ 2) ≠ 0 := by positivity
    have h4 : 1 + (2 / (s + 2)) ^ 2 * (2 * s + s ^ 2) ≠ 0 := by positivity
    field_simp [hs2.ne', h1, h2, h3, h4]; ring
  have hx0 : 0 ≤ x := by rw [hx_def]; positivity
  -- Bound |x - 2 s²| ≤ 8 s³
  have hx_sub : |x - 2 * s ^ 2| ≤ 8 * s ^ 3 := by
    have hdiff : x - 2 * s ^ 2 =
        s ^ 3 * (-14 - 71 * s - 64 * s ^ 2 - 16 * s ^ 3) /
          ((1 + 2 * P) * ((s + 2) ^ 2 + 4 * P)) := by
      rw [hx_def, hP_eq]
      have h1 : (1 + 2 * (2 * s + s ^ 2)) * ((s + 2) ^ 2 + 4 * (2 * s + s ^ 2)) ≠ 0 := by positivity
      field_simp [h1]; ring
    rw [hdiff, abs_div, abs_of_pos hden2, div_le_iff₀ hden2]
    have habs : |s ^ 3 * (-14 - 71 * s - 64 * s ^ 2 - 16 * s ^ 3)| =
        s ^ 3 * (14 + 71 * s + 64 * s ^ 2 + 16 * s ^ 3) := by
      rw [abs_mul, abs_of_pos (pow_pos hs0 3)]
      have hneg : -14 - 71 * s - 64 * s ^ 2 - 16 * s ^ 3 ≤ 0 := by
        nlinarith only [hs0, sq_nonneg s, pow_pos hs0 3]
      rw [abs_of_nonpos hneg]; ring
    rw [habs]
    have hden_ge : 4 ≤ (1 + 2 * P) * ((s + 2) ^ 2 + 4 * P) := by
      nlinarith only [hP0, hs0]
    have hpoly : 14 + 71 * s + 64 * s ^ 2 + 16 * s ^ 3 ≤ 32 := by
      nlinarith only [hs0, hs_lt, sq_nonneg s]
    nlinarith only [hden_ge, hpoly, pow_pos hs0 3]
  -- Bound x ≤ 3 s² (since s < 1/8)
  have hx_le : x ≤ 3 * s ^ 2 := by
    have h1 := (abs_le.mp hx_sub).2
    nlinarith only [h1, hs0, hs_lt, sq_nonneg s]
  -- Bound |½ log(1 + x) - s²| ≤ 11 s³
  have hlog_sub : |(1 / 2 : ℝ) * Real.log (1 + x) - s ^ 2| ≤ 11 * s ^ 3 := by
    have ⟨hl1, hl2⟩ := log_one_add_cubic_bounds hx0
    have hlog_x : |Real.log (1 + x) - x| ≤ x ^ 2 / 2 := by
      rw [abs_le]
      have hx_lt1 : x ≤ 1 := by nlinarith only [hx_le, hs0, hs_lt, sq_nonneg s]
      have hx3 : x ^ 3 / 3 ≤ x ^ 2 / 2 := by
        have : x ^ 3 ≤ x ^ 2 := by nlinarith only [hx0, hx_lt1, sq_nonneg x]
        linarith only [this, sq_nonneg x]
      constructor <;> linarith only [hl1, hl2, hx3]
    have h1 : |(1 / 2 : ℝ) * Real.log (1 + x) - s ^ 2| ≤
        (1 / 2) * |Real.log (1 + x) - x| + (1 / 2) * |x - 2 * s ^ 2| := by
      have hrew : (1 / 2 : ℝ) * Real.log (1 + x) - s ^ 2 =
          (1 / 2) * (Real.log (1 + x) - x) + (1 / 2) * (x - 2 * s ^ 2) := by ring
      rw [hrew]
      calc |(1 / 2) * (Real.log (1 + x) - x) + (1 / 2) * (x - 2 * s ^ 2)|
          ≤ |(1 / 2) * (Real.log (1 + x) - x)| + |(1 / 2) * (x - 2 * s ^ 2)| := abs_add_le _ _
        _ = (1 / 2) * |Real.log (1 + x) - x| + (1 / 2) * |x - 2 * s ^ 2| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num)]
    have hx2 : x ^ 2 ≤ 9 * s ^ 4 := by
      have hsq : x ^ 2 ≤ (3 * s ^ 2) ^ 2 := pow_le_pow_left₀ hx0 hx_le 2
      linarith only [hsq]
    have hs4_le : s ^ 4 ≤ s ^ 3 := by nlinarith only [hs0, hs_lt, pow_pos hs0 3]
    linarith only [h1, hlog_x, hx_sub, hx2, hs4_le, pow_pos hs0 3]
  -- Bound P * tMax² ≤ s³
  have hpen_le : P * tMax P ^ 2 ≤ s ^ 3 := by
    rw [ht_eq, hP_eq, div_pow]
    rw [mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hs2)]
    have hdiff : s ^ 3 * (s + 2) ^ 2 - (2 * s + s ^ 2) * s ^ 2 = s ^ 3 * (s ^ 2 + 3 * s + 2) := by
      ring
    have hnn : 0 ≤ s ^ 3 * (s ^ 2 + 3 * s + 2) := by positivity
    linarith only [hdiff, hnn]
  have hpen_nn : 0 ≤ P * tMax P ^ 2 := by positivity
  -- Bound |L(P, tMax P, 1) - s²| ≤ 12 s³
  have hL_eq : LFunc P (tMax P) 1 = (1 / 2 : ℝ) * Real.log (1 + x) - P * tMax P ^ 2 := by
    unfold LFunc CapR
    have hnum_pos : 0 < 1 + (1 + tMax P) ^ 2 * P / (1 + (1 - tMax P) ^ 2 * P) := by positivity
    have hden2_pos : 0 < 1 + P / (1 + P) := by positivity
    rw [div_one, ← mul_sub, ← Real.log_div hnum_pos.ne' hden2_pos.ne', hratio]
  have hL_sub : |LFunc P (tMax P) 1 - s ^ 2| ≤ 12 * s ^ 3 := by
    rw [hL_eq]
    have hrew : (1 / 2 : ℝ) * Real.log (1 + x) - P * tMax P ^ 2 - s ^ 2 =
        ((1 / 2) * Real.log (1 + x) - s ^ 2) - P * tMax P ^ 2 := by ring
    rw [hrew]
    calc |((1 / 2) * Real.log (1 + x) - s ^ 2) - P * tMax P ^ 2|
        ≤ |(1 / 2) * Real.log (1 + x) - s ^ 2| + |P * tMax P ^ 2| := abs_sub _ _
      _ = |(1 / 2) * Real.log (1 + x) - s ^ 2| + P * tMax P ^ 2 := by rw [abs_of_nonneg hpen_nn]
      _ ≤ 12 * s ^ 3 := by linarith only [hlog_sub, hpen_le]
  -- Bound |D⁻¹ - s| ≤ 4 s² and 0 < D⁻¹ ≤ s
  obtain ⟨invD, hinvD_def⟩ : ∃ invD : ℝ, invD = s * (s + 4) / (6 * s ^ 2 + 16 * s + 4) := ⟨_, rfl⟩
  have hinvD_pos : 0 < invD := by rw [hinvD_def]; positivity
  have hinvD_le : invD ≤ s := by
    rw [hinvD_def, div_le_iff₀ (by positivity)]; nlinarith only [hs0, sq_nonneg s]
  have hinvD_sub : |invD - s| ≤ 4 * s ^ 2 := by
    have hdiff : s - invD = s ^ 2 * (6 * s + 15) / (6 * s ^ 2 + 16 * s + 4) := by
      rw [hinvD_def]; field_simp [(by positivity : 6 * s ^ 2 + 16 * s + 4 ≠ 0)]; ring
    rw [abs_sub_comm, abs_of_nonneg (by linarith only [hinvD_le]), hdiff, div_le_iff₀ (by positivity)]
    nlinarith only [hs0, hs_lt, sq_nonneg s]
  have hgamma_eq : gammaFunc P (tMax P) 1 = LFunc P (tMax P) 1 * invD := by
    unfold gammaFunc; rw [hdenom_eq, div_eq_mul_inv, inv_div, ← hinvD_def]
  -- Bound |γ - s³| ≤ 16 s⁴
  have hgamma_s3 : |gammaFunc P (tMax P) 1 - s ^ 3| ≤ 16 * s ^ 4 := by
    rw [hgamma_eq]
    have hrew : LFunc P (tMax P) 1 * invD - s ^ 3 =
        (LFunc P (tMax P) 1 - s ^ 2) * invD + s ^ 2 * (invD - s) := by ring
    rw [hrew]
    calc |(LFunc P (tMax P) 1 - s ^ 2) * invD + s ^ 2 * (invD - s)|
        ≤ |(LFunc P (tMax P) 1 - s ^ 2) * invD| + |s ^ 2 * (invD - s)| := abs_add_le _ _
      _ = |LFunc P (tMax P) 1 - s ^ 2| * invD + s ^ 2 * |invD - s| := by
          rw [abs_mul, abs_mul, abs_of_pos hinvD_pos, abs_of_nonneg (sq_nonneg s)]
      _ ≤ 12 * s ^ 3 * s + s ^ 2 * (4 * s ^ 2) := by
          nlinarith only [hL_sub, hinvD_pos, hinvD_le, hinvD_sub, sq_nonneg s,
            abs_nonneg (LFunc P (tMax P) 1 - s ^ 2)]
      _ = 16 * s ^ 4 := by ring
  -- Bound |s³ - P³/8| ≤ P⁴
  have hs3_P3 : |s ^ 3 - (1 / 8 : ℝ) * P ^ 3| ≤ P ^ 4 := by
    have hdiff : (1 / 8 : ℝ) * P ^ 3 - s ^ 3 = s ^ 4 * (12 + 6 * s + s ^ 2) / 8 := by
      rw [hP_eq]; ring
    have hnn : 0 ≤ (1 / 8 : ℝ) * P ^ 3 - s ^ 3 := by rw [hdiff]; positivity
    rw [abs_sub_comm, abs_of_nonneg hnn, hdiff]
    have hs4 : s ^ 4 ≤ P ^ 4 / 16 := by
      have : (2 * s) ^ 4 ≤ P ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith only [hs_le]) 4
      linarith only [this]
    have hpoly : 12 + 6 * s + s ^ 2 ≤ 16 := by nlinarith only [hs0, hs_lt]
    nlinarith only [hs4, hpoly, pow_pos hs0 4]
  -- Combine: |γ - P³/8| ≤ 16 s⁴ + P⁴ ≤ 2 P⁴ ≤ 4 P⁴
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hP0 4)]
  have hs4 : s ^ 4 ≤ P ^ 4 / 16 := by
    have : (2 * s) ^ 4 ≤ P ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith only [hs_le]) 4
    linarith only [this]
  have htri : |gammaFunc P (tMax P) 1 - (1 / 8 : ℝ) * P ^ 3| ≤
      |gammaFunc P (tMax P) 1 - s ^ 3| + |s ^ 3 - (1 / 8 : ℝ) * P ^ 3| := by
    have : gammaFunc P (tMax P) 1 - (1 / 8 : ℝ) * P ^ 3 =
        (gammaFunc P (tMax P) 1 - s ^ 3) + (s ^ 3 - (1 / 8 : ℝ) * P ^ 3) := by ring
    rw [this]; exact abs_add_le _ _
  linarith only [htri, hgamma_s3, hs3_P3, hs4, pow_pos hP0 4]

/-! ### Theorem 3(d): Closed-Form `P = 1, t = 1/6, σ² = 1` Reduction -/

theorem transport_P1_closed_eq :
    TransportAdm 1 (1 / 6) 1 ∧
      gammaFunc 1 (1 / 6) 1 = (9 / 58 : ℝ) * ((1 / 2 : ℝ) * Real.log (220 / 183) - 1 / 36) := by
  have hadm : TransportAdm 1 (1 / 6) 1 := by
    unfold TransportAdm; norm_num
  refine ⟨hadm, ?_⟩
  unfold gammaFunc LFunc CapR alphaParam V0Param rSigma uParam
  have hu : max (0 : ℝ) ((1 + 1 / 6) ^ 2 - (1 - 1 / 6) ^ 2 * (1 + 1)) = 0 := by norm_num
  rw [hu]
  have h1 : (1 + (1 + 1 / 6 : ℝ) ^ 2 * 1 / (1 + (1 - 1 / 6) ^ 2 * 1)) = 110 / 61 := by norm_num
  have h2 : (1 + (1 : ℝ) / (1 + 1)) = 3 / 2 := by norm_num
  rw [h1, h2]
  have hlog : Real.log (110 / 61 : ℝ) - Real.log (3 / 2 : ℝ) = Real.log (220 / 183 : ℝ) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    congr 1; norm_num
  have hden : 1 + (1 + 1 / 6 : ℝ) ^ 2 * (1 + 1) /
      ((1 - 1 / 6) ^ 2 + 0 + ((1 + 1 / 6) ^ 2 + (1 - 1 / 6) ^ 2) * 1) +
      ((1 + 1 / 6) ^ 2 - 0) / (1 - (1 - 1 / 6) ^ 2 - 0) = 58 / 9 := by norm_num
  rw [hden]
  linarith

/-! ### Proposition 2 (Part 2): Low-SNR Expansion `L(P, cP, 1) = c P² + O(P³)` -/

theorem prop2_low_snr_L {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    (fun P : ℝ => LFunc P (c * P) 1 - c * P ^ 2) =O[𝓝[>] (0 : ℝ)] (fun P : ℝ => P ^ 3) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨10, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with P hP
  rcases hP with ⟨hP0, hP4⟩
  have hB : 0 < 1 + P := by linarith
  have ht_pos : 0 < c * P := by positivity
  have ht_lt : c * P < 1 / 8 := by nlinarith
  have hden1 : 0 < 1 + (1 - c * P) ^ 2 * P := by positivity
  have hden2 : 0 < (1 + 2 * P) * (1 + (1 - c * P) ^ 2 * P) := by positivity
  set x := P ^ 2 * (2 * c + (4 * c + c ^ 2) * P) /
    ((1 + 2 * P) * (1 + (1 - c * P) ^ 2 * P))
  have hratio : (1 + (1 + c * P) ^ 2 * P / (1 + (1 - c * P) ^ 2 * P)) / (1 + P / (1 + P)) =
      1 + x := by
    dsimp only [x]
    field_simp [hB.ne', hden1.ne', (by linarith : (1 : ℝ) + 2 * P ≠ 0)]; ring
  have hx0 : 0 ≤ x := by dsimp only [x]; positivity
  -- Bound |x - 2 c P²| ≤ 2 P³
  have hx_sub : |x - 2 * c * P ^ 2| ≤ 2 * P ^ 3 := by
    have hdiff : x - 2 * c * P ^ 2 =
        P ^ 3 * (c ^ 2 - 2 * c * (1 - c * P) ^ 2 - 4 * c * (1 - c * P) ^ 2 * P) /
          ((1 + 2 * P) * (1 + (1 - c * P) ^ 2 * P)) := by
      dsimp only [x]; field_simp [hden2.ne']; ring
    rw [hdiff, abs_div, abs_of_pos hden2, div_le_iff₀ hden2]
    have h1 : 1 ≤ (1 + 2 * P) * (1 + (1 - c * P) ^ 2 * P) := by nlinarith [sq_nonneg (1 - c * P)]
    have h2 : |c ^ 2 - 2 * c * (1 - c * P) ^ 2 - 4 * c * (1 - c * P) ^ 2 * P| ≤ 2 := by
      rw [abs_le]
      have hcp : (1 - c * P) ^ 2 ≤ 1 := by nlinarith
      have hcp0 : 0 ≤ (1 - c * P) ^ 2 := sq_nonneg _
      constructor <;> nlinarith [sq_nonneg c, sq_nonneg P]
    rw [abs_mul, abs_of_pos (pow_pos hP0 3)]
    nlinarith [pow_pos hP0 3]
  have hx_le : x ≤ 2 * P ^ 2 := by
    have := (abs_le.mp hx_sub).2
    nlinarith [sq_nonneg P]
  have hL_eq : LFunc P (c * P) 1 = (1 / 2 : ℝ) * Real.log (1 + x) - c ^ 2 * P ^ 3 := by
    unfold LFunc CapR
    have hnum_pos : 0 < 1 + (1 + c * P) ^ 2 * P / (1 + (1 - c * P) ^ 2 * P) := by positivity
    have hden3_pos : 0 < 1 + P / (1 + P) := by positivity
    rw [div_one, ← mul_sub, ← Real.log_div hnum_pos.ne' hden3_pos.ne', hratio]
    ring
  have ⟨hl1, hl2⟩ := log_one_add_cubic_bounds hx0
  have hlog_x : |Real.log (1 + x) - x| ≤ x ^ 2 / 2 := by
    rw [abs_le]
    have hx1 : x ≤ 1 := by nlinarith [sq_nonneg P]
    have hx3 : x ^ 3 / 3 ≤ x ^ 2 / 2 := by
      have : x ^ 3 ≤ x ^ 2 := by nlinarith [sq_nonneg x]
      linarith
    constructor <;> linarith
  rw [hL_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hP0 3)]
  have hrew : (1 / 2 : ℝ) * Real.log (1 + x) - c ^ 2 * P ^ 3 - c * P ^ 2 =
      (1 / 2) * (Real.log (1 + x) - x) + (1 / 2) * (x - 2 * c * P ^ 2) - c ^ 2 * P ^ 3 := by ring
  rw [hrew]
  have htri1 := abs_sub ((1 / 2) * (Real.log (1 + x) - x) + (1 / 2) * (x - 2 * c * P ^ 2))
    (c ^ 2 * P ^ 3)
  have htri2 := abs_add_le ((1 / 2) * (Real.log (1 + x) - x)) ((1 / 2) * (x - 2 * c * P ^ 2))
  rw [abs_of_pos (by positivity : 0 < c ^ 2 * P ^ 3)] at htri1
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri2
  have hx2 : x ^ 2 ≤ 4 * P ^ 4 := by
    have hsq : x ^ 2 ≤ (2 * P ^ 2) ^ 2 := pow_le_pow_left₀ hx0 hx_le 2
    linarith
  have hc2 : c ^ 2 ≤ 1 / 4 := by nlinarith
  nlinarith [pow_pos hP0 3]

end InfoTheory.PaperProofs.ComputeAndForwardMacBounds

