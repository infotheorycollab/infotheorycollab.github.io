import Mathlib.Topology.Order.Compact
import InfoTheory.PaperProofs.ObliviousTransferCapacityBscSupport.PositionLabelConverse

/-!
# Linear Low-Noise Deficit Analysis (Corollary 1 Analytic Core)

Defines the asymptotic linear-deficit objective
`phiLinear x = (h(x) + 2 x) / ((1 - 2 x) ln(1 / (1 - x)))` on `(0, 1/4]` and its
infimum `cStar = inf_{x ∈ (0, 1/4]} phiLinear x`, proves that `cStar` is attained at
some `xStar ∈ (0, 1/4]`, and proves the block-length selection theorem showing that
for every `ε > 0` and all sufficiently small `p > 0`, there exists `m ≥ 1` with
`d_m = 1 - (1 - p)^m ≤ 1/4` and
`(h(d_m) + 2 d_m) / (m (1 - 2 d_m)) ≤ (cStar + ε) p`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.ObliviousTransferCapacityBsc

/-- Asymptotic linear-deficit objective `φ(x) = (h(x) + 2 x) / ((1 - 2 x) ln(1 / (1 - x)))`. -/
noncomputable def phiLinear (x : ℝ) : ℝ :=
  (binaryEntropy x + 2 * x) / ((1 - 2 * x) * Real.log (1 / (1 - x)))

/-- Optimal asymptotic linear-deficit constant `c* = inf_{x ∈ (0, 1/4]} φ(x)`. -/
noncomputable def cStar : ℝ :=
  sInf (phiLinear '' Set.Ioc 0 (1 / 4))

lemma phiLinear_continuousOn : ContinuousOn phiLinear (Set.Ioc 0 (1 / 4)) := by
  unfold phiLinear
  have h1 : ContinuousOn (fun x : ℝ => binaryEntropy x + 2 * x) (Set.Ioc 0 (1 / 4)) :=
    (continuousOn_binaryEntropy.mono (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right (by norm_num)))).add
      (continuous_const.mul continuous_id).continuousOn
  have h2 : ContinuousOn (fun x : ℝ => 1 - 2 * x) (Set.Ioc 0 (1 / 4)) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
  have h3 : ContinuousOn (fun x : ℝ => Real.log (1 / (1 - x))) (Set.Ioc 0 (1 / 4)) :=
    ContinuousOn.log
      (continuousOn_const.div (continuous_const.sub continuous_id).continuousOn
        (fun x hx => ne_of_gt (by linarith [hx.2] : (0 : ℝ) < 1 - x)))
      (fun x hx => ne_of_gt (div_pos one_pos (by linarith [hx.2])))
  refine h1.div (h2.mul h3) ?_
  intro x hx
  have hpos1 : 0 < 1 - 2 * x := by linarith [hx.2]
  have hpos2 : 0 < Real.log (1 / (1 - x)) :=
    Real.log_pos ((one_lt_div (by linarith [hx.2] : 0 < 1 - x)).mpr (by linarith [hx.1]))
  exact ne_of_gt (mul_pos hpos1 hpos2)

lemma phiLinear_lower_bound {x : ℝ} (hx0 : 0 < x) (hx4 : x ≤ 1 / 4) :
    (1 / 2 : ℝ) * log2 (1 / x) ≤ phiLinear x := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1mx : 0 < 1 - x := by linarith
  have h1m2x : 0 < 1 - 2 * x := by linarith
  have hlog_pos : 0 < Real.log (1 / (1 - x)) :=
    Real.log_pos ((one_lt_div h1mx).mpr (by linarith))
  have hlog_le : Real.log (1 / (1 - x)) ≤ 2 * x := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos one_pos h1mx)
    have h2 : 1 / (1 - x) - 1 = x / (1 - x) := by field_simp [ne_of_gt h1mx]; ring
    have h3 : x / (1 - x) ≤ 2 * x := by
      rw [div_le_iff₀ h1mx]; nlinarith
    linarith
  have hh_lb : x * log2 (1 / x) ≤ binaryEntropy x := by
    unfold binaryEntropy negPLogP log2
    rw [if_neg (not_le.mpr hx0), if_neg (not_le.mpr h1mx), one_div, Real.log_inv]
    have hnn : 0 ≤ -(1 - x) * (Real.log (1 - x) / Real.log 2) := by
      have : Real.log (1 - x) ≤ 0 := Real.log_nonpos (le_of_lt h1mx) (by linarith)
      have : Real.log (1 - x) / Real.log 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg this (le_of_lt hlog2_pos)
      nlinarith
    have hring : x * (-Real.log x / Real.log 2) = -x * (Real.log x / Real.log 2) := by ring
    linarith
  unfold phiLinear
  rw [le_div_iff₀ (mul_pos h1m2x hlog_pos)]
  have hdenom : (1 - 2 * x) * Real.log (1 / (1 - x)) ≤ 2 * x := by
    calc (1 - 2 * x) * Real.log (1 / (1 - x))
        ≤ 1 * (2 * x) := mul_le_mul (by linarith) hlog_le (le_of_lt hlog_pos) zero_le_one
      _ = 2 * x := one_mul _
  have hlog_nn : 0 ≤ log2 (1 / x) := by
    unfold log2; exact div_nonneg (Real.log_nonneg ((one_le_div hx0).mpr (by linarith))) (le_of_lt hlog2_pos)
  calc (1 / 2 : ℝ) * log2 (1 / x) * ((1 - 2 * x) * Real.log (1 / (1 - x)))
      ≤ (1 / 2 : ℝ) * log2 (1 / x) * (2 * x) :=
        mul_le_mul_of_nonneg_left hdenom (by positivity)
    _ = x * log2 (1 / x) := by ring
    _ ≤ binaryEntropy x + 2 * x := by linarith

/-- **Attainment of `cStar`**:
    There exists `xStar ∈ (0, 1/4]` attaining the global minimum `cStar = phiLinear xStar`. -/
theorem exists_cStar_attained :
    ∃ xStar ∈ Set.Ioc (0 : ℝ) (1 / 4),
      phiLinear xStar = cStar ∧ ∀ x ∈ Set.Ioc (0 : ℝ) (1 / 4), cStar ≤ phiLinear x := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set M := phiLinear (1 / 4)
  set δ := min (1 / 4 : ℝ) ((2 : ℝ) ^ (-2 * max M 0))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  have hδ_le : δ ≤ 1 / 4 := min_le_left _ _
  have hcomp : IsCompact (Set.Icc δ (1 / 4)) := isCompact_Icc
  have hne : (Set.Icc δ (1 / 4)).Nonempty := ⟨1 / 4, hδ_le, le_rfl⟩
  have hcont : ContinuousOn phiLinear (Set.Icc δ (1 / 4)) :=
    phiLinear_continuousOn.mono fun x hx => ⟨lt_of_lt_of_le hδ_pos hx.1, hx.2⟩
  obtain ⟨xStar, hxStar_Icc, hxStar_min⟩ := hcomp.exists_isMinOn hne hcont
  have hxStar_Ioc : xStar ∈ Set.Ioc (0 : ℝ) (1 / 4) := ⟨lt_of_lt_of_le hδ_pos hxStar_Icc.1, hxStar_Icc.2⟩
  have hglobal : ∀ x ∈ Set.Ioc (0 : ℝ) (1 / 4), phiLinear xStar ≤ phiLinear x := by
    intro x hx
    by_cases hxd : δ ≤ x
    · exact hxStar_min ⟨hxd, hx.2⟩
    · have hle_M : phiLinear xStar ≤ M := hxStar_min ⟨hδ_le, le_rfl⟩
      have hx_le : x ≤ (2 : ℝ) ^ (-2 * max M 0) := le_trans (le_of_not_ge hxd) (min_le_right _ _)
      have h1x : (2 : ℝ) ^ (2 * max M 0) ≤ 1 / x := by
        rw [le_div_iff₀ hx.1]
        have hmul := mul_le_mul_of_nonneg_left hx_le (le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (2 * max M 0)))
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            show 2 * max M 0 + -2 * max M 0 = 0 by ring, Real.rpow_zero] at hmul
        exact hmul
      have hlog_ge : 2 * max M 0 ≤ log2 (1 / x) := by
        unfold log2; rw [le_div_iff₀ hlog2_pos]
        have h := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _) h1x
        rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h
        exact h
      have hlb := phiLinear_lower_bound hx.1 hx.2
      have hM_le : M ≤ max M 0 := le_max_left M 0
      linarith
  have hcStar_eq : phiLinear xStar = cStar := by
    unfold cStar
    apply le_antisymm
    · exact le_csInf ⟨phiLinear xStar, xStar, hxStar_Ioc, rfl⟩
        (by rintro _ ⟨x, hx, rfl⟩; exact hglobal x hx)
    · exact csInf_le ⟨phiLinear xStar, by rintro _ ⟨x, hx, rfl⟩; exact hglobal x hx⟩
        ⟨xStar, hxStar_Ioc, rfl⟩
  exact ⟨xStar, hxStar_Ioc, hcStar_eq, fun x hx => hcStar_eq ▸ hglobal x hx⟩

/-- **Corollary 1 (Analytic Block-Length Selection)**:
    For every `ε > 0`, there exists `p₀ > 0` such that for all `p ∈ (0, p₀)`,
    there exists `m ≥ 1` with `d_m = 1 - (1 - p)^m ≤ 1/4` and
    `(h(d_m) + 2 d_m) / (m (1 - 2 d_m)) ≤ (cStar + ε) p`. -/
theorem cor_linear_deficit_analytic {ε : ℝ} (hε : 0 < ε) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ {p : ℝ}, 0 < p → p < p₀ →
      ∃ m : ℕ, 1 ≤ m ∧ 1 - (1 - p) ^ m ≤ 1 / 4 ∧
        (binaryEntropy (1 - (1 - p) ^ m) + 2 * (1 - (1 - p) ^ m)) /
          ((m : ℝ) * (1 - 2 * (1 - (1 - p) ^ m))) ≤ (cStar + ε) * p := by
  obtain ⟨xStar, hxStar_mem, hxStar_eq, _⟩ := exists_cStar_attained
  have hx0 : 0 < xStar := hxStar_mem.1
  have hx4 : xStar ≤ 1 / 4 := hxStar_mem.2
  have h1mx : 0 < 1 - xStar := by linarith
  have h1m2x : 0 < 1 - 2 * xStar := by linarith
  set L : ℝ := Real.log (1 / (1 - xStar))
  have hL_pos : 0 < L := Real.log_pos ((one_lt_div h1mx).mpr (by linarith))
  set A : ℝ := (binaryEntropy xStar + 2 * xStar) / (1 - 2 * xStar)
  have hA_pos : 0 < A := div_pos (by linarith [binaryEntropy_nonneg xStar (le_of_lt hx0) (by linarith)]) h1m2x
  have hcStar_eq : cStar = A / L := by
    rw [← hxStar_eq]; unfold phiLinear; dsimp only [A, L]; rw [div_div]
  -- Choose p₀ small enough that:
  -- 1) p₀ ≤ xStar / 2 (so 0 < p < xStar ≤ 1/4)
  -- 2) p₀ * (L + 1) ≤ L / 2 (so L * (1 - p) - p ≥ L / 2 > 0)
  -- 3) p₀ * (L + 1) * (A / L) ≤ ε * (L / 2)
  set p₀ : ℝ := min (xStar / 2) (min (L / (2 * (L + 1))) (ε * L ^ 2 / (2 * (L + 1) * A)))
  have hp₀_pos : 0 < p₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨p₀, hp₀_pos, fun {p} hp0 hp_lt => ?_⟩
  have hp_x : p < xStar / 2 := lt_of_lt_of_le hp_lt (min_le_left _ _)
  have hp_L : p < L / (2 * (L + 1)) := lt_of_lt_of_le hp_lt (le_trans (min_le_right _ _) (min_le_left _ _))
  have hp_ε : p < ε * L ^ 2 / (2 * (L + 1) * A) :=
    lt_of_lt_of_le hp_lt (le_trans (min_le_right _ _) (min_le_right _ _))
  have h1mp : 0 < 1 - p := by linarith
  have hlogp_pos : 0 < Real.log (1 / (1 - p)) :=
    Real.log_pos ((one_lt_div h1mp).mpr (by linarith))
  have hlogp_lt_L : Real.log (1 / (1 - p)) < L := by
    dsimp only [L]
    refine Real.log_lt_log (div_pos one_pos h1mp) ?_
    exact one_div_lt_one_div_of_lt h1mx (by linarith)
  have hlogp_le : Real.log (1 / (1 - p)) ≤ p / (1 - p) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos one_pos h1mp)
    have h2 : 1 / (1 - p) - 1 = p / (1 - p) := by field_simp [ne_of_gt h1mp]; ring
    linarith
  set m : ℕ := Nat.floor (L / Real.log (1 / (1 - p)))
  have hm_ge1 : 1 ≤ m := Nat.le_floor (by rw [Nat.cast_one, one_le_div hlogp_pos]; exact le_of_lt hlogp_lt_L)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm_le : (m : ℝ) ≤ L / Real.log (1 / (1 - p)) := Nat.floor_le (le_of_lt (div_pos hL_pos hlogp_pos))
  have hm_gt : L / Real.log (1 / (1 - p)) - 1 < (m : ℝ) := by linarith [Nat.lt_floor_add_one (L / Real.log (1 / (1 - p)))]
  -- Show d_m = 1 - (1 - p)^m ≤ xStar ≤ 1/4
  have hdm_le_x : 1 - (1 - p) ^ m ≤ xStar := by
    have hmul : (m : ℝ) * Real.log (1 / (1 - p)) ≤ L := (le_div_iff₀ hlogp_pos).mp hm_le
    rw [one_div, Real.log_inv] at hmul
    dsimp only [L] at hmul
    rw [one_div, Real.log_inv] at hmul
    have hlog_pow : Real.log (1 - xStar) ≤ Real.log ((1 - p) ^ m) := by
      rw [Real.log_pow]; linarith
    have hpow_ge : 1 - xStar ≤ (1 - p) ^ m := by
      by_contra hlt; push_neg at hlt
      have := Real.log_lt_log (pow_pos h1mp m) hlt
      linarith
    linarith
  have hdm_nn : 0 ≤ 1 - (1 - p) ^ m := by
    have : (1 - p) ^ m ≤ 1 := pow_le_one₀ (le_of_lt h1mp) (by linarith)
    linarith
  have hdm_le4 : 1 - (1 - p) ^ m ≤ 1 / 4 := le_trans hdm_le_x hx4
  refine ⟨m, hm_ge1, hdm_le4, ?_⟩
  -- Monotonicity: (h(d_m) + 2 d_m) / (1 - 2 d_m) ≤ A
  have hnum_le : (binaryEntropy (1 - (1 - p) ^ m) + 2 * (1 - (1 - p) ^ m)) /
      (1 - 2 * (1 - (1 - p) ^ m)) ≤ A := by
    dsimp only [A]
    have hh_le : binaryEntropy (1 - (1 - p) ^ m) ≤ binaryEntropy xStar :=
      binaryEntropy_mono_Icc ⟨hdm_nn, by linarith⟩ ⟨le_of_lt hx0, by linarith⟩ hdm_le_x
    exact div_le_div₀ (by linarith [binaryEntropy_nonneg xStar (le_of_lt hx0) (by linarith)])
      (by linarith) h1m2x (by linarith)
  have hdiv_eq : (binaryEntropy (1 - (1 - p) ^ m) + 2 * (1 - (1 - p) ^ m)) /
      ((m : ℝ) * (1 - 2 * (1 - (1 - p) ^ m))) =
      ((binaryEntropy (1 - (1 - p) ^ m) + 2 * (1 - (1 - p) ^ m)) /
        (1 - 2 * (1 - (1 - p) ^ m))) / (m : ℝ) := by
    rw [div_div]; congr 1; ring
  rw [hdiv_eq]
  have hstep1 : ((binaryEntropy (1 - (1 - p) ^ m) + 2 * (1 - (1 - p) ^ m)) /
      (1 - 2 * (1 - (1 - p) ^ m))) / (m : ℝ) ≤ A / (m : ℝ) :=
    div_le_div_of_nonneg_right hnum_le (le_of_lt hm_pos)
  -- Lower bound m ≥ (L * (1 - p) - p) / p
  have hm_lb : (L * (1 - p) - p) / p ≤ (m : ℝ) := by
    have h1 : L * (1 - p) / p ≤ L / Real.log (1 / (1 - p)) := by
      have hdiv : L * (1 - p) / p = L / (p / (1 - p)) := by field_simp [ne_of_gt hp0, ne_of_gt h1mp]
      rw [hdiv]
      exact div_le_div_of_nonneg_left (le_of_lt hL_pos) hlogp_pos hlogp_le
    have h2 : (L * (1 - p) - p) / p = L * (1 - p) / p - 1 := by field_simp [ne_of_gt hp0]
    linarith
  have hdenom_ge : L / 2 ≤ L * (1 - p) - p := by
    have h1 : p * (L + 1) < L / 2 := by
      have := (lt_div_iff₀ (by positivity : 0 < 2 * (L + 1))).mp hp_L
      linarith
    linarith
  have hdenom_pos : 0 < L * (1 - p) - p := by linarith
  have hstep2 : A / (m : ℝ) ≤ A * p / (L * (1 - p) - p) := by
    have h1 : A / (m : ℝ) ≤ A / ((L * (1 - p) - p) / p) :=
      div_le_div_of_nonneg_left (le_of_lt hA_pos) (div_pos hdenom_pos hp0) hm_lb
    have h2 : A / ((L * (1 - p) - p) / p) = A * p / (L * (1 - p) - p) := by
      field_simp [ne_of_gt hp0, ne_of_gt hdenom_pos]
    linarith
  -- Show A * p / (L * (1 - p) - p) - (A / L) * p ≤ ε * p
  have hstep3 : A * p / (L * (1 - p) - p) ≤ (cStar + ε) * p := by
    rw [hcStar_eq]
    have hdiff : A * p / (L * (1 - p) - p) - (A / L) * p =
        p * (A * p * (L + 1) / (L * (L * (1 - p) - p))) := by
      field_simp [ne_of_gt hL_pos, ne_of_gt hdenom_pos]; ring
    have herr : A * p * (L + 1) / (L * (L * (1 - p) - p)) ≤ ε := by
      rw [div_le_iff₀ (mul_pos hL_pos hdenom_pos)]
      have h1 : p * (2 * (L + 1) * A) < ε * L ^ 2 :=
        (lt_div_iff₀ (by positivity : 0 < 2 * (L + 1) * A)).mp hp_ε
      have h2 : ε * (L * (L / 2)) ≤ ε * (L * (L * (1 - p) - p)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdenom_ge (le_of_lt hL_pos)) (le_of_lt hε)
      linarith
    have hmul := mul_le_mul_of_nonneg_left herr (le_of_lt hp0)
    linarith
  linarith

end InfoTheory.PaperProofs.ObliviousTransferCapacityBsc
