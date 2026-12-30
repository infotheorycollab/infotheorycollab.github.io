import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.Defs
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.BellmanMargin
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.RefinementAndAttainment
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.UniformTails
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.OutputTails
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CitedInputs

/-!
# Section V-B, Theorem 4: Countable Non-Attainment, Entropy Scaling, and Finite-Alphabet Gaps

This file proves Theorem 4 (`thm:non-attainment`):
1. When `c < a` (including all `q ≥ 1/2`), `s_*(q) = ln(q/(1 - e^{-c})) / ln(a/c) > 0`, and for
   every `0 < s < s_*(q)`:
   - Choice of parameters `k_0 ∈ ((1 - β)/β, q/r)` and `λ ∈ (0, α)` with `θ = k_0 / (q(1 + k_0)) < λ^s`.
   - Inductive visit-mass bound `ρ̄_j ≤ B j^{-s}` for `1 ≤ j ≤ N` on non-crossing retained flows.
   - Atom mass bound `sup_u P(U = u) = O_{q,s}((ln(1/ε))^{-s})` as `ε ↓ 0`.
   - Impossibility of attainment by any countable discrete auxiliary `U`.
   - Min-entropy and Shannon entropy scaling `Θ_q(ln ln(1/ε))`.
2. Finite-alphabet capacity gap `b e^{-c m / (1 - c/a)} ≤ c - c_m ≤ B e^{-c m}` when `c < a`,
   and strict suboptimality `c_m < c` for every finite `m ≥ 1` when `c = a`.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter Classical

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-! ### 1. Positivity of `s_*(q)` and Parameter Choice `(k₀, λ, θ)` -/

/-- When `0 < c < a`, `s_*(q) = ln(q / (1 - e^{-c})) / ln(a / c) > 0`. -/
lemma sStar_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hc_pos : 0 < capNats q) (hca : capNats q < aParam q) :
    0 < sStar q := by
  unfold sStar
  set β := Real.exp (-capNats q)
  have hβ_gt_r : 1 - q < β := by
    have h1 : Real.log (1 - q) < -capNats q := by unfold aParam at hca; linarith
    have h2 := Real.exp_lt_exp.mpr h1
    rwa [Real.exp_log (by linarith : (0 : ℝ) < 1 - q)] at h2
  have hβ_lt1 : β < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1mβ_pos : 0 < 1 - β := by linarith
  have hnum : 0 < Real.log (q / (1 - β)) :=
    Real.log_pos ((one_lt_div h1mβ_pos).mpr (by linarith))
  have hden : 0 < Real.log (aParam q / capNats q) :=
    Real.log_pos ((one_lt_div hc_pos).mpr hca)
  exact div_pos hnum hden

/-- For `0 < s < s_*(q)`, there exist `k₀ ∈ ((1 - β)/β, q/r)` and `λ ∈ (0, c/a)` such that
`θ := k₀ / (q (1 + k₀)) < λ^s` (Eq. (26) of the paper). -/
lemma exists_k0_lambda {q s : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hc_pos : 0 < capNats q) (hca : capNats q < aParam q)
    (hs0 : 0 < s) (hs_lt : s < sStar q) :
    let α := capNats q / aParam q
    let β := Real.exp (-capNats q)
    ∃ k₀ lam : ℝ,
      (1 - β) / β < k₀ ∧ k₀ < q / (1 - q) ∧
      0 < lam ∧ lam < α ∧
      k₀ / (q * (1 + k₀)) < lam ^ s := by
  intro α β
  have hapos : 0 < aParam q := aParam_pos hq0 hq1
  have hrpos : 0 < 1 - q := by linarith
  have hα_pos : 0 < α := div_pos hc_pos hapos
  have hα_lt1 : α < 1 := (div_lt_one hapos).mpr hca
  have hβ_pos : 0 < β := Real.exp_pos _
  have hβ_gt_r : 1 - q < β := by
    have h1 : Real.log (1 - q) < -capNats q := by unfold aParam at hca; linarith
    have h2 := Real.exp_lt_exp.mpr h1
    rwa [Real.exp_log hrpos] at h2
  have hβ_lt1 : β < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1mβ_pos : 0 < 1 - β := by linarith
  -- Show (1 - β) / q < α^s from s < sStar q
  have hstrict : (1 - β) / q < α ^ s := by
    have hden_pos : 0 < Real.log (aParam q / capNats q) :=
      Real.log_pos ((one_lt_div hc_pos).mpr hca)
    unfold sStar at hs_lt
    have h1 := (lt_div_iff₀ hden_pos).mp hs_lt
    have hlog_inv : Real.log (aParam q / capNats q) = -Real.log α := by
      unfold α; rw [Real.log_div hapos.ne' hc_pos.ne', Real.log_div hc_pos.ne' hapos.ne']; ring
    rw [hlog_inv] at h1
    have h2 : Real.log ((1 - β) / q) < s * Real.log α := by
      have hflip : Real.log (q / (1 - β)) = -Real.log ((1 - β) / q) := by
        rw [Real.log_div hq0.ne' h1mβ_pos.ne', Real.log_div h1mβ_pos.ne' hq0.ne']; ring
      linarith
    have hexp := Real.exp_lt_exp.mpr h2
    rw [Real.exp_log (div_pos h1mβ_pos hq0), mul_comm, ← Real.rpow_def_of_pos hα_pos] at hexp
    exact hexp
  -- Continuity of f(k) = k / (q (1 + k)) at (1 - β)/β (value (1 - β)/q) and g(λ) = λ^s at α
  have hk_base_lt : (1 - β) / β < q / (1 - q) := by
    rw [div_lt_div_iff₀ hβ_pos hrpos]; nlinarith
  set mid := ((1 - β) / q + α ^ s) / 2
  have hmid1 : (1 - β) / q < mid := by unfold mid; linarith
  have hmid2 : mid < α ^ s := by unfold mid; linarith
  -- Pick lam ∈ (0, α) with mid < lam ^ s
  have hlam_cont : ContinuousAt (fun x : ℝ => x ^ s) α :=
    Real.continuousAt_rpow_const α s (Or.inl hα_pos.ne')
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hlam_cont (α ^ s - mid) (by linarith)
  set lam := α - min (α / 2) (δ₁ / 2)
  have hlam_pos : 0 < lam := by
    have : min (α / 2) (δ₁ / 2) ≤ α / 2 := min_le_left _ _
    linarith
  have hlam_lt : lam < α := by
    have : 0 < min (α / 2) (δ₁ / 2) := lt_min (by linarith) (by linarith)
    linarith
  have hlam_s : mid < lam ^ s := by
    have hd : dist lam α < δ₁ := by
      rw [Real.dist_eq]
      have h1 : lam - α = -min (α / 2) (δ₁ / 2) := by unfold lam; ring
      rw [h1, abs_neg, abs_of_pos (lt_min (by linarith) (by linarith))]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have h2 := hδ₁ hd
    rw [Real.dist_eq] at h2
    linarith [(abs_lt.mp h2).1]
  -- Pick k₀ ∈ ((1 - β)/β, q/(1 - q)) with k₀ / (q (1 + k₀)) < mid
  set k_base := (1 - β) / β
  have hf_val : k_base / (q * (1 + k_base)) = (1 - β) / q := by
    unfold k_base; field_simp [hq0.ne', hβ_pos.ne']; ring
  have hf_cont : ContinuousAt (fun k : ℝ => k / (q * (1 + k))) k_base := by
    refine ContinuousAt.div continuousAt_id
      (continuousAt_const.mul (continuousAt_const.add continuousAt_id)) ?_
    change q * (1 + k_base) ≠ 0
    have h1 : 1 + k_base = 1 / β := by unfold k_base; field_simp [hβ_pos.ne']; ring
    rw [h1]; positivity
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hf_cont (mid - (1 - β) / q) (by linarith)
  set k₀ := k_base + min ((q / (1 - q) - k_base) / 2) (δ₂ / 2)
  have hk₀_gt : k_base < k₀ := by
    have : 0 < min ((q / (1 - q) - k_base) / 2) (δ₂ / 2) := lt_min (by linarith) (by linarith)
    linarith
  have hk₀_lt : k₀ < q / (1 - q) := by
    have : min ((q / (1 - q) - k_base) / 2) (δ₂ / 2) ≤ (q / (1 - q) - k_base) / 2 := min_le_left _ _
    linarith
  have hk₀_val : k₀ / (q * (1 + k₀)) < mid := by
    have hd : dist k₀ k_base < δ₂ := by
      rw [Real.dist_eq]
      have h1 : k₀ - k_base = min ((q / (1 - q) - k_base) / 2) (δ₂ / 2) := by unfold k₀; ring
      rw [h1, abs_of_pos (lt_min (by linarith) (by linarith))]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have h2 := hδ₂ hd
    rw [Real.dist_eq, hf_val] at h2
    linarith [(abs_lt.mp h2).2]
  exact ⟨k₀, lam, hk₀_gt, hk₀_lt, hlam_pos, hlam_lt, lt_trans hk₀_val hlam_s⟩

/-! ### 2. Inductive Visit-Mass Bound `ρ̄_j ≤ B j^{-s}` (Eq. (28)) -/

/-- Core inductive step of Theorem 4(1) (Eq. (28)):
For any retained unnormalized edge mass `piBar` on `ℤ≥0` that is non-crossing at every
`j ≤ N`, satisfies flow conservation `∑_{h < j} piBar h j = rhoBar j ≤ 1` and
`∑_{k > i} piBar i k ≤ rhoBar i`, and obeys the ratio/tail bounds (Eq. (27)) on `[j₀, N]`,
there exists `B ≥ 1` (depending only on `q, s, k₀, λ, c₃, C₂, j₀`, independent of `N` and `piBar`)
such that `rhoBar j ≤ B * (j : ℝ) ^ (-s)` for all `1 ≤ j ≤ N`. -/
theorem retained_visit_decay {q s k₀ lam c₃ C₂ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hc_pos : 0 < capNats q) (hca : capNats q < aParam q)
    (hs0 : 0 < s) (hk₀0 : 0 < k₀) (hk₀_lt : k₀ < q / (1 - q))
    (hlam0 : 0 < lam) (hlam_lt : lam < capNats q / aParam q)
    (hθ_lt : k₀ / (q * (1 + k₀)) < lam ^ s)
    (hc₃ : 0 < c₃) (hC₂ : 0 < C₂) (j₀ : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧
      ∀ (N : ℕ) (piBar : ℕ → ℕ → ℝ) (rhoBar pBar PBar : ℕ → ℝ),
        (∀ i j, 0 ≤ piBar i j) →
        (∀ i j, j ≤ i → piBar i j = 0) →
        (∀ j, 0 ≤ rhoBar j ∧ rhoBar j ≤ 1) →
        (∀ j, 1 ≤ j → ∑ h ∈ Finset.range j, piBar h j = rhoBar j) →
        (∀ j, 1 ≤ j → pBar j = ∑ h ∈ Finset.range j, piBar h j * edgeWeight q h j) →
        -- Non-crossing at every j ≤ N: if piBar i j > 0 and j ≤ N, then every edge to k > j starts at h ≥ i,
        -- yielding the upper bound PBar (j + 1) ≤ (rhoBar i - piBar i j) x_i + ∑_{i < h < j} rhoBar h x_h + x_j / q
        (∀ i j, i < j → j ≤ N → 0 < piBar i j →
          PBar (j + 1) ≤ (rhoBar i - piBar i j) * xGrid q i +
            (∑ h ∈ Finset.Ico (i + 1) j, rhoBar h * xGrid q h) + xGrid q j / q) →
        (∀ i j, i < j → j ≤ N → 0 < piBar i j → PBar (j + 1) ≤ xGrid q i / q) →
        -- Ratio & tail cap Eq. (27) on [j₀, N]
        (∀ j, j₀ ≤ j → j ≤ N →
          pBar j + xGrid q j * rhoBar j ≤ k₀ * PBar (j + 1) ∧
          c₃ * Real.exp (-capNats q * (j : ℝ)) ≤ PBar (j + 1) ∧
          pBar j + xGrid q j * rhoBar j ≤ C₂ * Real.exp (-capNats q * (j : ℝ))) →
        ∀ j : ℕ, 1 ≤ j → j ≤ N → rhoBar j ≤ B * (j : ℝ) ^ (-s) := by
  have hrpos : 0 < 1 - q := by linarith
  have hapos : 0 < aParam q := aParam_pos hq0 hq1
  set θ := k₀ / (q * (1 + k₀))
  have hθ_pos : 0 < θ := by unfold θ; positivity
  set β := Real.exp (-capNats q)
  have hβ_pos : 0 < β := Real.exp_pos _
  have hr_lt_β : 1 - q < β := by
    have h1 : Real.log (1 - q) < -capNats q := by unfold aParam at hca; linarith
    have h2 := Real.exp_lt_exp.mpr h1
    rwa [Real.exp_log hrpos] at h2
  have hca_lam : 0 < capNats q - aParam q * lam := by
    have := (lt_div_iff₀ hapos).mp hlam_lt; linarith
  -- Exponential decay to 0 for Case 1: C₂ * j^s * exp(-(c - a λ) j) → 0
  have hcase1_tend : Tendsto (fun j : ℕ => C₂ * (j : ℝ) ^ s * Real.exp (-(capNats q - aParam q * lam) * (j : ℝ)))
      atTop (𝓝 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s (capNats q - aParam q * lam) hca_lam
    have hcomp := (h.comp tendsto_natCast_atTop_atTop).const_mul C₂
    have h0 : Tendsto (fun j : ℕ => C₂ * ((j : ℝ) ^ s * Real.exp (-(capNats q - aParam q * lam) * (j : ℝ))))
        atTop (𝓝 0) := by simpa using hcomp
    refine h0.congr (fun j => ?_)
    ring
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp (hcase1_tend.eventually (gt_mem_nhds one_pos))
  -- Exponential decay to 0 for Case 2: (θ / (q c₃)) * j^s * ((1 - q) / β)^j → 0
  set gap_ratio := 1 - θ * lam ^ (-s)
  have hgap_pos : 0 < gap_ratio := by
    unfold gap_ratio
    have h1 : θ * lam ^ (-s) < 1 := by
      rw [Real.rpow_neg hlam0.le, ← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos hlam0 s)]
      exact hθ_lt
    linarith
  have hcase2_tend : Tendsto (fun j : ℕ =>
      (θ / (q * c₃)) * (j : ℝ) ^ s * ((1 - q) / β) ^ j) atTop (𝓝 0) := by
    have hrate : 0 < aParam q - capNats q := by linarith
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s (aParam q - capNats q) hrate
    have hcomp := (h.comp tendsto_natCast_atTop_atTop).const_mul (θ / (q * c₃))
    have h0 : Tendsto (fun j : ℕ => (θ / (q * c₃)) * ((j : ℝ) ^ s * Real.exp (-(aParam q - capNats q) * (j : ℝ))))
        atTop (𝓝 0) := by simpa using hcomp
    refine h0.congr (fun j => ?_)
    have hpow : ((1 - q) / β) ^ j = Real.exp (-(aParam q - capNats q) * (j : ℝ)) := by
      unfold β aParam
      conv_lhs => rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg, ← Real.exp_log hrpos, ← Real.exp_add,
        ← Real.exp_nat_mul]
      congr 1; ring
    rw [hpow]; ring
  obtain ⟨J₂, hJ₂⟩ := eventually_atTop.mp (hcase2_tend.eventually (gt_mem_nhds hgap_pos))
  -- Choose threshold j₁ and constant B = max 1 (j₁^s)
  set j₁ := max (max j₀ (Nat.ceil (1 / lam) + 1)) (max J₁ J₂)
  set B := max (1 : ℝ) ((j₁ : ℝ) ^ s)
  have hB_ge1 : 1 ≤ B := le_max_left _ _
  refine ⟨B, hB_ge1, fun N piBar rhoBar pBar PBar hpi0 hpi_up hrho hrho_in hpBar hPBar_nc hPBar_simple hcap => ?_⟩
  intro j hj1 hjN
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hsmall : j ≤ j₁
    · -- Base range 1 ≤ j ≤ j₁: rhoBar j ≤ 1 ≤ B * j^{-s} since B ≥ j₁^s ≥ j^s
      have hjs_le : (j : ℝ) ^ s ≤ B := by
        calc (j : ℝ) ^ s ≤ (j₁ : ℝ) ^ s :=
              Real.rpow_le_rpow (Nat.cast_nonneg j) (by exact_mod_cast hsmall) hs0.le
          _ ≤ B := le_max_right _ _
      have hjs_pos : 0 < (j : ℝ) ^ s := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < j)) s
      have h1 : 1 ≤ B * (j : ℝ) ^ (-s) := by
        rw [Real.rpow_neg (Nat.cast_nonneg j), ← div_eq_mul_inv, one_le_div hjs_pos]
        exact hjs_le
      linarith [(hrho j).2]
    · push_neg at hsmall
      have hj_ge_j0 : j₀ ≤ j := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hsmall.le
      have hcap_j := hcap j hj_ge_j0 hjN
      rcases (hrho j).1.eq_or_lt with hrho0 | hrho_pos
      · rw [← hrho0]; exact mul_nonneg (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg j) (-s))
      · -- Choose i = max { h < j | piBar h j > 0 }
        set active := (Finset.range j).filter (fun h => 0 < piBar h j)
        have hne : active.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have h0 : rhoBar j = 0 := by
            rw [← hrho_in j hj1]
            refine Finset.sum_eq_zero (fun h hh => ?_)
            have hnot : ¬ 0 < piBar h j := fun hp => by
              have : h ∈ active := Finset.mem_filter.mpr ⟨hh, hp⟩
              rw [hempty] at this; exact Finset.notMem_empty h this
            exact le_antisymm (not_lt.mp hnot) (hpi0 h j)
          linarith
        set i := active.max' hne
        have hi_mem : i ∈ active := Finset.max'_mem active hne
        have hij : i < j := Finset.mem_range.mp (Finset.mem_filter.mp hi_mem).1
        have hpi_ij_pos : 0 < piBar i j := (Finset.mem_filter.mp hi_mem).2
        have hpi_zero_gt : ∀ h, i < h → h < j → piBar h j = 0 := by
          intro h hih hhj
          by_contra hne0
          have hpos : 0 < piBar h j := lt_of_le_of_ne (hpi0 h j) (Ne.symm hne0)
          have hle : h ≤ i := Finset.le_max' active h (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hhj, hpos⟩)
          omega
        -- Identity: pBar j + x_j * rhoBar j = ∑_{h ≤ i} piBar h j * x_h
        have hsum_x : pBar j + xGrid q j * rhoBar j =
            ∑ h ∈ Finset.range (i + 1), piBar h j * xGrid q h := by
          rw [hpBar j hj1, ← hrho_in j hj1, Finset.mul_sum]
          have h1 : (∑ h ∈ Finset.range j, piBar h j * edgeWeight q h j) +
              (∑ h ∈ Finset.range j, xGrid q j * piBar h j) =
              ∑ h ∈ Finset.range j, piBar h j * xGrid q h := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun h _ => ?_)
            unfold edgeWeight; ring
          rw [h1, ← Finset.sum_range_add_sum_Ico _ (show i + 1 ≤ j by omega)]
          have hz : ∑ h ∈ Finset.Ico (i + 1) j, piBar h j * xGrid q h = 0 :=
            Finset.sum_eq_zero (fun h hh => by
              rw [hpi_zero_gt h (by have := (Finset.mem_Ico.mp hh).1; omega) (Finset.mem_Ico.mp hh).2, zero_mul])
          linarith
        rcases lt_or_ge (i : ℝ) (lam * (j : ℝ)) with hcase1 | hcase2
        · -- Case 1: i < λ j
          have hxi_gt : Real.exp (-aParam q * lam * (j : ℝ)) < xGrid q i := by
            have h1 : xGrid q i = Real.exp (-aParam q * (i : ℝ)) := by
              unfold xGrid aParam; rw [neg_neg, ← Real.rpow_def_of_pos hrpos, Real.rpow_natCast]
            rw [h1]
            exact Real.exp_lt_exp.mpr (by nlinarith)
          have hrho_le_x : rhoBar j * xGrid q i ≤ pBar j + xGrid q j * rhoBar j := by
            rw [hsum_x, ← hrho_in j hj1]
            have hrho_split : ∑ h ∈ Finset.range j, piBar h j = ∑ h ∈ Finset.range (i + 1), piBar h j := by
              rw [← Finset.sum_range_add_sum_Ico _ (show i + 1 ≤ j by omega)]
              have hz : ∑ h ∈ Finset.Ico (i + 1) j, piBar h j = 0 :=
                Finset.sum_eq_zero (fun h hh =>
                  hpi_zero_gt h (by have := (Finset.mem_Ico.mp hh).1; omega) (Finset.mem_Ico.mp hh).2)
              linarith
            rw [hrho_split, Finset.sum_mul]
            refine Finset.sum_le_sum (fun h hh => ?_)
            have hhi : h ≤ i := by have := Finset.mem_range.mp hh; omega
            have hxh : xGrid q i ≤ xGrid q h := by
              rcases hhi.eq_or_lt with rfl | hlt
              · exact le_rfl
              · exact (xGrid_strictAnti hq0 hq1 hlt).le
            exact mul_le_mul_of_nonneg_left hxh (hpi0 h j)
          have hrho_bound : rhoBar j ≤ C₂ * Real.exp (-(capNats q - aParam q * lam) * (j : ℝ)) := by
            have h1 : rhoBar j * Real.exp (-aParam q * lam * (j : ℝ)) ≤
                C₂ * Real.exp (-capNats q * (j : ℝ)) := by
              have h2 : rhoBar j * Real.exp (-aParam q * lam * (j : ℝ)) ≤ rhoBar j * xGrid q i :=
                mul_le_mul_of_nonneg_left hxi_gt.le (hrho j).1
              linarith [hcap_j.2.2]
            have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (aParam q * lam * (j : ℝ))).le
            have hlhs : rhoBar j * Real.exp (-aParam q * lam * (j : ℝ)) *
                Real.exp (aParam q * lam * (j : ℝ)) = rhoBar j := by
              rw [mul_assoc, ← Real.exp_add]; simp
            have hrhs : C₂ * Real.exp (-capNats q * (j : ℝ)) * Real.exp (aParam q * lam * (j : ℝ)) =
                C₂ * Real.exp (-(capNats q - aParam q * lam) * (j : ℝ)) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
            linarith
          have hj_J₁ : J₁ ≤ j := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hsmall.le
          have hJ1_lt : C₂ * (j : ℝ) ^ s * Real.exp (-(capNats q - aParam q * lam) * (j : ℝ)) < 1 := hJ₁ j hj_J₁
          have hjs_pos : 0 < (j : ℝ) ^ s := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < j)) s
          have hle_js : C₂ * Real.exp (-(capNats q - aParam q * lam) * (j : ℝ)) ≤ (j : ℝ) ^ (-s) := by
            rw [Real.rpow_neg (Nat.cast_nonneg j), ← one_div, le_div_iff₀ hjs_pos]
            linarith
          have h1 : (j : ℝ) ^ (-s) ≤ B * (j : ℝ) ^ (-s) := by
            nlinarith [Real.rpow_nonneg (Nat.cast_nonneg j) (-s)]
          linarith
        · -- Case 2: i ≥ λ j (so 1 ≤ i < j)
          have hi1 : 1 ≤ i := by
            have hj_lam : 1 / lam < (j : ℝ) := by
              have h1 : (Nat.ceil (1 / lam) : ℝ) + 1 ≤ (j : ℝ) := by
                exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hsmall.le
              linarith [Nat.le_ceil (1 / lam)]
            have h2 : 1 < lam * (j : ℝ) := by
              have := (div_lt_iff₀ hlam0).mp hj_lam; linarith
            have hi_gt1 : (1 : ℝ) < (i : ℝ) := lt_of_lt_of_le h2 hcase2
            exact_mod_cast hi_gt1.le
          set M := B * (lam * (j : ℝ)) ^ (-s)
          set y := piBar i j
          have hM_ge : ∀ l : ℕ, i ≤ l → l < j → rhoBar l ≤ M := by
            intro l hil hlj
            have hl1 : 1 ≤ l := by omega
            have hih := ih l hlj hl1 (by omega)
            have hl_ge : lam * (j : ℝ) ≤ (l : ℝ) := le_trans hcase2 (by exact_mod_cast hil)
            have hrpow : (l : ℝ) ^ (-s) ≤ (lam * (j : ℝ)) ^ (-s) :=
              Real.rpow_le_rpow_of_nonpos (mul_pos hlam0 (by exact_mod_cast (by omega : 0 < j)))
                hl_ge (by linarith)
            exact le_trans hih (mul_le_mul_of_nonneg_left hrpow (by linarith))
          -- LHS lower bound (Eq. (29)): pBar j + x_j rhoBar j ≥ x_i (y + (rhoBar j - y) / r)
          have hlhs_ge : xGrid q i * (y + (rhoBar j - y) / (1 - q)) ≤ pBar j + xGrid q j * rhoBar j := by
            rw [hsum_x, Finset.sum_range_succ]
            have hrho_split : ∑ h ∈ Finset.range i, piBar h j = rhoBar j - y := by
              have h1 : ∑ h ∈ Finset.range j, piBar h j = ∑ h ∈ Finset.range (i + 1), piBar h j := by
                rw [← Finset.sum_range_add_sum_Ico _ (show i + 1 ≤ j by omega)]
                have hz : ∑ h ∈ Finset.Ico (i + 1) j, piBar h j = 0 :=
                  Finset.sum_eq_zero (fun h hh =>
                    hpi_zero_gt h (by have := (Finset.mem_Ico.mp hh).1; omega) (Finset.mem_Ico.mp hh).2)
                linarith
              rw [hrho_in j hj1, Finset.sum_range_succ] at h1
              unfold y; linarith
            have hlt_i : (xGrid q i / (1 - q)) * (rhoBar j - y) ≤
                ∑ h ∈ Finset.range i, piBar h j * xGrid q h := by
              rw [← hrho_split, Finset.mul_sum]
              refine Finset.sum_le_sum (fun h hh => ?_)
              have hhi : h ≤ i - 1 := by have := Finset.mem_range.mp hh; omega
              have hxh : xGrid q (i - 1) ≤ xGrid q h := by
                rcases hhi.eq_or_lt with rfl | hlt
                · exact le_rfl
                · exact (xGrid_strictAnti hq0 hq1 hlt).le
              have hxim1 : xGrid q (i - 1) = xGrid q i / (1 - q) := by
                unfold xGrid; conv_rhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
                field_simp [hrpos.ne']
              rw [hxim1] at hxh
              nlinarith [hpi0 h j]
            have halg : xGrid q i * (y + (rhoBar j - y) / (1 - q)) =
                (xGrid q i / (1 - q)) * (rhoBar j - y) + y * xGrid q i := by ring
            linarith
          -- RHS upper bound (Eq. (30)): PBar (j + 1) ≤ x_i (M / q - y) + x_j / q
          have hrhs_le : PBar (j + 1) ≤ xGrid q i * (M / q - y) + xGrid q j / q := by
            have hnc := hPBar_nc i j hij hjN hpi_ij_pos
            have hrho_i : rhoBar i ≤ M := hM_ge i le_rfl hij
            have hmid_le : ∑ h ∈ Finset.Ico (i + 1) j, rhoBar h * xGrid q h ≤
                M * (xGrid q (i + 1) / q) := by
              have h1 : ∑ h ∈ Finset.Ico (i + 1) j, rhoBar h * xGrid q h ≤
                  ∑ h ∈ Finset.Ico (i + 1) j, M * xGrid q h :=
                Finset.sum_le_sum (fun h hh => mul_le_mul_of_nonneg_right
                  (hM_ge h (by have := (Finset.mem_Ico.mp hh).1; omega) (Finset.mem_Ico.mp hh).2)
                  (xGrid_pos hq1 h).le)
              rw [← Finset.mul_sum] at h1
              have hgeom : ∑ h ∈ Finset.Ico (i + 1) j, xGrid q h ≤ xGrid q (i + 1) / q := by
                have hg : HasSum (fun k : ℕ => xGrid q (i + 1) * (1 - q) ^ k) (xGrid q (i + 1) / q) := by
                  have := (hasSum_geometric_of_lt_one hrpos.le (by linarith)).mul_left (xGrid q (i + 1))
                  convert this using 1; ring
                have heq : ∑ h ∈ Finset.Ico (i + 1) j, xGrid q h =
                    ∑ k ∈ Finset.range (j - (i + 1)), xGrid q (i + 1) * (1 - q) ^ k := by
                  rw [Finset.sum_Ico_eq_sum_range]
                  refine Finset.sum_congr rfl (fun k _ => by unfold xGrid; rw [pow_add])
                rw [heq, ← hg.tsum_eq]
                exact hg.summable.sum_le_tsum _ (fun k _ => mul_nonneg (xGrid_pos hq1 _).le (pow_nonneg hrpos.le k))
              exact le_trans h1 (mul_le_mul_of_nonneg_left hgeom (by unfold M; positivity))
            have hxi1 : xGrid q (i + 1) = (1 - q) * xGrid q i := by
              unfold xGrid; rw [pow_succ']
            have hcomb : (M - y) * xGrid q i + M * (xGrid q (i + 1) / q) = xGrid q i * (M / q - y) := by
              rw [hxi1]; field_simp [hq0.ne']; ring
            have h1 : (rhoBar i - y) * xGrid q i ≤ (M - y) * xGrid q i :=
              mul_le_mul_of_nonneg_right (by linarith) (xGrid_pos hq1 i).le
            linarith
          -- Combine LHS and RHS via hcap_j.1, divide by x_i, and use 1 + k₀ < 1/r
          have hrho_θ : rhoBar j ≤ θ * (M + xGrid q j / xGrid q i) := by
            have hk_rhs : k₀ * PBar (j + 1) ≤ k₀ * (xGrid q i * (M / q - y) + xGrid q j / q) :=
              mul_le_mul_of_nonneg_left hrhs_le (by linarith)
            have hcomb : xGrid q i * (y + (rhoBar j - y) / (1 - q)) ≤
                k₀ * (xGrid q i * (M / q - y) + xGrid q j / q) := by linarith [hcap_j.1, hk_rhs]
            have hxi_pos := xGrid_pos hq1 i
            have hdiv : y + (rhoBar j - y) / (1 - q) ≤
                k₀ * (M / q - y) + (k₀ / q) * (xGrid q j / xGrid q i) := by
              have h1 := mul_le_mul_of_nonneg_left hcomb (inv_pos.mpr hxi_pos).le
              have hl : (xGrid q i)⁻¹ * (xGrid q i * (y + (rhoBar j - y) / (1 - q))) =
                  y + (rhoBar j - y) / (1 - q) := by field_simp [hxi_pos.ne']
              have hr : (xGrid q i)⁻¹ * (k₀ * (xGrid q i * (M / q - y) + xGrid q j / q)) =
                  k₀ * (M / q - y) + (k₀ / q) * (xGrid q j / xGrid q i) := by
                field_simp [hxi_pos.ne', hq0.ne']
              linarith
            have hrho_sub_y : 0 ≤ rhoBar j - y := by
              rw [← hrho_in j hj1]; unfold y
              have hmem : i ∈ Finset.range j := Finset.mem_range.mpr hij
              linarith [Finset.single_le_sum (fun h _ => hpi0 h j) hmem]
            have h1k0_lt : 1 + k₀ < 1 / (1 - q) := by
              have h1 : 1 + k₀ < 1 + q / (1 - q) := by linarith
              have h2 : 1 + q / (1 - q) = 1 / (1 - q) := by field_simp [hrpos.ne']; ring
              linarith
            have hstep : (1 + k₀) * rhoBar j ≤ (k₀ / q) * (M + xGrid q j / xGrid q i) := by
              have h1 : (1 + k₀) * (rhoBar j - y) ≤ (1 / (1 - q)) * (rhoBar j - y) :=
                mul_le_mul_of_nonneg_right h1k0_lt.le hrho_sub_y
              have h2 : (1 + k₀) * rhoBar j = (1 + k₀) * y + (1 + k₀) * (rhoBar j - y) := by ring
              have h3 : (1 / (1 - q)) * (rhoBar j - y) = (rhoBar j - y) / (1 - q) := by ring
              have h4 : k₀ * (M / q - y) + (k₀ / q) * (xGrid q j / xGrid q i) =
                  (k₀ / q) * (M + xGrid q j / xGrid q i) - k₀ * y := by ring
              linarith
            have h1k0_pos : 0 < 1 + k₀ := by linarith
            have hfin := (le_div_iff₀' h1k0_pos).mpr hstep
            have hθ_eq : (k₀ / q) * (M + xGrid q j / xGrid q i) / (1 + k₀) =
                θ * (M + xGrid q j / xGrid q i) := by unfold θ; field_simp [hq0.ne', h1k0_pos.ne']
            linarith
          -- Bound x_j / x_i ≤ (q c₃)⁻¹ * ((1 - q) / β)^j via c₃ β^j ≤ PBar(j+1) ≤ x_i / q
          have hratio_le : xGrid q j / xGrid q i ≤ (1 / (q * c₃)) * ((1 - q) / β) ^ j := by
            have hxi_ge : q * c₃ * β ^ j ≤ xGrid q i := by
              have h1 : c₃ * β ^ j ≤ xGrid q i / q := by
                have hβj : β ^ j = Real.exp (-capNats q * (j : ℝ)) := by
                  unfold β; rw [← Real.exp_nat_mul]; congr 1; ring
                rw [hβj]
                linarith [hcap_j.2.1, hPBar_simple i j hij hjN hpi_ij_pos]
              have := (le_div_iff₀ hq0).mp h1
              linarith
            have hxj_eq : xGrid q j = ((1 - q) / β) ^ j * β ^ j := by
              unfold xGrid; rw [div_pow, div_mul_cancel₀ _ (pow_pos hβ_pos j).ne']
            rw [hxj_eq, div_le_iff₀ (xGrid_pos hq1 i)]
            have h1 : ((1 - q) / β) ^ j * β ^ j = (1 / (q * c₃)) * ((1 - q) / β) ^ j * (q * c₃ * β ^ j) := by
              field_simp [hq0.ne', hc₃.ne']
            rw [h1]
            exact mul_le_mul_of_nonneg_left hxi_ge (by positivity)
          -- Close the induction!
          have hj_J₂ : J₂ ≤ j := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hsmall.le
          have hJ2_lt : (θ / (q * c₃)) * (j : ℝ) ^ s * ((1 - q) / β) ^ j < gap_ratio := hJ₂ j hj_J₂
          have hjs_pos : 0 < (j : ℝ) ^ s := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < j)) s
          have hM_eq : θ * M = B * (j : ℝ) ^ (-s) * (θ * lam ^ (-s)) := by
            unfold M
            rw [Real.mul_rpow hlam0.le (Nat.cast_nonneg j)]
            ring
          have hrem_le : θ * (xGrid q j / xGrid q i) ≤ B * (j : ℝ) ^ (-s) * gap_ratio := by
            have h1 : θ * (xGrid q j / xGrid q i) ≤ (θ / (q * c₃)) * ((1 - q) / β) ^ j := by
              have hm := mul_le_mul_of_nonneg_left hratio_le hθ_pos.le
              have heq : θ * ((1 / (q * c₃)) * ((1 - q) / β) ^ j) = (θ / (q * c₃)) * ((1 - q) / β) ^ j := by ring
              linarith
            have h2 : (θ / (q * c₃)) * ((1 - q) / β) ^ j ≤ (j : ℝ) ^ (-s) * gap_ratio := by
              rw [Real.rpow_neg (Nat.cast_nonneg j), ← div_eq_inv_mul, le_div_iff₀ hjs_pos]
              have h3 : (θ / (q * c₃)) * ((1 - q) / β) ^ j * (j : ℝ) ^ s =
                  (θ / (q * c₃)) * (j : ℝ) ^ s * ((1 - q) / β) ^ j := by ring
              linarith
            have h3 : (j : ℝ) ^ (-s) * gap_ratio ≤ B * (j : ℝ) ^ (-s) * gap_ratio := by
              have hm := mul_le_mul_of_nonneg_right hB_ge1
                (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg j) (-s)) hgap_pos.le)
              simpa [one_mul, mul_assoc] using hm
            exact le_trans (le_trans h1 h2) h3
          have hsum_bracket : B * (j : ℝ) ^ (-s) * (θ * lam ^ (-s)) + B * (j : ℝ) ^ (-s) * gap_ratio =
              B * (j : ℝ) ^ (-s) := by unfold gap_ratio; ring
          calc rhoBar j ≤ θ * (M + xGrid q j / xGrid q i) := hrho_θ
            _ = θ * M + θ * (xGrid q j / xGrid q i) := mul_add _ _ _
            _ ≤ B * (j : ℝ) ^ (-s) * (θ * lam ^ (-s)) + B * (j : ℝ) ^ (-s) * gap_ratio := by
                rw [hM_eq]; exact add_le_add le_rfl hrem_le
            _ = B * (j : ℝ) ^ (-s) := hsum_bracket

/-! ### 3. Countable Non-Attainment and Entropy Scaling Consequences -/

/-- No countable probability distribution can have `sup_u P(U = u) ≤ 0`. -/
lemma no_countable_zero_maxAtom {prob : ℕ → ℝ} (h0 : ∀ u, 0 ≤ prob u) (hsum : HasSum prob 1)
    (hbound : ∀ δ : ℝ, 0 < δ → ∀ u : ℕ, prob u ≤ δ) : False := by
  have hzero : ∀ u : ℕ, prob u = 0 := fun u =>
    le_antisymm (le_of_forall_pos_le_add (fun δ hδ => by simpa using hbound δ hδ u)) (h0 u)
  have h1 := hsum.tsum_eq
  simp [hzero] at h1

/-- Min-entropy lower bound from the atom bound `sup_u P(U = u) ≤ C (ln(1/ε))^{-s}`:
`H_∞(U) ≥ s ln ln(1/ε) - ln C`, and when `H(U)` is summable, `H_∞(U) ≤ H(U)`. -/
lemma entropy_lower_of_atom_bound {q : ℝ} (D : DiscreteStrategy q) {C s eps : ℝ}
    (hC : 0 < C) (hs : 0 < s) (heps0 : 0 < eps) (heps1 : eps < Real.exp (-1))
    (hatom : D.maxAtom ≤ C * (Real.log (1 / eps)) ^ (-s))
    (hsum_ent : Summable (fun u => negMulLog (D.prob u))) :
    s * Real.log (Real.log (1 / eps)) - Real.log C ≤ D.minEnt ∧
    D.minEnt ≤ D.auxEnt := by
  have hlog_gt1 : 1 < Real.log (1 / eps) := by
    have h1 : Real.exp 1 < 1 / eps := by
      rw [lt_div_iff₀ heps0]
      have h2 := mul_lt_mul_of_pos_left heps1 (Real.exp_pos 1)
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (1 / eps) := Real.log_lt_log (Real.exp_pos 1) h1
  have hlog_pos : 0 < Real.log (1 / eps) := lt_trans zero_lt_one hlog_gt1
  have hmax_pos : 0 < D.maxAtom := by
    have hex : ∃ u : ℕ, 0 < D.prob u := by
      by_contra hall; push_neg at hall
      have h0 : ∀ u, D.prob u = 0 := fun u => le_antisymm (hall u) (D.prob_nonneg u)
      have h1 := D.prob_hasSum.tsum_eq; simp [h0] at h1
    obtain ⟨u, hu⟩ := hex
    have hbdd : BddAbove (Set.range D.prob) := ⟨1, by
      rintro _ ⟨v, rfl⟩
      have := D.prob_hasSum.summable.le_tsum v (fun k _ => D.prob_nonneg k)
      rwa [D.prob_hasSum.tsum_eq] at this⟩
    exact lt_of_lt_of_le hu (le_ciSup hbdd u)
  constructor
  · unfold DiscreteStrategy.minEnt
    have hlog := Real.log_le_log hmax_pos hatom
    rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hlog_pos (-s)).ne',
      Real.log_rpow hlog_pos] at hlog
    linarith
  · have hbdd : BddAbove (Set.range D.prob) := ⟨1, by
      rintro _ ⟨v, rfl⟩
      have := D.prob_hasSum.summable.le_tsum v (fun k _ => D.prob_nonneg k)
      rwa [D.prob_hasSum.tsum_eq] at this⟩
    have hpt : ∀ u : ℕ, D.minEnt * D.prob u ≤ negMulLog (D.prob u) := by
      intro u
      rcases (D.prob_nonneg u).eq_or_lt with h0 | hpos
      · rw [← h0, mul_zero, negMulLog_zero]
      · unfold DiscreteStrategy.minEnt negMulLog
        have hle : D.prob u ≤ D.maxAtom := le_ciSup hbdd u
        have hlog := Real.log_le_log hpos hle
        nlinarith
    have hle := (D.prob_hasSum.summable.mul_left D.minEnt).tsum_le_tsum hpt hsum_ent
    rw [tsum_mul_left, D.prob_hasSum.tsum_eq, mul_one] at hle
    exact hle

/-! ### 4. Finite-Alphabet Pigeonhole Lower Bound (`c < a`) and Zero-Density Contradiction (`c = a`) -/

/-- Binary Bregman lower bound used in Theorem 4(2) (line 1174):
if `0 ≤ v ≤ p / 2` and `0 < p`, then `((1 - ln 2) / 2) * p ≤ bregman v p`. -/
lemma bregman_half_lower {v p : ℝ} (hv0 : 0 ≤ v) (hp0 : 0 < p) (hvp : v ≤ p / 2) :
    ((1 - Real.log 2) / 2) * p ≤ bregman v p := by
  unfold bregman
  by_cases h0 : v = 0
  · subst h0; simp
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith
  · simp only [h0, ↓reduceIte]
    have hv_pos : 0 < v := lt_of_le_of_ne hv0 (Ne.symm h0)
    -- Write x = v / p ∈ (0, 1/2]: bregman v p = p * (x ln x - x + 1).
    -- On (0, 1/2], x ln x - x + 1 is decreasing (deriv = ln x < 0), so ≥ (1/2) ln(1/2) - 1/2 + 1 = (1 - ln 2)/2!
    set x := v / p
    have hx_pos : 0 < x := div_pos hv_pos hp0
    have hx_le : x ≤ 1 / 2 := (div_le_iff₀ hp0).mpr (by linarith)
    have hf_ge : (1 - Real.log 2) / 2 ≤ x * Real.log x - x + 1 := by
      have hcont : ContinuousOn (fun t : ℝ => t * Real.log t - t + 1) (Set.Icc x (1 / 2)) :=
        ((Real.continuous_mul_log.sub continuous_id).add continuous_const).continuousOn
      have hderiv : ∀ t ∈ Set.Ioo x (1 / 2), HasDerivAt (fun s => s * Real.log s - s + 1) (Real.log t) t := by
        intro t ht
        have ht_pos : 0 < t := lt_trans hx_pos ht.1
        have h1 := ((hasDerivAt_id' t).mul (Real.hasDerivAt_log ht_pos.ne')).sub (hasDerivAt_id' t)
        have h2 := h1.add_const 1
        convert h2 using 1
        field_simp [ht_pos.ne']; ring
      have hnonpos : ∀ t ∈ Set.Ioo x (1 / 2), Real.log t ≤ 0 := fun t ht =>
        Real.log_nonpos (lt_trans hx_pos ht.1).le (by linarith [ht.2])
      have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x (1 / 2)) hcont
        (fun t ht => (hderiv t (by simpa [interior_Icc] using ht)).hasDerivWithinAt)
        (fun t ht => hnonpos t (by simpa [interior_Icc] using ht))
        (Set.left_mem_Icc.mpr hx_le) (Set.right_mem_Icc.mpr hx_le) hx_le
      have hval : (1 / 2 : ℝ) * Real.log (1 / 2) - 1 / 2 + 1 = (1 - Real.log 2) / 2 := by
        rw [one_div, Real.log_inv]; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hf_ge hp0.le
    have hrhs : p * (x * Real.log x - x + 1) = v * Real.log (v / p) - v + p := by
      unfold x; field_simp [hp0.ne']
    linarith

/-- Pigeonhole principle for `m` infinite schedules on `{k + 1, ..., N}` when `N - k > m`
(Theorem 4(2), line 1164): there exists `t ∈ {k + 1, ..., N}` that is not the first element
strictly above `k` of any of the `m` schedules. -/
lemma pigeonhole_non_first_after {m k N : ℕ} (hgap : m < N - k) (firstAfter : Fin m → ℕ) :
    ∃ t : ℕ, k + 1 ≤ t ∧ t ≤ N ∧ ∀ l : Fin m, firstAfter l ≠ t := by
  set S := Finset.Icc (k + 1) N
  set img := Finset.univ.image firstAfter
  have hcard_img : img.card ≤ m := le_trans Finset.card_image_le (by simp)
  have hcard_S : S.card = N - k := by
    unfold S; rw [Nat.card_Icc]; omega
  have hlt : img.card < S.card := by omega
  have hne : (S \ img).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    have := Finset.card_le_card hsub
    omega
  obtain ⟨t, ht⟩ := hne
  have htS := (Finset.mem_sdiff.mp ht).1
  have htNot := (Finset.mem_sdiff.mp ht).2
  refine ⟨t, (Finset.mem_Icc.mp htS).1, (Finset.mem_Icc.mp htS).2, fun l hl => ?_⟩
  apply htNot
  exact Finset.mem_image.mpr ⟨l, Finset.mem_univ l, hl⟩

/-- Zero-density contradiction for `c = a` (Theorem 4(2), lines 1181-1197):
if `m` schedules cover `ℕ≥1`, they cannot all have asymptotic density `0`. -/
lemma finite_union_zero_density_contradiction {m : ℕ} (scheds : Fin m → Set ℕ)
    (hcover : ∀ t : ℕ, 1 ≤ t → ∃ l : Fin m, t ∈ scheds l)
    (hzero : ∀ l : Fin m, ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (((Finset.Icc 1 N).filter (fun t => t ∈ scheds l)).card : ℝ) / (N : ℝ) < ε) :
    False := by
  by_cases hm0 : m = 0
  · subst hm0
    obtain ⟨l, _⟩ := hcover 1 le_rfl
    exact Fin.elim0 l
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hex : ∀ l : Fin m, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        (((Finset.Icc 1 N).filter (fun t => t ∈ scheds l)).card : ℝ) / (N : ℝ) < 1 / (2 * (m : ℝ)) :=
      fun l => hzero l (1 / (2 * (m : ℝ))) (by positivity)
    choose N₀ hN₀ using hex
    set N := max 1 (Finset.univ.sup N₀)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    -- By union bound: N = |(Icc 1 N)| ≤ ∑_l |(Icc 1 N).filter (· ∈ scheds l)| < m * (N / (2m)) = N/2!
    have hsub : Finset.Icc 1 N ⊆ Finset.univ.biUnion (fun l : Fin m => (Finset.Icc 1 N).filter (fun t => t ∈ scheds l)) := by
      intro t ht
      obtain ⟨l, hl⟩ := hcover t (Finset.mem_Icc.mp ht).1
      exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, Finset.mem_filter.mpr ⟨ht, hl⟩⟩
    have hcard_le : (N : ℝ) ≤ ∑ l : Fin m, (((Finset.Icc 1 N).filter (fun t => t ∈ scheds l)).card : ℝ) := by
      have h1 : N ≤ (Finset.univ.biUnion (fun l : Fin m => (Finset.Icc 1 N).filter (fun t => t ∈ scheds l))).card := by
        have hIcc : (Finset.Icc 1 N).card = N := by rw [Nat.card_Icc]; omega
        calc N = (Finset.Icc 1 N).card := hIcc.symm
          _ ≤ (Finset.univ.biUnion (fun l : Fin m => (Finset.Icc 1 N).filter (fun t => t ∈ scheds l))).card :=
            Finset.card_le_card hsub
      have h2 := le_trans h1 Finset.card_biUnion_le
      exact_mod_cast h2
    have hsum_lt : ∑ l : Fin m, (((Finset.Icc 1 N).filter (fun t => t ∈ scheds l)).card : ℝ) < (N : ℝ) / 2 := by
      have hterm : ∀ l : Fin m, (((Finset.Icc 1 N).filter (fun t => t ∈ scheds l)).card : ℝ) < (N : ℝ) / (2 * (m : ℝ)) := by
        intro l
        have hNl : N₀ l ≤ N := le_trans (Finset.le_sup (f := N₀) (Finset.mem_univ l)) (le_max_right _ _)
        have hlt := hN₀ l N hNl
        have h1 := (div_lt_iff₀ hN_pos).mp hlt
        linarith [show 1 / (2 * (m : ℝ)) * (N : ℝ) = (N : ℝ) / (2 * (m : ℝ)) by ring]
      have hne : (Finset.univ : Finset (Fin m)).Nonempty := by
        refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have hsum := Finset.sum_lt_sum_of_nonempty hne (fun l _ => hterm l)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      have hsimp : (m : ℝ) * ((N : ℝ) / (2 * (m : ℝ))) = (N : ℝ) / 2 := by field_simp [hm_pos.ne']
      linarith
    linarith

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity
