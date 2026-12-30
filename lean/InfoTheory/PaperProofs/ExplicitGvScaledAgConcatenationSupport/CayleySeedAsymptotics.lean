import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.Defs
import Lean.Util.CollectAxioms

/-!
# Asymptotic Consequences of the Constant-`δ` Cayley Seed-Rate Bound

Derives the two asymptotic regimes stated after eq. `(cayley-seed)` in Theorem 3(b):
1. Large-`m` regime (`m ≥ 8 / (ε ln 2)`): overhead is `O((log m) / m)`.
2. Polynomial-alphabet regime (`m = (1 / η) log₂(1 / ε) + O(1)`, `Q = O(ε^{-r/η})`):
   overhead is `≤ 2 η + o_ε(1)`.
-/

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

noncomputable section

/-- In the large-`m` regime `m ≥ 8 / (ε ln 2)`, `ν = 1/2`, so the Cayley seed-rate
    overhead above `2 γ(δ, δ_in)` is at most `(log2 (32 * (m + 2) * ln 2) + 2) / m`. -/
theorem constDelta_cayley_seed_large_m {m k : ℕ} {ε : ℝ}
    (hm : 1 ≤ m) (hkm : k ≤ m) (hε : 0 < ε) (hlarge : 8 / (ε * Real.log 2) ≤ (m : ℝ)) :
    let Q := (2 : ℝ) ^ k
    let ν := min (1 / 2 : ℝ) (ε * (m : ℝ) * Real.log 2 / 16)
    (log2 (32 * Real.log (4 * Q)) + 2 * log2 (1 / ν)) / (m : ℝ) ≤
      (log2 (32 * ((m : ℝ) + 2) * Real.log 2) + 2) / (m : ℝ) := by
  intro Q ν
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hν_eq : ν = 1 / 2 := by
    apply min_eq_left
    have h1 := (div_le_iff₀ (mul_pos hε hl)).mp hlarge
    linarith
  have hlogν : log2 (1 / ν) = 1 := by
    rw [hν_eq, one_div_one_div, log2, div_self hl.ne']
  have h4Q_le : 4 * Q ≤ (2 : ℝ) ^ (m + 2) := by
    dsimp only [Q]
    calc 4 * (2 : ℝ) ^ k = (2 : ℝ) ^ (k + 2) := by rw [pow_add]; norm_num; ring
      _ ≤ (2 : ℝ) ^ (m + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hlog4Q : Real.log (4 * Q) ≤ ((m : ℝ) + 2) * Real.log 2 := by
    have h4Q_pos : 0 < 4 * Q := by dsimp [Q]; positivity
    calc Real.log (4 * Q) ≤ Real.log ((2 : ℝ) ^ (m + 2)) := Real.log_le_log h4Q_pos h4Q_le
      _ = ((m : ℝ) + 2) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
  have hlog4Q_pos : 0 < Real.log (4 * Q) := by
    apply Real.log_pos
    have h1 : (1 : ℝ) ≤ Q := by dsimp [Q]; exact one_le_pow₀ (by norm_num)
    linarith
  have hlog2_le : log2 (32 * Real.log (4 * Q)) ≤ log2 (32 * ((m : ℝ) + 2) * Real.log 2) := by
    rw [log2, log2]
    apply div_le_div_of_nonneg_right _ hl.le
    exact Real.log_le_log (by positivity) (by nlinarith)
  rw [hlogν]
  exact div_le_div_of_nonneg_right (by linarith) hm_pos.le

/-- An explicit logarithmic overhead bound in the large-block regime. -/
theorem constDelta_cayley_seed_large_m_log_bound {m k : ℕ} {ε : ℝ}
    (hm : 2 ≤ m) (hkm : k ≤ m) (hε : 0 < ε) (hlarge : 8 / (ε * Real.log 2) ≤ (m : ℝ)) :
    let Q := (2 : ℝ) ^ k
    let ν := min (1 / 2 : ℝ) (ε * (m : ℝ) * Real.log 2 / 16)
    (log2 (32 * Real.log (4 * Q)) + 2 * log2 (1 / ν)) / (m : ℝ) ≤
      9 * log2 (m : ℝ) / (m : ℝ) := by
  intro Q ν
  have hTwo : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := (by norm_num : (0 : ℝ) < 2).trans_le hTwo
  have hLog0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLog1 : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have hArg : 32 * ((m : ℝ) + 2) * Real.log 2 ≤ 64 * (m : ℝ) := by
    calc
      _ ≤ 32 * ((m : ℝ) + 2) * 1 := mul_le_mul_of_nonneg_left hLog1 (by positivity)
      _ ≤ _ := by linarith only [hTwo]
  have hLog : log2 (32 * ((m : ℝ) + 2) * Real.log 2) ≤ log2 (64 * (m : ℝ)) :=
    div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hArg) hLog0.le
  have hEval : log2 (64 * (m : ℝ)) = 6 + log2 (m : ℝ) := by
    rw [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, log2,
      Real.log_mul (by positivity) hm0.ne', Real.log_pow, add_div]
    simp only [Nat.cast_ofNat, mul_div_cancel_right₀ _ hLog0.ne', log2]
  have hLog_m : 1 ≤ log2 (m : ℝ) := by
    unfold log2
    exact (le_div_iff₀ hLog0).mpr (by simpa only [one_mul] using Real.log_le_log (by norm_num) hTwo)
  exact (constDelta_cayley_seed_large_m ((by decide : 1 ≤ 2).trans hm) hkm hε hlarge).trans
    (div_le_div_of_nonneg_right (by linarith only [hLog, hEval, hLog_m]) hm0.le)

/-- In the polynomial-alphabet regime where `m(ε)` satisfies
    `(1 / η) log₂(1 / ε) ≤ m(ε) ≤ (1 / η) log₂(1 / ε) + C_m` and `k(ε) ≤ m(ε)`,
    the Cayley seed-rate overhead above `2 γ(δ, δ_in)` has upper limit at
    most `2 η` as `ε → 0⁺`. -/
theorem constDelta_cayley_seed_polyQ_limsup {η C_m : ℝ} (hη : 0 < η)
    {m k : ℝ → ℕ}
    (hm_lo : ∀ᶠ ε : ℝ in 𝓝[>] 0, (1 / η) * log2 (1 / ε) ≤ (m ε : ℝ))
    (hm_hi : ∀ᶠ ε : ℝ in 𝓝[>] 0, (m ε : ℝ) ≤ (1 / η) * log2 (1 / ε) + C_m)
    (hkm : ∀ᶠ ε : ℝ in 𝓝[>] 0, k ε ≤ m ε) :
    ∀ {τ : ℝ}, 0 < τ →
      ∀ᶠ ε : ℝ in 𝓝[>] 0,
        let Q := (2 : ℝ) ^ (k ε)
        let ν := min (1 / 2 : ℝ) (ε * (m ε : ℝ) * Real.log 2 / 16)
        (log2 (32 * Real.log (4 * Q)) + 2 * log2 (1 / ν)) / (m ε : ℝ) ≤ 2 * η + τ := by
  intro τ hτ
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_top : Tendsto (fun ε : ℝ => log2 (1 / ε)) (𝓝[>] 0) atTop := by
    have h := (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).atTop_div_const hl
    simpa only [Function.comp_def, log2, one_div] using h
  have hm_top : Tendsto (fun ε : ℝ => (m ε : ℝ)) (𝓝[>] 0) atTop := by
    refine tendsto_atTop_mono' _ hm_lo (Tendsto.const_mul_atTop (by positivity) hlog_top)
  -- `log2(1/ε) / m(ε) ≤ η` eventually, and `log2(32 * (m + 2) * ln 2) / m → 0`
  have hlog_m_zero : Tendsto (fun ε : ℝ => Real.log ((m ε : ℝ) + 2) / (m ε : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h1 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (hm_top.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
    have hratio : Tendsto (fun ε : ℝ => ((m ε : ℝ) + 2) / (m ε : ℝ)) (𝓝[>] 0) (𝓝 1) := by
      have hinv := tendsto_inv_atTop_zero.comp hm_top
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul (2 : ℝ))
      simp only [mul_zero, add_zero] at h
      refine h.congr' ?_
      filter_upwards [hm_top.eventually_gt_atTop 0] with ε hme
      simp only [Function.comp_def]
      field_simp [hme.ne']
    have hprod := h1.mul hratio
    simp only [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hm_top.eventually_gt_atTop 0] with ε hme
    simp only [Function.comp_def, id_eq]
    rw [div_mul_div_cancel₀ (show (m ε : ℝ) + 2 ≠ 0 by linarith)]
  have hterm1_zero : Tendsto (fun ε : ℝ => log2 (32 * ((m ε : ℝ) + 2) * Real.log 2) / (m ε : ℝ))
      (𝓝[>] 0) (𝓝 0) := by
    have hconst : Tendsto (fun ε : ℝ => Real.log (32 * Real.log 2) / (m ε : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h := (tendsto_const_nhds (x := Real.log (32 * Real.log 2))).mul (tendsto_inv_atTop_zero.comp hm_top)
      simp only [mul_zero] at h
      exact h.congr fun ε => by simp only [Function.comp_def, div_eq_mul_inv]
    have h := (hconst.add hlog_m_zero).div_const (Real.log 2)
    simp only [add_zero, zero_div] at h
    refine h.congr' ?_
    filter_upwards [hm_top.eventually_gt_atTop 0] with ε hme
    have hlog_eq : Real.log (32 * ((m ε : ℝ) + 2) * Real.log 2) =
        Real.log (32 * Real.log 2) + Real.log ((m ε : ℝ) + 2) := by
      rw [show 32 * ((m ε : ℝ) + 2) * Real.log 2 = (32 * Real.log 2) * ((m ε : ℝ) + 2) by ring,
        Real.log_mul (by positivity) (by linarith)]
    rw [log2, hlog_eq]
    field_simp [hl.ne', hme.ne']
  -- Also `2 * log2 (16 / (m * ln 2)) / m → 0`
  have hconst_inv : Tendsto (fun ε : ℝ => 2 * log2 (16 / Real.log 2) / (m ε : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := 2 * log2 (16 / Real.log 2))).mul (tendsto_inv_atTop_zero.comp hm_top)
    simp only [mul_zero] at h
    exact h.congr fun ε => by simp only [Function.comp_def, div_eq_mul_inv]
  have hlog2_inv : Tendsto (fun ε : ℝ => (2 : ℝ) / (m ε : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_inv_atTop_zero.comp hm_top)
    simp only [mul_zero] at h
    exact h.congr fun ε => by simp only [Function.comp_def, div_eq_mul_inv]
  filter_upwards [
    self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0),
    hm_lo, hm_hi, hkm,
    hm_top.eventually_ge_atTop 1,
    (tendsto_order.1 hterm1_zero).2 (τ / 2) (by positivity),
    (tendsto_order.1 hconst_inv).2 (τ / 2) (by positivity),
    (tendsto_order.1 hlog2_inv).2 (2 * η + τ / 2) (by positivity)
  ] with ε hε0_mem hmlo _ hkme hm1 h1 h2 h3
  have hε0 : 0 < ε := hε0_mem
  intro Q ν
  have hm_pos : (0 : ℝ) < (m ε : ℝ) := by linarith
  have h4Q_le : 4 * Q ≤ (2 : ℝ) ^ (m ε + 2) := by
    dsimp only [Q]
    calc 4 * (2 : ℝ) ^ (k ε) = (2 : ℝ) ^ (k ε + 2) := by rw [pow_add]; norm_num; ring
      _ ≤ (2 : ℝ) ^ (m ε + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h4Q_pos : 0 < 4 * Q := by dsimp [Q]; positivity
  have hlog4Q_pos : 0 < Real.log (4 * Q) := by
    apply Real.log_pos
    have : (1 : ℝ) ≤ Q := by dsimp [Q]; exact one_le_pow₀ (by norm_num)
    linarith
  have hlog4Q : Real.log (4 * Q) ≤ ((m ε : ℝ) + 2) * Real.log 2 := by
    calc Real.log (4 * Q) ≤ Real.log ((2 : ℝ) ^ (m ε + 2)) := Real.log_le_log h4Q_pos h4Q_le
      _ = ((m ε : ℝ) + 2) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
  have hterm1 : log2 (32 * Real.log (4 * Q)) / (m ε : ℝ) ≤ τ / 2 := by
    have hle : log2 (32 * Real.log (4 * Q)) ≤ log2 (32 * ((m ε : ℝ) + 2) * Real.log 2) := by
      rw [log2, log2]
      exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by nlinarith)) hl.le
    exact (div_le_div_of_nonneg_right hle hm_pos.le).trans h1.le
  -- Bound `2 * log2 (1 / ν) / m ≤ 2 * η + τ / 2` by splitting on `ν = 1/2` vs `ν = ε * m * ln 2 / 16`
  have hterm2 : 2 * log2 (1 / ν) / (m ε : ℝ) ≤ 2 * η + τ / 2 := by
    by_cases hcase : (1 / 2 : ℝ) ≤ ε * (m ε : ℝ) * Real.log 2 / 16
    · have hν_eq : ν = 1 / 2 := min_eq_left hcase
      have hlogν : log2 (1 / ν) = 1 := by rw [hν_eq, one_div_one_div, log2, div_self hl.ne']
      rw [hlogν, mul_one]; exact h3.le
    · push Not at hcase
      have hν_eq : ν = ε * (m ε : ℝ) * Real.log 2 / 16 := min_eq_right hcase.le
      have h1ν : 1 / ν = (1 / ε) * (16 / Real.log 2) / (m ε : ℝ) := by
        rw [hν_eq]; field_simp [hε0.ne', hm_pos.ne', hl.ne']
      have hlogν_le : log2 (1 / ν) ≤ log2 (1 / ε) + log2 (16 / Real.log 2) := by
        rw [h1ν, log2, log2, log2,
          Real.log_div (mul_pos (one_div_pos.mpr hε0) (by positivity)).ne' hm_pos.ne',
          Real.log_mul (one_div_pos.mpr hε0).ne' (by positivity)]
        have hlogm_nn : 0 ≤ Real.log (m ε : ℝ) := Real.log_nonneg hm1
        have hsub : Real.log (1 / ε) + Real.log (16 / Real.log 2) - Real.log (m ε : ℝ) ≤
            Real.log (1 / ε) + Real.log (16 / Real.log 2) := by linarith
        rw [← add_div]
        exact div_le_div_of_nonneg_right hsub hl.le
      have hlog_div : log2 (1 / ε) / (m ε : ℝ) ≤ η := by
        rw [div_le_iff₀ hm_pos]
        have := mul_le_mul_of_nonneg_left hmlo hη.le
        have heq : η * ((1 / η) * log2 (1 / ε)) = log2 (1 / ε) := by field_simp [hη.ne']
        linarith
      calc 2 * log2 (1 / ν) / (m ε : ℝ)
          ≤ 2 * (log2 (1 / ε) + log2 (16 / Real.log 2)) / (m ε : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hm_pos.le
        _ = 2 * (log2 (1 / ε) / (m ε : ℝ)) + 2 * log2 (16 / Real.log 2) / (m ε : ℝ) := by ring
        _ ≤ 2 * η + τ / 2 := by linarith
  rw [add_div]
  linarith

end

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``constDelta_cayley_seed_large_m, ``constDelta_cayley_seed_large_m_log_bound,
      ``constDelta_cayley_seed_polyQ_limsup] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
