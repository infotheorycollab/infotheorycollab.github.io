import InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidthSupport.HubRatio
import InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidthSupport.Regime
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Theorem (treewidth threshold), part 2: `R(T_w) → ∞` above `b + 4 log₂ b + ω(1)`. -/

namespace InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth

open Finset Filter Real Asymptotics
open scoped Topology

theorem mul_succ_le_two_pow {w : ℕ} (hw : 5 ≤ w) : w * (w + 1) ≤ 2 ^ w := by
  induction w, hw using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ]; nlinarith

theorem two_mul_tri (w : ℕ) : 2 * (w * (w + 1) / 2) = w * (w + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self w).two_dvd

variable {ε : ℝ}

/-- Polylogarithmic growth is eventually below the clique size: `8 b⁴ ≤ k`. -/
theorem eventually_b4_le_k (hε : 0 < ε) (hε' : ε < 1/2) :
    ∀ᶠ n : ℕ in atTop, 8 * bSeq ε n ^ 4 ≤ (kSeq ε n : ℝ) := by
  have hs : (0:ℝ) < 1/2 - ε := by linarith
  have hc : (0:ℝ) < (log 2) ^ 4 / 16 := by have := log_pos one_lt_two; positivity
  have h := ((isLittleO_log_rpow_rpow_atTop (4:ℝ) hs).bound hc)
  have h' := tendsto_natCast_atTop_atTop.eventually h
  filter_upwards [h', eventually_ge_atTop 1, tendsto_atTop.1 (bSeq_tendsto hε hε') 0]
    with n hn h1 hb0
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast h1
  have hk1 : (1:ℝ) ≤ kSeq ε n := by exact_mod_cast kSeq_pos hε' h1
  have hlog0 : 0 ≤ log n := log_nonneg hnR
  have hl2 := log_pos one_lt_two
  have h4 : (log n) ^ (4:ℝ) = (log n) ^ 4 := by exact_mod_cast rpow_natCast (log n) 4
  rw [h4, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)] at hn
  have hb : bSeq ε n ≤ log n / log 2 := by
    rw [Real.log_div_log]
    unfold bSeq
    apply logb_le_logb_of_le one_lt_two (ratio_pos hε' h1)
    exact div_le_self (by positivity) (by nlinarith)
  have hb4 : bSeq ε n ^ 4 ≤ (log n / log 2) ^ 4 := pow_le_pow_left₀ hb0 hb 4
  have hk := kSeq_ge_half hε' h1
  have : (log n / log 2) ^ 4 ≤ (n:ℝ) ^ (1/2 - ε) / 16 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    calc (log n) ^ 4 ≤ (log 2) ^ 4 / 16 * (n:ℝ) ^ (1/2 - ε) := hn
      _ = _ := by ring
  linarith

/-- **Theorem (treewidth threshold), part 2.** If `W ≥ b + 4 log₂ b + ω` eventually, with
`ω → ∞`, then `R(T_W) → ∞`. -/
theorem tw_upper (hε : 0 < ε) (hε' : ε < 1/2) (W : ℕ → ℕ) (ω : ℕ → ℝ)
    (hω : Tendsto ω atTop atTop)
    (hW : ∀ᶠ n in atTop, bSeq ε n + 4 * logb 2 (bSeq ε n) + ω n ≤ W n) :
    Tendsto (fun n => subspaceRatio (plantedGraphLaw n (kSeq ε n) (kSeq_le hε hε' n))
      (nullGraphLaw n) (twSpan n (W n))) atTop atTop := by
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ → ℝ, ∀ n, L n = logb 2 (bSeq ε n) := ⟨_, fun n => rfl⟩
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : ℕ → ℝ, ∀ n, ψ n = min (ω n) (L n) := ⟨_, fun n => rfl⟩
  obtain ⟨w0, hw0def⟩ : ∃ w0 : ℕ → ℕ, ∀ n, w0 n = min (W n) ⌈bSeq ε n + 5 * L n⌉₊ :=
    ⟨_, fun n => rfl⟩
  obtain ⟨v0, hv0def⟩ : ∃ v0 : ℕ → ℕ, ∀ n, v0 n = w0 n * (w0 n + 1) / 2 := ⟨_, fun n => rfl⟩
  have hb := bSeq_tendsto hε hε'
  have hL : Tendsto L atTop atTop := by
    have : L = fun n => logb 2 (bSeq ε n) := funext hLdef
    rw [this]; exact (tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp hb
  have hψ : Tendsto ψ atTop atTop := tendsto_atTop.2 fun M =>
    ((tendsto_atTop.1 hω M).and (tendsto_atTop.1 hL M)).mono fun n h => by
      rw [hψdef]; exact le_min h.1 h.2
  have h2ψ : Tendsto (fun n => (2:ℝ) ^ (ψ n) / 64) atTop atTop := by
    have h := tendsto_exp_atTop.comp (hψ.const_mul_atTop (log_pos one_lt_two))
    have h' : Tendsto (fun n => (2:ℝ) ^ (ψ n)) atTop atTop :=
      h.congr fun n => by simp only [Function.comp_apply]; rw [rpow_def_of_pos two_pos]
    exact h'.atTop_div_const (by norm_num)
  -- `L = o(b)`: eventually `5 L + 2 ≤ b`
  have hsmall : ∀ᶠ n in atTop, 5 * L n + 2 ≤ bSeq ε n := by
    have hc : (0:ℝ) < log 2 / 10 := by have := log_pos one_lt_two; positivity
    have h := hb.eventually (isLittleO_log_id_atTop.bound hc)
    filter_upwards [h, tendsto_atTop.1 hb 4] with n hn hb4
    have hl2 := log_pos one_lt_two
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id,
      abs_of_nonneg (show (0:ℝ) ≤ bSeq ε n by linarith)] at hn
    have hLn : L n = log (bSeq ε n) / log 2 := by rw [hLdef, Real.log_div_log]
    have hle := le_abs_self (log (bSeq ε n))
    have : L n ≤ bSeq ε n / 10 := by
      rw [hLn, div_le_iff₀ hl2]
      nlinarith
    linarith
  have hb5 : ∀ᶠ n in atTop, 5 ≤ bSeq ε n := tendsto_atTop.1 hb 5
  have hψ4 : ∀ᶠ n in atTop, 4 ≤ ψ n := tendsto_atTop.1 hψ 4
  have hlo : ∀ᶠ n in atTop, bSeq ε n + 4 * L n + ψ n ≤ w0 n := by
    filter_upwards [hW, hb5] with n hWn hb1
    have h1 : ψ n ≤ ω n := by rw [hψdef]; exact min_le_left _ _
    have h2 : ψ n ≤ L n := by rw [hψdef]; exact min_le_right _ _
    have h3 := Nat.le_ceil (bSeq ε n + 5 * L n)
    rw [hw0def, Nat.cast_min]
    rw [← hLdef] at hWn
    exact le_min (by linarith) (by linarith)
  have hhi : ∀ᶠ n in atTop, (w0 n : ℝ) + 1 ≤ 2 * bSeq ε n := by
    filter_upwards [hb5, hsmall] with n hb1 hs
    have hL0 : 0 ≤ L n := by rw [hLdef]; exact logb_nonneg one_lt_two (by linarith)
    have h1 : (w0 n : ℝ) ≤ ⌈bSeq ε n + 5 * L n⌉₊ := by
      rw [hw0def]; exact_mod_cast min_le_right _ _
    have h2 := Nat.ceil_lt_add_one (show 0 ≤ bSeq ε n + 5 * L n by linarith)
    linarith
  have hfin : ∀ᶠ n in atTop, (2:ℝ) ^ (ψ n) / 64 ≤
      subspaceRatio (plantedGraphLaw n (kSeq ε n) (kSeq_le hε hε' n)) (nullGraphLaw n)
        (twSpan n (W n)) := by
    filter_upwards [hlo, hhi, hb5, hψ4, eventually_ge_atTop 1, eventually_b4_le_k hε hε']
      with n hlo hhi hb1 hψ4 hn hk4
    have hL0 : 0 ≤ L n := by rw [hLdef]; exact logb_nonneg one_lt_two (by linarith)
    have hw5 : 5 ≤ w0 n := by
      have : (5:ℝ) ≤ w0 n := by linarith
      exact_mod_cast this
    have hw1 : 1 ≤ w0 n := by omega
    have hv : 2 * v0 n = w0 n * (w0 n + 1) := by rw [hv0def]; exact two_mul_tri _
    have hk1 := kSeq_pos hε' hn
    have hkn := kSeq_le hε hε' n
    -- `v0 ≤ 2 b²`
    have hvR : (2:ℝ) * v0 n = w0 n * (w0 n + 1) := by exact_mod_cast hv
    have h0 : (0:ℝ) ≤ w0 n := by positivity
    have hsq : ((w0 n : ℝ) + 1) ^ 2 ≤ (2 * bSeq ε n) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hhi 2
    have hv0b : (v0 n : ℝ) ≤ 2 * bSeq ε n ^ 2 := by nlinarith
    have hv0nn : (0:ℝ) ≤ v0 n := by positivity
    have hv02 : (v0 n : ℝ) ^ 2 ≤ 4 * bSeq ε n ^ 4 := by
      have := pow_le_pow_left₀ hv0nn hv0b 2
      nlinarith
    -- `2^{4L} = b⁴`
    have h4L : (2:ℝ) ^ (4 * L n) = bSeq ε n ^ 4 := by
      rw [mul_comm, rpow_mul (by norm_num), hLdef n,
        rpow_logb (by norm_num) (by norm_num) (by linarith)]
      exact_mod_cast rpow_natCast (bSeq ε n) 4
    -- the parameter `Y = (k²/n) 2^{w0-1}`
    have h2b := two_rpow_bSeq hε' hn
    have hk0 : (0:ℝ) < kSeq ε n := by exact_mod_cast hk1
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have hpow : (2:ℝ) ^ (w0 n - 1) = (2:ℝ) ^ ((w0 n : ℝ) - 1) := by
      rw [← rpow_natCast, Nat.cast_sub hw1]; norm_num
    have hY : ((kSeq ε n : ℝ) ^ 2 / n) * 2 ^ (w0 n - 1) =
        (2:ℝ) ^ ((w0 n : ℝ) - 1 - bSeq ε n) := by
      rw [rpow_sub two_pos, h2b, hpow]; field_simp
    have hYpos : (0:ℝ) < 2 ^ ((w0 n : ℝ) - 1 - bSeq ε n) := by positivity
    have hsplit : (2:ℝ) ^ (-ψ n) * 2 ^ ((w0 n : ℝ) - 1 - bSeq ε n) * 2 =
        2 ^ ((w0 n : ℝ) - bSeq ε n - ψ n) := by
      rw [← rpow_add two_pos, ← rpow_add_one two_ne_zero]; congr 1; ring
    have hexp : (2:ℝ) ^ (4 * L n) ≤ 2 ^ ((w0 n : ℝ) - bSeq ε n - ψ n) :=
      rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hψpos : (0:ℝ) < 2 ^ (-ψ n) := by positivity
    -- `x ≤ 8 · 2^{-ψ}`
    have hxY : (v0 n : ℝ) ^ 2 ≤ 8 * (2:ℝ) ^ (-ψ n) * 2 ^ ((w0 n : ℝ) - 1 - bSeq ε n) := by
      have : 8 * (2:ℝ) ^ (-ψ n) * 2 ^ ((w0 n : ℝ) - 1 - bSeq ε n) =
          4 * 2 ^ ((w0 n : ℝ) - bSeq ε n - ψ n) := by rw [← hsplit]; ring
      rw [this]; linarith
    have hx : (v0 n : ℝ) ^ 2 / (((kSeq ε n : ℝ) ^ 2 / n) * 2 ^ (w0 n - 1)) ≤
        8 * (2:ℝ) ^ (-ψ n) := by
      rw [hY, div_le_iff₀ hYpos]; exact hxY
    have hψhalf : (2:ℝ) ^ (-ψ n) ≤ 1 / 16 := by
      calc (2:ℝ) ^ (-ψ n) ≤ 2 ^ (-4:ℝ) :=
            rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 / 16 := by rw [rpow_neg (by norm_num)]; norm_num
    have hy : 2 * (v0 n : ℝ) ^ 2 ≤ (kSeq ε n : ℝ) ^ 2 / n * 2 ^ (w0 n - 1) := by
      rw [hY]
      have : 8 * (2:ℝ) ^ (-ψ n) * 2 ^ ((w0 n : ℝ) - 1 - bSeq ε n) ≤
          1 / 2 * 2 ^ ((w0 n : ℝ) - 1 - bSeq ε n) := by
        apply mul_le_mul_of_nonneg_right _ hYpos.le; linarith
      linarith
    have hvk : 2 * v0 n ^ 2 ≤ kSeq ε n := by
      have : (2:ℝ) * (v0 n : ℝ) ^ 2 ≤ kSeq ε n := by linarith
      exact_mod_cast this
    have hw2 : 2 ≤ w0 n := by omega
    obtain ⟨hnc, hratio⟩ := hub_ratio_finite (n := n) hkn hk1 hw2 hv
      (mul_succ_le_two_pow hw5) hvk hy
    have hW0 : w0 n ≤ W n := by rw [hw0def]; exact min_le_left _ _
    have hmem : hubStat n (v0 n) (w0 n) ∈ twSpan n (W n) := hubStat_mem hW0
    refine le_trans ?_ (hratio.trans (momentRatio_le_subspaceRatio _ hmem hnc))
    have hv1 : 1 ≤ v0 n := by
      have : 2 ≤ 2 * v0 n := by rw [hv]; nlinarith
      omega
    have hv1R : (1:ℝ) ≤ v0 n := by exact_mod_cast hv1
    have hxpos : 0 < (v0 n : ℝ) ^ 2 / (((kSeq ε n : ℝ) ^ 2 / n) * 2 ^ (w0 n - 1)) := by
      positivity
    have hneg : (2:ℝ) ^ (-ψ n) = ((2:ℝ) ^ ψ n)⁻¹ := rpow_neg (by norm_num) _
    have h2pos : (0:ℝ) < 2 ^ ψ n := by positivity
    rw [hneg] at hx
    rw [div_le_div_iff₀ (by norm_num) (by positivity), one_mul]
    calc (2:ℝ) ^ ψ n * (8 * ((v0 n : ℝ) ^ 2 / (((kSeq ε n : ℝ) ^ 2 / n) * 2 ^ (w0 n - 1))))
        ≤ (2:ℝ) ^ ψ n * (8 * (8 * ((2:ℝ) ^ ψ n)⁻¹)) := by gcongr
      _ = 64 := by field_simp; ring
  exact tendsto_atTop_mono' atTop hfin h2ψ

end InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth
