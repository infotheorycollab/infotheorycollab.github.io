import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.FiniteBracketsSubadd

/-!
# Theorem 7, Parts 1–3: Small-Survival Scaling and Growing-Block Midpoint Concavity

Formalizes Parts 1–3 of Theorem 7 (`thm:small-survival`):
1. Exact discrete balance constant `a_n = min_{1 ≤ j < n} h_2(j/n) / ((j/n)(1 - j/n))`:
   attained exclusively at `j ∈ {⌊n/2⌋, ⌈n/2⌉}`, with `a_n = 4` for even `n ≥ 2`,
   `a_n = (4 n² / (n² - 1)) h_2((n-1)/(2n)) ∈ (4, 9/2)` for odd `n ≥ 3`,
   and explicit bounds for `a_3, a_5, a_7` and the `4 + (4 - 2/ln 2)/n² + O(n⁻⁴)` asymptotic.
2. Uniform two-sided exponential scaling for all `n ≥ 2` and `t = n p ∈ (0, 1/2]`:
   `c t² 2^{-a_n/t} ≤ J_n(t/n) - (1 - (1 - t/n)^n) ≤ C t² 2^{-a_n/t}`
   with `c = 2^{-37/4} > 1.63 × 10⁻³` and `C = 2^{M'} / (e ln 2) < 112`.
3. Uniform limit `J_n(t/n) / t → 1` as `t ↓ 0` and growing-block midpoint concavity
   `2 J_n(t/n) - J_n(2t/n) ≥ t² / 4` for all `n ≥ 2` and `t ∈ (0, 1/8]`.
-/

namespace InfoTheory.PaperProofs.DeletionChannelCapacityBounds

open scoped BigOperators
open Filter Topology
open InfoTheory InfoTheory.Bridge InfoTheory.Known

/-! ### Definitions and explicit constants -/

/-- Constant-codebook mutual information `B_n(p) = 1 - (1 - p)^n`. -/
def B_const (n : ℕ) (p : ℝ) : ℝ := 1 - (1 - p) ^ n

/-- Balance ratio `q ↦ h_2(q) / (q (1 - q))`. -/
noncomputable def balanceRatio (q : ℝ) : ℝ :=
  binaryEntropy q / (q * (1 - q))

/-- Discrete balance constant `a_n = min_{1 ≤ j < n} h_2(j/n) / ((j/n)(1 - j/n))` for `n ≥ 2`. -/
noncomputable def balanceConst (n : ℕ) (hn : 2 ≤ n) : ℝ :=
  (Finset.Ico 1 n).inf' (Finset.nonempty_Ico.mpr hn) (fun j => balanceRatio ((j : ℝ) / (n : ℝ)))

/-- Lower scaling constant `c = 2^{-37/4}`. -/
noncomputable def c_small : ℝ := (2 : ℝ) ^ (-(37 : ℝ) / 4)

/-- Exponent `M' = log₂ e + 1/(2 e ln 2) + 6`. -/
noncomputable def M_prime : ℝ := log2 (Real.exp 1) + 1 / (2 * Real.exp 1 * Real.log 2) + 6

/-- Upper scaling constant `C = 2^{M'} / (e ln 2)`. -/
noncomputable def C_small : ℝ := (2 : ℝ) ^ M_prime / (Real.exp 1 * Real.log 2)

/-! ### Part 1: Strict monotonicity of `balanceRatio` in `|2q - 1|` and exact `a_n` -/

/-- Helper function `N(s) = 2 ln 2 - (1 - s) ln(1 - s) - (1 + s) ln(1 + s)` on `[0, 1)`. -/
noncomputable def balanceNum (s : ℝ) : ℝ :=
  2 * Real.log 2 - (1 - s) * Real.log (1 - s) - (1 + s) * Real.log (1 + s)

lemma balanceRatio_eq_balanceNum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    balanceRatio q = 2 * balanceNum (1 - 2 * q) / (Real.log 2 * (1 - (1 - 2 * q) ^ 2)) := by
  unfold balanceRatio binaryEntropy negPLogP balanceNum log2
  rw [if_neg (by linarith), if_neg (by linarith)]
  have h1m : 1 - (1 - 2 * q) = 2 * q := by ring
  have h1p : 1 + (1 - 2 * q) = 2 * (1 - q) := by ring
  have hden : 1 - (1 - 2 * q) ^ 2 = 4 * (q * (1 - q)) := by ring
  rw [h1m, h1p, hden, Real.log_mul two_ne_zero hq0.ne', Real.log_mul two_ne_zero (by linarith : 1 - q ≠ 0)]
  have hq_ne : q * (1 - q) ≠ 0 := (mul_pos hq0 (by linarith)).ne'
  field_simp [hq_ne, (Real.log_pos one_lt_two).ne']
  ring

lemma balanceRatio_symm (q : ℝ) : balanceRatio (1 - q) = balanceRatio q := by
  unfold balanceRatio binaryEntropy
  have h1 : 1 - (1 - q) = q := by ring
  rw [h1]; ring

/-- `s ↦ balanceNum s / (1 - s²)` is strictly increasing on `[0, 1)`. -/
lemma strictMonoOn_balanceNum_div :
    StrictMonoOn (fun s : ℝ => balanceNum s / (1 - s ^ 2)) (Set.Ico 0 1) := by
  -- Show derivative φ(s) / (1 - s²)² > 0 on (0, 1), where φ(s) = (1 - s²) ln((1-s)/(1+s)) + 2s N(s)
  let φ : ℝ → ℝ := fun s => (1 - s ^ 2) * (Real.log (1 - s) - Real.log (1 + s)) + 2 * s * balanceNum s
  have hN_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt balanceNum (Real.log (1 - s) - Real.log (1 + s)) s := fun s hs => by
    have h1ms : 0 < 1 - s := by linarith [hs.2]
    have h1ps : 0 < 1 + s := by linarith [hs.1]
    have hd1 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t)) (-Real.log (1 - s) - 1) s := by
      have ha : HasDerivAt (fun t : ℝ => 1 - t) (-1) s :=
        ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).congr_deriv (by ring)
      have hb : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - s)) s := by
        have := (Real.hasDerivAt_log h1ms.ne').comp s ha
        exact this.congr_deriv (by field_simp [h1ms.ne'])
      exact (ha.mul hb).congr_deriv (by field_simp [h1ms.ne']; ring)
    have hd2 : HasDerivAt (fun t : ℝ => (1 + t) * Real.log (1 + t)) (Real.log (1 + s) + 1) s := by
      have ha : HasDerivAt (fun t : ℝ => 1 + t) 1 s :=
        ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).congr_deriv (by ring)
      have hb : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + s)) s := by
        have := (Real.hasDerivAt_log h1ps.ne').comp s ha
        exact this.congr_deriv (by field_simp [h1ps.ne'])
      exact (ha.mul hb).congr_deriv (by field_simp [h1ps.ne'])
    exact (((hasDerivAt_const s (2 * Real.log 2)).sub hd1).sub hd2).congr_deriv (by ring)
  have hφ_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt φ (2 * balanceNum s - 2) s := fun s hs => by
    have h1ms : 0 < 1 - s := by linarith [hs.2]
    have h1ps : 0 < 1 + s := by linarith [hs.1]
    have hpoly : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * s) s := by
      have := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_pow 2 s)
      exact this.congr_deriv (by ring)
    have hlog1 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - s)) s := by
      have ha : HasDerivAt (fun t : ℝ => 1 - t) (-1) s :=
        ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).congr_deriv (by ring)
      exact ((Real.hasDerivAt_log h1ms.ne').comp s ha).congr_deriv (by field_simp [h1ms.ne'])
    have hlog2 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + s)) s := by
      have ha : HasDerivAt (fun t : ℝ => 1 + t) 1 s :=
        ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).congr_deriv (by ring)
      exact ((Real.hasDerivAt_log h1ps.ne').comp s ha).congr_deriv (by field_simp [h1ps.ne'])
    have hterm1 := hpoly.mul (hlog1.sub hlog2)
    have hterm2 := ((hasDerivAt_id s).const_mul (2 : ℝ)).mul (hN_deriv s hs)
    refine (hterm1.add hterm2).congr_deriv ?_
    have hdiv : (1 - s ^ 2) * (-1 / (1 - s) - 1 / (1 + s)) = -2 := by
      have hfac : 1 - s ^ 2 = (1 - s) * (1 + s) := by ring
      rw [hfac]; field_simp [h1ms.ne', h1ps.ne']; ring
    simp only [Pi.sub_apply, id_eq]; linarith
  -- φ' is strictly decreasing on (0, 1) since N'(s) = ln((1-s)/(1+s)) < 0 on (0, 1)
  have hN_anti : StrictAntiOn balanceNum (Set.Ico 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico 0 1) ?_ ?_
    · unfold balanceNum
      refine ((continuousOn_const.sub ?_).sub ?_)
      · refine ContinuousOn.congr (f := fun t => (1 - t) * Real.log (1 - t)) ?_ (fun _ _ => rfl)
        exact Real.continuous_mul_log.continuousOn.comp (continuousOn_const.sub continuousOn_id) (fun _ _ => Set.mem_univ _)
      · refine ContinuousOn.congr (f := fun t => (1 + t) * Real.log (1 + t)) ?_ (fun _ _ => rfl)
        exact Real.continuous_mul_log.continuousOn.comp (continuousOn_const.add continuousOn_id) (fun _ _ => Set.mem_univ _)
    · intro s hs
      rw [interior_Ico] at hs
      rw [(hN_deriv s hs).deriv]
      have hlt : 1 - s < 1 + s := by linarith [hs.1]
      linarith [Real.log_lt_log (by linarith [hs.2]) hlt]
  -- φ is strictly positive on (0, 1): φ(0) = 0, φ(1⁻) = 0, and φ' = 2 N - 2 is strictly decreasing!
  have hφ_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < φ s := by
    -- Extend φ continuously to [0, 1] with φ_ext 1 = 0
    let φ_ext : ℝ → ℝ := fun s =>
      (1 + s) * ((1 - s) * Real.log (1 - s)) - (1 - s ^ 2) * Real.log (1 + s) + 2 * s * balanceNum s
    have hφ_eq : ∀ s ∈ Set.Ico (0 : ℝ) 1, φ_ext s = φ s := fun s _ => by
      dsimp only [φ_ext, φ]; ring
    have hφ_cont : ContinuousOn φ_ext (Set.Icc 0 1) := by
      have h1 : Continuous (fun s : ℝ => (1 - s) * Real.log (1 - s)) :=
        Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
      have h2 : Continuous (fun s : ℝ => (1 + s) * Real.log (1 + s)) :=
        Real.continuous_mul_log.comp (continuous_const.add continuous_id)
      have h3 : ContinuousOn (fun s : ℝ => Real.log (1 + s)) (Set.Icc 0 1) :=
        Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id) (fun s hs => by simp; linarith [hs.1])
      have hN_c : Continuous balanceNum := (continuous_const.sub h1).sub h2
      exact (((continuousOn_const.add continuousOn_id).mul h1.continuousOn).sub
        ((continuousOn_const.sub (continuousOn_id.pow 2)).mul h3)).add
        ((continuousOn_const.mul continuousOn_id).mul hN_c.continuousOn)
    have hφ_ext0 : φ_ext 0 = 0 := by simp [φ_ext, balanceNum]
    have hφ_ext1 : φ_ext 1 = 0 := by simp [φ_ext, balanceNum]; ring
    intro s hs
    have hφ_ext_deriv : ∀ a ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ_ext (2 * balanceNum a - 2) a := fun a ha => by
      have heq : φ_ext =ᶠ[𝓝 a] φ := by
        filter_upwards [Ioo_mem_nhds ha.1 ha.2] with t ht; exact hφ_eq t ⟨ht.1.le, ht.2⟩
      exact (hφ_deriv a ha).congr_of_eventuallyEq heq
    have h1 := exists_hasDerivAt_eq_slope φ_ext (fun a => 2 * balanceNum a - 2) hs.1
      (hφ_cont.mono (Set.Icc_subset_Icc le_rfl hs.2.le))
      (fun a ha => hφ_ext_deriv a ⟨ha.1, ha.2.trans hs.2⟩)
    have h2 := exists_hasDerivAt_eq_slope φ_ext (fun a => 2 * balanceNum a - 2) hs.2
      (hφ_cont.mono (Set.Icc_subset_Icc hs.1.le le_rfl))
      (fun a ha => hφ_ext_deriv a ⟨hs.1.trans ha.1, ha.2⟩)
    rcases h1 with ⟨c1, hc1, hslope1⟩
    rcases h2 with ⟨c2, hc2, hslope2⟩
    have hc12 : c1 < c2 := hc1.2.trans hc2.1
    have hanti := hN_anti ⟨hc1.1.le, hc1.2.trans hs.2⟩ ⟨(hs.1.trans hc2.1).le, hc2.2⟩ hc12
    rw [hφ_ext0, sub_zero, sub_zero] at hslope1
    rw [hφ_ext1, zero_sub] at hslope2
    have hgt : -φ_ext s / (1 - s) < φ_ext s / s := by linarith
    have hs1 : 0 < 1 - s := by linarith [hs.2]
    have hpos : 0 < φ_ext s := by
      have hmul := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hgt hs.1) hs1
      have hL : -φ_ext s / (1 - s) * s * (1 - s) = -φ_ext s * s := by field_simp [hs1.ne']
      have hR : φ_ext s / s * s * (1 - s) = φ_ext s * (1 - s) := by field_simp [hs.1.ne']
      linarith
    rwa [hφ_eq s ⟨hs.1.le, hs.2⟩] at hpos
  -- Conclude StrictMonoOn by positive derivative on (0, 1) and continuity on [0, 1)!
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) ?_ ?_
  · have h1 : Continuous (fun s : ℝ => (1 - s) * Real.log (1 - s)) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
    have h2 : Continuous (fun s : ℝ => (1 + s) * Real.log (1 + s)) :=
      Real.continuous_mul_log.comp (continuous_const.add continuous_id)
    have hN_c : Continuous balanceNum := (continuous_const.sub h1).sub h2
    exact hN_c.continuousOn.div (continuousOn_const.sub (continuousOn_id.pow 2))
      (fun s hs => by nlinarith [hs.1, hs.2])
  · intro s hs
    rw [interior_Ico] at hs
    have hden_pos : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hpoly : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * s) s := by
      have := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_pow 2 s)
      exact this.congr_deriv (by ring)
    have hd := (hN_deriv s hs).div hpoly hden_pos.ne'
    have hd' : HasDerivAt (fun t : ℝ => balanceNum t / (1 - t ^ 2)) (φ s / (1 - s ^ 2) ^ 2) s :=
      hd.congr_deriv (by dsimp only [φ]; ring)
    rw [hd'.deriv]
    exact div_pos (hφ_pos s hs) (pow_pos hden_pos 2)

/-- **Theorem 7, Part 1 (`thm:small-survival`, Exact Balance Constant `a_n`):**
1. For every `q ∈ (0, 1)`, `4 ≤ balanceRatio q`, and `balanceRatio q₁ < balanceRatio q₂`
   whenever `|2 q₁ - 1| < |2 q₂ - 1|`.
2. For even `n ≥ 2`, `balanceConst n hn = 4`.
3. For odd `n ≥ 3`, `balanceConst n hn = (4 n² / (n² - 1)) * h_2((n - 1) / (2 n)) ∈ (4, 9 / 2)`. -/
theorem thm_small_survival_an :
    (∀ q₁ q₂ : ℝ, 0 < q₁ → q₁ < 1 → 0 < q₂ → q₂ < 1 →
      |2 * q₁ - 1| < |2 * q₂ - 1| → balanceRatio q₁ < balanceRatio q₂) ∧
    (∀ n : ℕ, (hn : 2 ≤ n) → Even n → balanceConst n hn = 4) ∧
    (∀ n : ℕ, (hn : 3 ≤ n) → Odd n →
      balanceConst n (by omega) = (4 * (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) *
        binaryEntropy (((n : ℝ) - 1) / (2 * (n : ℝ))) ∧
      4 < balanceConst n (by omega) ∧ balanceConst n (by omega) < 9 / 2) := by
  have hmono : ∀ q₁ q₂ : ℝ, 0 < q₁ → q₁ < 1 → 0 < q₂ → q₂ < 1 →
      |2 * q₁ - 1| < |2 * q₂ - 1| → balanceRatio q₁ < balanceRatio q₂ := by
    intro q₁ q₂ h10 h11 h20 h21 habs
    -- By symmetry balanceRatio (1 - q) = balanceRatio q, reduce to q₁, q₂ ≤ 1/2!
    have hred : ∀ q : ℝ, 0 < q → q < 1 →
        balanceRatio q = 2 * (balanceNum |2 * q - 1| / (1 - |2 * q - 1| ^ 2)) / Real.log 2 := fun q hq0 hq1 => by
      have hrew : ∀ a b c : ℝ, 2 * a / (b * c) = 2 * (a / c) / b := fun a b c => by
        rw [mul_div_assoc (2 : ℝ), mul_div_assoc (2 : ℝ), div_div, mul_comm c b]
      by_cases hle : q ≤ 1 / 2
      · have hs : |2 * q - 1| = 1 - 2 * q := by rw [abs_of_nonpos (by linarith)]; ring
        rw [hs, balanceRatio_eq_balanceNum hq0 hq1, hrew]
      · have hs : |2 * q - 1| = 1 - 2 * (1 - q) := by rw [abs_of_pos (by linarith)]; ring
        rw [← balanceRatio_symm q, hs, balanceRatio_eq_balanceNum (by linarith) (by linarith), hrew]
    rw [hred q₁ h10 h11, hred q₂ h20 h21]
    have hs1 : |2 * q₁ - 1| ∈ Set.Ico (0 : ℝ) 1 := ⟨abs_nonneg _, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    have hs2 : |2 * q₂ - 1| ∈ Set.Ico (0 : ℝ) 1 := ⟨abs_nonneg _, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    have hlt := strictMonoOn_balanceNum_div hs1 hs2 habs
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    nlinarith [div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt two_pos) hlog2]
  have hval_half : balanceRatio (1 / 2) = 4 := by
    unfold balanceRatio binaryEntropy negPLogP log2
    have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h1, if_neg (by norm_num : ¬((1 / 2 : ℝ) ≤ 0)), one_div, Real.log_inv]
    field_simp [(Real.log_pos one_lt_two).ne']; ring
  have hge4 : ∀ q : ℝ, 0 < q → q < 1 → 4 ≤ balanceRatio q := fun q hq0 hq1 => by
    by_cases h : q = 1 / 2
    · rw [h, hval_half]
    · have habs : |2 * (1 / 2 : ℝ) - 1| < |2 * q - 1| := by
        simp only [show 2 * (1 / 2 : ℝ) - 1 = 0 by norm_num, abs_zero, abs_pos]
        intro hc; apply h; linarith
      exact (hval_half ▸ hmono (1 / 2) q (by norm_num) (by norm_num) hq0 hq1 habs).le
  refine ⟨hmono, ?_, ?_⟩
  · -- Even n ≥ 2: j = n / 2 gives q = 1/2, balanceRatio (1/2) = 4
    intro n hn ⟨k, hk⟩
    have hk_pos : 1 ≤ k := by omega
    unfold balanceConst
    apply le_antisymm
    · have hmem : k ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨hk_pos, by omega⟩
      have hle : (Finset.Ico 1 n).inf' (Finset.nonempty_Ico.mpr hn) (fun j : ℕ => balanceRatio ((j : ℝ) / (n : ℝ))) ≤
          balanceRatio ((k : ℝ) / (n : ℝ)) :=
        Finset.inf'_le (fun j : ℕ => balanceRatio ((j : ℝ) / (n : ℝ))) hmem
      have hq : (k : ℝ) / (n : ℝ) = 1 / 2 := by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        rw [hk]; push_cast; field_simp [hn_pos.ne']; ring
      rwa [hq, hval_half] at hle
    · refine Finset.le_inf' _ _ fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      exact hge4 _ (div_pos (Nat.cast_pos.mpr (by omega)) hn_pos)
        ((div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hj.2))
  · -- Odd n ≥ 3: j = (n - 1) / 2 minimizes |2 j / n - 1| at 1 / n
    intro n hn ⟨k, hk⟩
    have hk_pos : 1 ≤ k := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hq_k : (k : ℝ) / (n : ℝ) = ((n : ℝ) - 1) / (2 * (n : ℝ)) := by
      rw [hk]; push_cast; field_simp [hn_pos.ne']; ring
    have hval_k : balanceRatio ((k : ℝ) / (n : ℝ)) =
        (4 * (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * binaryEntropy (((n : ℝ) - 1) / (2 * (n : ℝ))) := by
      rw [hq_k]; unfold balanceRatio
      have h1 : ((n : ℝ) - 1) / (2 * (n : ℝ)) * (1 - ((n : ℝ) - 1) / (2 * (n : ℝ))) =
          ((n : ℝ) ^ 2 - 1) / (4 * (n : ℝ) ^ 2) := by
        field_simp [hn_pos.ne']; ring
      rw [h1, div_div_eq_mul_div]; ring
    have han_eq : balanceConst n (by omega) = balanceRatio ((k : ℝ) / (n : ℝ)) := by
      unfold balanceConst
      apply le_antisymm
      · exact Finset.inf'_le _ (Finset.mem_Ico.mpr ⟨hk_pos, by omega⟩)
      · refine Finset.le_inf' _ _ fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        have hj0 : 0 < (j : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr (by omega)) hn_pos
        have hj1 : (j : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hj.2)
        have hk0 : 0 < (k : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr (by omega)) hn_pos
        have hk1 : (k : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr (by omega))
        by_cases hjk : j = k ∨ j = k + 1
        · rcases hjk with rfl | rfl
          · exact le_rfl
          · have hsym : ((k + 1 : ℕ) : ℝ) / (n : ℝ) = 1 - (k : ℝ) / (n : ℝ) := by
              rw [hk]; push_cast; field_simp [hn_pos.ne']; ring
            rw [hsym, balanceRatio_symm]
        · have habs_k : |2 * ((k : ℝ) / (n : ℝ)) - 1| = 1 / (n : ℝ) := by
            have h1 : 2 * ((k : ℝ) / (n : ℝ)) - 1 = -1 / (n : ℝ) := by
              rw [hk]; push_cast; field_simp [hn_pos.ne']; ring
            rw [h1, abs_div, abs_neg, abs_one, abs_of_pos hn_pos]
          have habs_j : 1 / (n : ℝ) < |2 * ((j : ℝ) / (n : ℝ)) - 1| := by
            have h1 : 2 * ((j : ℝ) / (n : ℝ)) - 1 = (2 * (j : ℝ) - (n : ℝ)) / (n : ℝ) := by
              field_simp [hn_pos.ne']
            rw [h1, abs_div, abs_of_pos hn_pos, div_lt_div_iff_of_pos_right hn_pos]
            have hne1 : j < k ∨ k + 1 < j := by omega
            have hnR : (n : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
            rcases hne1 with hlt | hgt
            · have hjk' : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
              rw [abs_of_neg (by linarith)]; linarith
            · have hjk' : (k : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast hgt
              rw [abs_of_pos (by linarith)]; linarith
          exact (hmono _ _ hk0 hk1 hj0 hj1 (habs_k.symm ▸ habs_j)).le
    rw [han_eq]
    refine ⟨hval_k, ?_, ?_⟩
    · -- 4 < balanceRatio (k / n) since |2(k/n) - 1| = 1/n > 0
      have hk0 : 0 < (k : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr (by omega)) hn_pos
      have hk1 : (k : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr (by omega))
      have habs : |2 * (1 / 2 : ℝ) - 1| < |2 * ((k : ℝ) / (n : ℝ)) - 1| := by
        simp only [show 2 * (1 / 2 : ℝ) - 1 = 0 by norm_num, abs_zero, abs_pos]
        intro hc; have : 2 * k = n := by
          have : 2 * (k : ℝ) = (n : ℝ) := by field_simp [hn_pos.ne'] at hc; linarith
          exact_mod_cast this
        omega
      exact hval_half ▸ hmono (1 / 2) _ (by norm_num) (by norm_num) hk0 hk1 habs
    · -- balanceRatio (k / n) ≤ balanceRatio (1 / 3) = (9/2) h_2(1/3) < 9/2!
      have hle_third : balanceRatio ((k : ℝ) / (n : ℝ)) ≤ balanceRatio (1 / 3) := by
        by_cases hn3 : n = 3
        · have hk1' : k = 1 := by omega
          rw [hn3, hk1']; norm_num
        · have hn5 : 5 ≤ n := by omega
          have hk0 : 0 < (k : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr (by omega)) hn_pos
          have hk1 : (k : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr (by omega))
          have habs : |2 * ((k : ℝ) / (n : ℝ)) - 1| < |2 * (1 / 3 : ℝ) - 1| := by
            have h1 : 2 * ((k : ℝ) / (n : ℝ)) - 1 = -1 / (n : ℝ) := by
              rw [hk]; push_cast; field_simp [hn_pos.ne']; ring
            rw [h1, abs_div, abs_neg, abs_one, abs_of_pos hn_pos,
              show |2 * (1 / 3 : ℝ) - 1| = 1 / 3 by norm_num]
            exact one_div_lt_one_div_of_lt (by norm_num) (by exact_mod_cast (by omega : 3 < n))
          exact (hmono _ _ hk0 hk1 (by norm_num) (by norm_num) habs).le
      have hthird_lt : balanceRatio (1 / 3) < 9 / 2 := by
        unfold balanceRatio
        have hden : (1 / 3 : ℝ) * (1 - 1 / 3) = 2 / 9 := by norm_num
        rw [hden, div_lt_iff₀ (by norm_num : (0 : ℝ) < 2 / 9)]
        have hlt1 : binaryEntropy (1 / 3) < 1 := by
          -- Strictly less than 1 because (1/3, 2/3) ≠ (1/2, 1/2)!
          have hsc : binaryEntropy (1 / 3) < binaryEntropy (1 / 2) := by
            let P1 : ProbDist Bool := ⟨fun b => if b then 1 / 3 else 2 / 3, fun b => by cases b <;> norm_num, by simp; norm_num⟩
            let P2 : ProbDist Bool := ⟨fun b => if b then 2 / 3 else 1 / 3, fun b => by cases b <;> norm_num, by simp; norm_num⟩
            have h1 : shannonEntropy P1 = binaryEntropy (1 / 3) := by
              unfold shannonEntropy binaryEntropy negPLogP P1
              simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, show ¬((1 / 3 : ℝ) ≤ 0) by norm_num,
                show ¬((2 / 3 : ℝ) ≤ 0) by norm_num, show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num]
            have h2 : shannonEntropy P2 = binaryEntropy (1 / 3) := by
              unfold shannonEntropy binaryEntropy negPLogP P2
              simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, show ¬((1 / 3 : ℝ) ≤ 0) by norm_num,
                show ¬((2 / 3 : ℝ) ≤ 0) by norm_num, show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num]; ring
            have hne : P1 ≠ P2 := fun h => by have := congr_arg (fun d => d.pmf true) h; simp [P1, P2] at this; norm_num at this
            have hs := shannonEntropy_strictConcave (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hne
            have hmix : shannonEntropy (mixDist (1 / 2) (by norm_num) (by norm_num) P1 P2) = binaryEntropy (1 / 2) := by
              unfold shannonEntropy binaryEntropy mixDist P1 P2 negPLogP
              simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
              norm_num
            rw [h1, h2, hmix] at hs; linarith
          have hbhalf : binaryEntropy (1 / 2) = 1 := by
            unfold binaryEntropy negPLogP log2
            rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, if_neg (by norm_num : ¬((1 / 2 : ℝ) ≤ 0)), one_div, Real.log_inv]
            field_simp [(Real.log_pos one_lt_two).ne']; ring
          linarith
        linarith
      exact lt_of_le_of_lt hle_third hthird_lt

lemma balanceConst_ge_four {n : ℕ} (hn : 2 ≤ n) : 4 ≤ balanceConst n hn := by
  rcases Nat.even_or_odd n with he | ho
  · rw [thm_small_survival_an.2.1 n hn he]
  · have hn3 : 3 ≤ n := by rcases ho with ⟨k, rfl⟩; omega
    exact (thm_small_survival_an.2.2 n hn3 ho).2.1.le

lemma balanceConst_le_nine_halves {n : ℕ} (hn : 2 ≤ n) : balanceConst n hn ≤ 9 / 2 := by
  rcases Nat.even_or_odd n with he | ho
  · rw [thm_small_survival_an.2.1 n hn he]; norm_num
  · have hn3 : 3 ≤ n := by rcases ho with ⟨k, rfl⟩; omega
    exact (thm_small_survival_an.2.2 n hn3 ho).2.2.le

/-! ### Part 2: Uniform two-sided exponential scaling (eq. (700)) -/

/-- Auxiliary elementary inequalities used in Part 2. -/
lemma neg_one_sub_log2_le {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    -((1 - z) * log2 (1 - z)) ≤ z * log2 (Real.exp 1) := by
  unfold log2
  rw [Real.log_exp]
  have hlog : Real.log (1 - z) ≥ -z / (1 - z) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 - z))
    rw [Real.log_inv] at h
    have h1 : (1 - z)⁻¹ - 1 = z / (1 - z) := by field_simp [(by linarith : 1 - z ≠ 0)]; ring
    rw [neg_div]; linarith
  have hmul : (1 - z) * Real.log (1 - z) ≥ -z := by
    have := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ 1 - z)
    have hcancel : (1 - z) * (-z / (1 - z)) = -z := by field_simp [(by linarith : 1 - z ≠ 0)]
    linarith
  have hdiv := div_le_div_of_nonneg_right (by linarith : -((1 - z) * Real.log (1 - z)) ≤ z) (Real.log_pos one_lt_two).le
  have hL : -((1 - z) * (Real.log (1 - z) / Real.log 2)) = -((1 - z) * Real.log (1 - z)) / Real.log 2 := by ring
  have hR : z * (1 / Real.log 2) = z / Real.log 2 := by ring
  rw [hL, hR]; exact hdiv

lemma mul_neg_log2_le_inv_e_ln2 {u : ℝ} (hu0 : 0 < u) :
    -(u * log2 u) ≤ 1 / (Real.exp 1 * Real.log 2) := by
  unfold log2
  have hlog := Real.log_le_sub_one_of_pos (div_pos (one_pos) (mul_pos (Real.exp_pos 1) hu0))
  rw [Real.log_div one_ne_zero (mul_pos (Real.exp_pos 1) hu0).ne', Real.log_one, zero_sub,
    Real.log_mul (Real.exp_pos 1).ne' hu0.ne', Real.log_exp] at hlog
  -- -1 - log u ≤ 1 / (e * u) - 1, so -log u ≤ 1 / (e * u), so -u log u ≤ 1 / e!
  have h1 : -(u * Real.log u) ≤ 1 / Real.exp 1 := by
    have hmul := mul_le_mul_of_nonneg_left (by linarith : -Real.log u ≤ 1 / (Real.exp 1 * u)) hu0.le
    have hsimp : u * (1 / (Real.exp 1 * u)) = 1 / Real.exp 1 := by field_simp [hu0.ne', (Real.exp_pos 1).ne']
    linarith
  have hdiv := div_le_div_of_nonneg_right h1 (Real.log_pos one_lt_two).le
  have hL : -(u * (Real.log u / Real.log 2)) = -(u * Real.log u) / Real.log 2 := by ring
  have hR : 1 / Real.exp 1 / Real.log 2 = 1 / (Real.exp 1 * Real.log 2) := by ring
  rw [hL, ← hR]; exact hdiv

lemma binaryEntropy_split_ub {m b : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hb0 : 0 < b) :
    binaryEntropy m ≤ m * log2 (1 / b) + m * log2 (Real.exp 1) + b / (Real.exp 1 * Real.log 2) := by
  by_cases h0 : m = 0
  · subst h0; unfold binaryEntropy negPLogP log2; simp; positivity
  by_cases h1 : m = 1
  · subst h1
    have hbm : -((1 / b) * log2 (1 / b)) ≤ 1 / (Real.exp 1 * Real.log 2) := mul_neg_log2_le_inv_e_ln2 (by positivity)
    have hlog_inv : log2 (1 / b) = -log2 b := by unfold log2; rw [one_div, Real.log_inv]; ring
    have hmul := mul_le_mul_of_nonneg_left hbm hb0.le
    have hsimp : b * -((1 / b) * log2 (1 / b)) = -log2 (1 / b) := by field_simp [hb0.ne']
    have hmul' : b * (1 / (Real.exp 1 * Real.log 2)) = b / (Real.exp 1 * Real.log 2) := by ring
    have h2 : 0 ≤ log2 (1 / b) + b / (Real.exp 1 * Real.log 2) := by linarith
    have he : 0 ≤ log2 (Real.exp 1) := by unfold log2; rw [Real.log_exp]; positivity
    have hbin1 : binaryEntropy 1 = 0 := by unfold binaryEntropy negPLogP log2; simp
    rw [hbin1, one_mul, one_mul]; linarith
  have hm0' : 0 < m := lt_of_le_of_ne hm0 (Ne.symm h0)
  have hm1' : m < 1 := lt_of_le_of_ne hm1 h1
  unfold binaryEntropy negPLogP
  rw [if_neg (by linarith), if_neg (by linarith)]
  have hpart1 : -(m * log2 m) ≤ m * log2 (1 / b) + b / (Real.exp 1 * Real.log 2) := by
    have h := mul_neg_log2_le_inv_e_ln2 (div_pos hm0' hb0)
    have hmul := mul_le_mul_of_nonneg_left h hb0.le
    have hL : b * -((m / b) * log2 (m / b)) = -(m * log2 m) - m * log2 (1 / b) := by
      unfold log2
      rw [Real.log_div hm0'.ne' hb0.ne', Real.log_div one_ne_zero hb0.ne', Real.log_one]
      field_simp [hb0.ne', (Real.log_pos one_lt_two).ne']; ring
    have hR : b * (1 / (Real.exp 1 * Real.log 2)) = b / (Real.exp 1 * Real.log 2) := by ring
    linarith
  have hpart2 : -((1 - m) * log2 (1 - m)) ≤ m * log2 (Real.exp 1) := neg_one_sub_log2_le hm0 hm1'
  linarith [show -m * log2 m = -(m * log2 m) by ring,
            show -(1 - m) * log2 (1 - m) = -((1 - m) * log2 (1 - m)) by ring]

lemma max_b_log2_ub {b θ : ℝ} (hb0 : 0 < b) :
    b * (log2 (1 / b) + θ) ≤ (2 : ℝ) ^ θ / (Real.exp 1 * Real.log 2) := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hpow : 0 < (2 : ℝ) ^ θ := Real.rpow_pos_of_pos h2pos θ
  have h := mul_neg_log2_le_inv_e_ln2 (div_pos hb0 hpow)
  have hmul := mul_le_mul_of_nonneg_left h hpow.le
  have hL : (2 : ℝ) ^ θ * -((b / (2 : ℝ) ^ θ) * log2 (b / (2 : ℝ) ^ θ)) = b * (log2 (1 / b) + θ) := by
    unfold log2
    rw [Real.log_div hb0.ne' hpow.ne', Real.log_rpow h2pos, Real.log_div one_ne_zero hb0.ne', Real.log_one]
    field_simp [hpow.ne', (Real.log_pos one_lt_two).ne']; ring
  have hR : (2 : ℝ) ^ θ * (1 / (Real.exp 1 * Real.log 2)) = (2 : ℝ) ^ θ / (Real.exp 1 * Real.log 2) := by ring
  linarith

/-- Binomial factorial moments: `∑ C(n,k) p^k (1-p)^{n-k} k(k-1) = n(n-1) p²`
and `∑ C(n,k) p^k (1-p)^{n-k} k(k-1)² = n(n-1) p² (1 + (n-2) p)`. -/
lemma binom_factorial_moments {n : ℕ} (hn : 2 ≤ n) (p : ℝ) :
    (∑ k : Fin (n + 1), (Nat.choose n k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (n - k.1) *
      ((k.1 : ℝ) * ((k.1 : ℝ) - 1)) = (n : ℝ) * ((n : ℝ) - 1) * p ^ 2) ∧
    (∑ k : Fin (n + 1), (Nat.choose n k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (n - k.1) *
      ((k.1 : ℝ) * ((k.1 : ℝ) - 1) ^ 2) = (n : ℝ) * ((n : ℝ) - 1) * p ^ 2 * (1 + ((n : ℝ) - 2) * p)) := by
  -- Prove by differentiating ∑ C(n, k) x^k (1-p)^{n-k} = (x + 1 - p)^n at x = p!
  have hbinom_sum : ∀ m : ℕ, ∑ j : Fin (m + 1), (Nat.choose m j.1 : ℝ) * p ^ j.1 * (1 - p) ^ (m - j.1) = 1 := fun m => by
    have h := add_pow p (1 - p) m
    rw [add_sub_cancel, one_pow] at h
    rw [Fin.sum_univ_eq_sum_range (fun j => (Nat.choose m j : ℝ) * p ^ j * (1 - p) ^ (m - j))]
    calc ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * p ^ j * (1 - p) ^ (m - j)
        = ∑ j ∈ Finset.range (m + 1), p ^ j * (1 - p) ^ (m - j) * (Nat.choose m j : ℝ) :=
          Finset.sum_congr rfl fun j _ => by ring
      _ = 1 := h.symm
  have h1 : ∑ k : Fin (n + 1), (Nat.choose n k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (n - k.1) *
      ((k.1 : ℝ) * ((k.1 : ℝ) - 1)) = (n : ℝ) * ((n : ℝ) - 1) * p ^ 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, mul_zero, zero_add, Fin.val_succ,
      Nat.cast_one, sub_self, mul_zero, zero_add]
    have hterm : ∀ j : Fin (m + 1),
        (Nat.choose (m + 2) (j.1 + 2) : ℝ) * p ^ (j.1 + 2) * (1 - p) ^ (m + 2 - (j.1 + 2)) *
          (((j.1 + 2 : ℕ) : ℝ) * (((j.1 + 2 : ℕ) : ℝ) - 1)) =
        ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * p ^ 2 *
          ((Nat.choose m j.1 : ℝ) * p ^ j.1 * (1 - p) ^ (m - j.1)) := fun j => by
      have hbin1 : (Nat.choose (m + 2) (j.1 + 2) : ℝ) * ((j.1 + 2 : ℕ) : ℝ) =
          ((m + 2 : ℕ) : ℝ) * (Nat.choose (m + 1) (j.1 + 1) : ℝ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq (m + 1) (j.1 + 1)).symm.trans (by ring)
      have hbin2 : (Nat.choose (m + 1) (j.1 + 1) : ℝ) * ((j.1 + 1 : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (Nat.choose m j.1 : ℝ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq m j.1).symm.trans (by ring)
      have hsub : m + 2 - (j.1 + 2) = m - j.1 := by omega
      have hp2 : p ^ (j.1 + 2) = p ^ j.1 * p ^ 2 := by rw [pow_add]
      rw [hsub, hp2]
      push_cast at hbin1 hbin2 ⊢
      have hprod : (Nat.choose (m + 2) (j.1 + 2) : ℝ) * ((j.1 : ℝ) + 2) * ((j.1 : ℝ) + 1) =
          ((m : ℝ) + 2) * ((m : ℝ) + 1) * (Nat.choose m j.1 : ℝ) := by
        calc (Nat.choose (m + 2) (j.1 + 2) : ℝ) * ((j.1 : ℝ) + 2) * ((j.1 : ℝ) + 1)
            = ((m : ℝ) + 2) * ((Nat.choose (m + 1) (j.1 + 1) : ℝ) * ((j.1 : ℝ) + 1)) := by rw [hbin1]; ring
          _ = ((m : ℝ) + 2) * (((m : ℝ) + 1) * (Nat.choose m j.1 : ℝ)) := by rw [hbin2]
          _ = _ := by ring
      calc (Nat.choose (m + 2) (j.1 + 2) : ℝ) * (p ^ j.1 * p ^ 2) * (1 - p) ^ (m - j.1) *
            (((j.1 : ℝ) + 2) * (((j.1 : ℝ) + 2) - 1))
          = ((Nat.choose (m + 2) (j.1 + 2) : ℝ) * ((j.1 : ℝ) + 2) * ((j.1 : ℝ) + 1)) *
              (p ^ j.1 * p ^ 2 * (1 - p) ^ (m - j.1)) := by ring
        _ = ((m : ℝ) + 2) * ((m : ℝ) + 1) * (Nat.choose m j.1 : ℝ) *
              (p ^ j.1 * p ^ 2 * (1 - p) ^ (m - j.1)) := by rw [hprod]
        _ = _ := by ring
    simp_rw [hterm, ← Finset.mul_sum, hbinom_sum m, mul_one]
  refine ⟨h1, ?_⟩
  -- For the 2nd identity: k(k-1)² = k(k-1) + k(k-1)(k-2)
  have hsplit : ∀ k : Fin (n + 1),
      (Nat.choose n k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (n - k.1) * ((k.1 : ℝ) * ((k.1 : ℝ) - 1) ^ 2) =
      (Nat.choose n k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (n - k.1) * ((k.1 : ℝ) * ((k.1 : ℝ) - 1)) +
      (Nat.choose n k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (n - k.1) * ((k.1 : ℝ) * ((k.1 : ℝ) - 1) * ((k.1 : ℝ) - 2)) := fun k => by ring
  simp_rw [hsplit, Finset.sum_add_distrib, h1]
  have h2 : ∑ k : Fin (n + 1), (Nat.choose n k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (n - k.1) *
      ((k.1 : ℝ) * ((k.1 : ℝ) - 1) * ((k.1 : ℝ) - 2)) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * p ^ 3 := by
    by_cases hn2 : n = 2
    · subst hn2; rw [Fin.sum_univ_three]; simp
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.cast_zero, zero_mul, mul_zero, zero_add, Fin.val_succ,
        Nat.cast_add, Nat.cast_one]
      have hterm0 : ((1 : ℝ) + 1) * (((1 : ℝ) + 1) - 1) * (((1 : ℝ) + 1) - 2) = 0 := by norm_num
      have hterm1 : (1 : ℝ) * ((1 : ℝ) - 1) * ((1 : ℝ) - 2) = 0 := by norm_num
      rw [hterm0, hterm1, mul_zero, mul_zero, zero_add, zero_add]
      have hterm : ∀ j : Fin (m + 1),
          (Nat.choose (m + 3) (j.1 + 3) : ℝ) * p ^ (j.1 + 3) * (1 - p) ^ (m + 3 - (j.1 + 3)) *
            (((j.1 + 3 : ℕ) : ℝ) * (((j.1 + 3 : ℕ) : ℝ) - 1) * (((j.1 + 3 : ℕ) : ℝ) - 2)) =
          ((m + 3 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) - 1) * (((m + 3 : ℕ) : ℝ) - 2) * p ^ 3 *
            ((Nat.choose m j.1 : ℝ) * p ^ j.1 * (1 - p) ^ (m - j.1)) := fun j => by
        have hbin1 : (Nat.choose (m + 3) (j.1 + 3) : ℝ) * ((j.1 + 3 : ℕ) : ℝ) =
            ((m + 3 : ℕ) : ℝ) * (Nat.choose (m + 2) (j.1 + 2) : ℝ) := by
          exact_mod_cast (Nat.add_one_mul_choose_eq (m + 2) (j.1 + 2)).symm.trans (by ring)
        have hbin2 : (Nat.choose (m + 2) (j.1 + 2) : ℝ) * ((j.1 + 2 : ℕ) : ℝ) =
            ((m + 2 : ℕ) : ℝ) * (Nat.choose (m + 1) (j.1 + 1) : ℝ) := by
          exact_mod_cast (Nat.add_one_mul_choose_eq (m + 1) (j.1 + 1)).symm.trans (by ring)
        have hbin3 : (Nat.choose (m + 1) (j.1 + 1) : ℝ) * ((j.1 + 1 : ℕ) : ℝ) =
            ((m + 1 : ℕ) : ℝ) * (Nat.choose m j.1 : ℝ) := by
          exact_mod_cast (Nat.add_one_mul_choose_eq m j.1).symm.trans (by ring)
        have hsub : m + 3 - (j.1 + 3) = m - j.1 := by omega
        have hp3 : p ^ (j.1 + 3) = p ^ j.1 * p ^ 3 := by rw [pow_add]
        rw [hsub, hp3]; push_cast at hbin1 hbin2 hbin3 ⊢
        have hprod : (Nat.choose (m + 3) (j.1 + 3) : ℝ) * ((j.1 : ℝ) + 3) * ((j.1 : ℝ) + 2) * ((j.1 : ℝ) + 1) =
            ((m : ℝ) + 3) * ((m : ℝ) + 2) * ((m : ℝ) + 1) * (Nat.choose m j.1 : ℝ) := by
          calc (Nat.choose (m + 3) (j.1 + 3) : ℝ) * ((j.1 : ℝ) + 3) * ((j.1 : ℝ) + 2) * ((j.1 : ℝ) + 1)
              = ((m : ℝ) + 3) * ((Nat.choose (m + 2) (j.1 + 2) : ℝ) * ((j.1 : ℝ) + 2)) * ((j.1 : ℝ) + 1) := by rw [hbin1]; ring
            _ = ((m : ℝ) + 3) * ((m : ℝ) + 2) * ((Nat.choose (m + 1) (j.1 + 1) : ℝ) * ((j.1 : ℝ) + 1)) := by rw [hbin2]; ring
            _ = ((m : ℝ) + 3) * ((m : ℝ) + 2) * ((m : ℝ) + 1) * (Nat.choose m j.1 : ℝ) := by rw [hbin3]; ring
        calc (Nat.choose (m + 3) (j.1 + 3) : ℝ) * (p ^ j.1 * p ^ 3) * (1 - p) ^ (m - j.1) *
              (((j.1 : ℝ) + 3) * (((j.1 : ℝ) + 3) - 1) * (((j.1 : ℝ) + 3) - 2))
            = ((Nat.choose (m + 3) (j.1 + 3) : ℝ) * ((j.1 : ℝ) + 3) * ((j.1 : ℝ) + 2) * ((j.1 : ℝ) + 1)) *
                (p ^ j.1 * p ^ 3 * (1 - p) ^ (m - j.1)) := by ring
          _ = ((m : ℝ) + 3) * ((m : ℝ) + 2) * ((m : ℝ) + 1) * (Nat.choose m j.1 : ℝ) *
                (p ^ j.1 * p ^ 3 * (1 - p) ^ (m - j.1)) := by rw [hprod]
          _ = _ := by ring
      have hsum_eq : ∑ j : Fin (m + 1),
          (Nat.choose (m + 3) (j.1 + 1 + 1 + 1) : ℝ) * p ^ (j.1 + 1 + 1 + 1) * (1 - p) ^ (m + 3 - (j.1 + 1 + 1 + 1)) *
            (((j.1 : ℝ) + 1 + 1 + 1) * (((j.1 : ℝ) + 1 + 1 + 1) - 1) * (((j.1 : ℝ) + 1 + 1 + 1) - 2)) =
          ∑ j : Fin (m + 1),
            ((m + 3 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) - 1) * (((m + 3 : ℕ) : ℝ) - 2) * p ^ 3 *
              ((Nat.choose m j.1 : ℝ) * p ^ j.1 * (1 - p) ^ (m - j.1)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have h := hterm j
        have h1 : j.1 + 1 + 1 + 1 = j.1 + 3 := by omega
        have h2 : ((j.1 : ℝ) + 1 + 1 + 1) = ((j.1 + 3 : ℕ) : ℝ) := by push_cast; ring
        rw [h1, h2]; exact h
      rw [hsum_eq, ← Finset.mul_sum, hbinom_sum m, mul_one]; push_cast; rfl
  rw [h2]; ring

/-- Numerical bounds `1.63e-3 < c_small`, `M_prime < 7.71`, and `C_small < 112`. -/
theorem small_survival_constants :
    (163 : ℝ) / 100000 < c_small ∧ M_prime < 771 / 100 ∧ C_small < 112 := by
  -- Use standard Mathlib bounds on log 2 and exp 1:
  -- Real.log_two_gt_d9 : 0.6931471803 < Real.log 2
  -- Real.log_two_lt_d9 : Real.log 2 < 0.6931471808
  -- Real.exp_one_gt_d9 : 2.7182818283 < Real.exp 1
  -- Real.exp_one_lt_d9 : Real.exp 1 < 2.7182818286
  have hl2_lo : (693147 : ℝ) / 1000000 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hl2_hi : Real.log 2 < (693148 : ℝ) / 1000000 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have he_lo : (271828 : ℝ) / 100000 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (271829 : ℝ) / 100000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · -- c_small = 2^(-37/4) > 0.00163  ⇔  (163/100000)^4 * 2^37 < 1
    unfold c_small
    have h4 : ((163 : ℝ) / 100000) ^ 4 < ((2 : ℝ) ^ (-(37 : ℝ) / 4)) ^ 4 := by
      have hpow : ((2 : ℝ) ^ (-(37 : ℝ) / 4)) ^ 4 = (2 : ℝ) ^ (-37 : ℤ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      rw [hpow, zpow_neg]; norm_num
    by_contra hle; push_neg at hle
    have := pow_le_pow_left₀ (Real.rpow_pos_of_pos (by norm_num) _).le hle 4
    linarith
  · -- M_prime = 1 / log 2 + 1 / (2 * e * log 2) + 6 < 7.71
    unfold M_prime log2
    rw [Real.log_exp]
    have h1 : 1 / Real.log 2 < 1 / ((693147 : ℝ) / 1000000) :=
      one_div_lt_one_div_of_lt (by norm_num) hl2_lo
    have h2 : 1 / (2 * Real.exp 1 * Real.log 2) < 1 / (2 * ((271828 : ℝ) / 100000) * ((693147 : ℝ) / 1000000)) :=
      one_div_lt_one_div_of_lt (by norm_num) (by nlinarith)
    linarith
  · -- C_small = 2^M_prime / (e * log 2) < 112
    -- Since M_prime < 7.71, 2^M_prime < 2^(771/100) < 209.5, and e * log 2 > 1.884, 209.5 / 1.884 < 111.2 < 112!
    unfold C_small
    have hM : M_prime < 771 / 100 := by
      unfold M_prime log2; rw [Real.log_exp]
      have h1 : 1 / Real.log 2 < 1 / ((693147 : ℝ) / 1000000) := one_div_lt_one_div_of_lt (by norm_num) hl2_lo
      have h2 : 1 / (2 * Real.exp 1 * Real.log 2) < 1 / (2 * ((271828 : ℝ) / 100000) * ((693147 : ℝ) / 1000000)) :=
        one_div_lt_one_div_of_lt (by norm_num) (by nlinarith)
      linarith
    have hpow : (2 : ℝ) ^ M_prime < 2107 / 10 := by
      -- Use exp(M_prime * log 2) = exp(1 + 1/(2e) + 6 log 2) = e * exp(1/(2e)) * 64!
      have heq : (2 : ℝ) ^ M_prime = Real.exp 1 * Real.exp (1 / (2 * Real.exp 1)) * 64 := by
        unfold M_prime log2
        rw [Real.log_exp, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have harg : Real.log 2 * (1 / Real.log 2 + 1 / (2 * Real.exp 1 * Real.log 2) + 6) =
            1 + 1 / (2 * Real.exp 1) + 6 * Real.log 2 := by
          field_simp [(Real.log_pos one_lt_two).ne']
        rw [harg, Real.exp_add, Real.exp_add]
        have h6 : Real.exp (6 * Real.log 2) = 64 := by
          rw [show (6 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 6) by rw [Real.log_pow]; norm_num]
          rw [Real.exp_log (by norm_num)]; norm_num
        rw [h6]
      rw [heq]
      -- Bound exp(1/(2e)) = (exp(1/(8e)))^4 ≤ (1 / (1 - 1/(8e)))^4 < (1.049)^4 < 1.211!
      have hexp_q : Real.exp (1 / (8 * Real.exp 1)) ≤ 1 / (1 - 1 / (8 * Real.exp 1)) := by
        have hx : 0 < 1 - 1 / (8 * Real.exp 1) := by
          have : 1 / (8 * Real.exp 1) < 1 / 16 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
          linarith
        have h := Real.add_one_le_exp (-(1 / (8 * Real.exp 1)))
        rw [Real.exp_neg] at h
        have hinv := (one_div_le_one_div (inv_pos.mpr (Real.exp_pos (1 / (8 * Real.exp 1)))) hx).mpr (by linarith)
        rwa [one_div, inv_inv] at hinv
      have hden_lo : (1 : ℝ) - 1 / (8 * (271828 / 100000 : ℝ)) < 1 - 1 / (8 * Real.exp 1) := by
        have := one_div_lt_one_div_of_lt (by norm_num) (by linarith : 8 * (271828 / 100000 : ℝ) < 8 * Real.exp 1)
        linarith
      have hq_num : Real.exp (1 / (8 * Real.exp 1)) < 1049 / 1000 := by
        have h1 : 1 / (1 - 1 / (8 * Real.exp 1)) < 1 / (1 - 1 / (8 * (271828 / 100000 : ℝ))) :=
          one_div_lt_one_div_of_lt (by norm_num) hden_lo
        have h2 : (1 : ℝ) / (1 - 1 / (8 * (271828 / 100000 : ℝ))) < 1049 / 1000 := by norm_num
        linarith
      have hexp_p4 : Real.exp (1 / (2 * Real.exp 1)) = ((Real.exp (1 / (8 * Real.exp 1))) ^ 2) ^ 2 := by
        rw [sq, sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hsq_num : (Real.exp (1 / (8 * Real.exp 1))) ^ 2 < (1049 / 1000 : ℝ) ^ 2 := by
        nlinarith [Real.exp_pos (1 / (8 * Real.exp 1))]
      have hexp_num : Real.exp (1 / (2 * Real.exp 1)) < 1211 / 1000 := by
        rw [hexp_p4]
        have h1 : ((Real.exp (1 / (8 * Real.exp 1))) ^ 2) ^ 2 < ((1049 / 1000 : ℝ) ^ 2) ^ 2 := by
          nlinarith [sq_nonneg (Real.exp (1 / (8 * Real.exp 1)))]
        linarith [show ((1049 / 1000 : ℝ) ^ 2) ^ 2 < 1211 / 1000 by norm_num]
      nlinarith [Real.exp_pos 1, Real.exp_pos (1 / (2 * Real.exp 1))]
    have hdenom : (18841 : ℝ) / 10000 < Real.exp 1 * Real.log 2 := by nlinarith
    rw [div_lt_iff₀ (mul_pos (Real.exp_pos 1) (Real.log_pos one_lt_two))]
    linarith

/-- Applying any mask `D` to a constant word `fun _ => b` produces `List.replicate |D| b`. -/
lemma applyMask_const {n : ℕ} (b : Bool) (D : Fin n → Bool) :
    applyMask (fun _ : Fin n => b) D =
      List.replicate (Finset.univ.filter (fun i : Fin n => D i = true)).card b := by
  apply List.ext_getElem
  · rw [length_applyMask, List.length_replicate]
  · intro i hi1 hi2
    rw [List.getElem_replicate]
    have hmem : (applyMask (fun _ : Fin n => b) D)[i] ∈ applyMask (fun _ : Fin n => b) D :=
      List.getElem_mem hi1
    simp only [applyMask, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hmem
    rcases hmem with ⟨_, _, h⟩
    exact h.symm

/-- `subseqCount` from a constant word `fun _ => b` to a non-constant word `y` is `0`. -/
lemma subseqCount_const_ne {n m : ℕ} (b : Bool) {y : Fin m → Bool} (hy : y ≠ fun _ => b) :
    subseqCount (List.ofFn (fun _ : Fin n => b)) (List.ofFn y) = 0 := by
  rw [subseqCount_eq_card_masks, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro D hD
  apply hy; funext i
  have hmem : y i ∈ applyMask (fun _ : Fin n => b) D := by
    rw [(Finset.mem_filter.mp hD).2]; exact List.mem_ofFn.mpr ⟨i, rfl⟩
  rw [applyMask_const, List.mem_replicate] at hmem
  exact hmem.2

set_option maxHeartbeats 400000 in
/-- **Theorem 7, Part 2a (`thm:small-survival`, Uniform Upper Bound, eq. (700)):**
For every `n ≥ 2` and every `t ∈ (0, 1/2]`,
`J_n(t/n) - (1 - (1 - t/n)^n) ≤ C_small * t² * 2^{-a_n / t}`. -/
theorem thm_small_survival_upper {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    J n (t / (n : ℝ)) - B_const n (t / (n : ℝ)) ≤
      C_small * t ^ 2 * (2 : ℝ) ^ (-balanceConst n hn / t) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set p : ℝ := t / (n : ℝ)
  have hp0 : 0 < p := div_pos ht0 hn_pos
  have hp1 : p < 1 := by
    have : t < (n : ℝ) := by have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
    exact (div_lt_one hn_pos).mpr this
  let P₀ : ProbDist (Word n) := pointDist (fun _ => false)
  suffices hP : ∀ P : ProbDist (Word n),
      deletionChannelMI (1 - p) n P - B_const n p ≤ C_small * t ^ 2 * (2 : ℝ) ^ (-balanceConst n hn / t) by
    have hJ : J n p ≤ B_const n p + C_small * t ^ 2 * (2 : ℝ) ^ (-balanceConst n hn / t) := by
      unfold J binaryDeletionMaxMI
      refine csSup_le ⟨_, ⟨P₀, rfl⟩⟩ ?_
      rintro _ ⟨P, rfl⟩; linarith [hP P]
    linarith
  intro P
  rw [bernstein_decomp hp0.le hp1.le P]
  -- Define A(x) = weight(x) / n, and b = E_P[A(X)(1 - A(X))]
  let A : Word n → ℝ := fun x => ((Finset.univ.filter (fun i : Fin n => x i = true)).card : ℝ) / (n : ℝ)
  let b : ℝ := ∑ x : Word n, P.pmf x * (A x * (1 - A x))
  have hA_bounds : ∀ x : Word n, 0 ≤ A x ∧ A x ≤ 1 := fun x => by
    refine ⟨by positivity, (div_le_one hn_pos).mpr ?_⟩
    exact_mod_cast (Finset.card_le_univ _).trans (by simp)
  have hb_nn : 0 ≤ b := Finset.sum_nonneg fun x _ =>
    mul_nonneg (P.nonneg x) (mul_nonneg (hA_bounds x).1 (by linarith [(hA_bounds x).2]))
  -- P_k = C(n, k) p^k (1 - p)^{n - k}
  let Pk : Fin (n + 1) → ℝ := fun k => (Nat.choose n k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (n - k.1)
  have hPk_nn : ∀ k, 0 ≤ Pk k := fun k => by dsimp [Pk]; positivity
  have hB_sum : B_const n p = ∑ k : Fin n, Pk k.succ := by
    have htot : ∑ k : Fin (n + 1), Pk k = 1 := by
      have h := add_pow p (1 - p) n
      rw [add_sub_cancel, one_pow] at h
      rw [Fin.sum_univ_eq_sum_range (fun k => (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k))]
      calc ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)
          = ∑ k ∈ Finset.range (n + 1), p ^ k * (1 - p) ^ (n - k) * (Nat.choose n k : ℝ) :=
            Finset.sum_congr rfl fun k _ => by ring
        _ = 1 := h.symm
    rw [Fin.sum_univ_succ] at htot
    have h0 : Pk 0 = (1 - p) ^ n := by simp [Pk]
    unfold B_const; linarith
  have hI0 : fixedLenMI P 0 (Nat.zero_le n) = 0 := by
    unfold fixedLenMI
    have h1 := mutualInfo_le_entropy_snd ((fixedLenChannel n 0 (Nat.zero_le n)).joint P)
    have h2 := shannonEntropy_le_log2_card ((fixedLenChannel n 0 (Nat.zero_le n)).joint P).snd
    have hcard : Fintype.card (Fin 0 → Bool) = 1 := by simp
    rw [hcard, Nat.cast_one, show log2 1 = 0 by simp [log2]] at h2
    exact le_antisymm (h1.trans h2) (mutualInfo_nonneg _)
  -- Case b = 0: P is supported on {0^n, 1^n}, so I_k(P) ≤ 1 for all k ≥ 1, hence LHS ≤ 0 ≤ RHS!
  by_cases hb0 : b = 0
  · have hIk_le1 : ∀ k : Fin n, fixedLenMI P (k.1 + 1) (by omega) ≤ 1 := fun k => by
      -- Since b = 0, every x with P(x) > 0 is either all-false or all-true, so output Y_[k+1] is supported on {0^{k+1}, 1^{k+1}}!
      have hsupp : ∀ x : Word n, 0 < P.pmf x → x = (fun _ => false) ∨ x = (fun _ => true) := fun x hx => by
        have hterm0 : P.pmf x * (A x * (1 - A x)) = 0 := by
          have hle := Finset.single_le_sum (f := fun x' => P.pmf x' * (A x' * (1 - A x')))
            (fun x' _ => mul_nonneg (P.nonneg x') (mul_nonneg (hA_bounds x').1 (by linarith [(hA_bounds x').2])))
            (Finset.mem_univ x)
          have hge : 0 ≤ P.pmf x * (A x * (1 - A x)) :=
            mul_nonneg (P.nonneg x) (mul_nonneg (hA_bounds x).1 (by linarith [(hA_bounds x).2]))
          linarith
        have hA01 : A x = 0 ∨ A x = 1 := by
          rcases mul_eq_zero.mp hterm0 with h | h
          · exact absurd h hx.ne'
          · rcases mul_eq_zero.mp h with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (by linarith)
        rcases hA01 with hA0 | hA1
        · left
          have hc0 : (Finset.univ.filter (fun i : Fin n => x i = true)).card = 0 := by
            have : ((Finset.univ.filter (fun i : Fin n => x i = true)).card : ℝ) = 0 := by
              dsimp [A] at hA0; exact (div_eq_zero_iff.mp hA0).resolve_right hn_pos.ne'
            exact_mod_cast this
          funext i; by_contra hxt
          have hi : i ∈ Finset.univ.filter (fun i : Fin n => x i = true) := by simp [Bool.eq_true_of_not_eq_false hxt]
          exact absurd (Finset.card_pos.mpr ⟨i, hi⟩) (by omega)
        · right
          have hcn : (Finset.univ.filter (fun i : Fin n => x i = true)).card = n := by
            have : ((Finset.univ.filter (fun i : Fin n => x i = true)).card : ℝ) = n := by
              dsimp [A] at hA1; exact (div_eq_one_iff_eq hn_pos.ne').mp hA1
            exact_mod_cast this
          have hall := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
            (show (Finset.univ : Finset (Fin n)).card ≤ _ by rw [hcn, Finset.card_univ, Fintype.card_fin])
          funext i
          have hi : i ∈ Finset.univ.filter (fun i : Fin n => x i = true) := by rw [hall]; exact Finset.mem_univ i
          exact (Finset.mem_filter.mp hi).2
      -- Hence Q_{k+1} is supported on {fun _ => false, fun _ => true}, so H(Q_{k+1}) ≤ log₂ 2 = 1!
      let Qk := ((fixedLenChannel n (k.1 + 1) (by omega)).joint P).snd
      have hQ_supp : ∀ y : Fin (k.1 + 1) → Bool, y ≠ (fun _ => false) → y ≠ (fun _ => true) → Qk.pmf y = 0 := by
        intro y hyf hyt
        simp only [Qk, ProbDist.snd, DMC.joint, fixedLenChannel]
        apply Finset.sum_eq_zero; intro x _
        by_cases hx : P.pmf x = 0
        · simp [hx]
        · have hxp : 0 < P.pmf x := lt_of_le_of_ne (P.nonneg x) (Ne.symm hx)
          rcases hsupp x hxp with rfl | rfl
          · rw [subseqCount_const_ne false hyf]; simp
          · rw [subseqCount_const_ne true hyt]; simp
      have hH_le1 : shannonEntropy Qk ≤ 1 := by
        -- Compare with binary distribution (Qk(false), Qk(true))!
        have hne : (fun _ : Fin (k.1 + 1) => false) ≠ (fun _ : Fin (k.1 + 1) => true) := fun h => by
          have := congr_fun h ⟨0, by omega⟩; simp at this
        have hsum1 : Qk.pmf (fun _ => false) + Qk.pmf (fun _ => true) = 1 := by
          have h := Qk.sum_one
          rw [← Finset.sum_subset (Finset.subset_univ ({fun _ => false, fun _ => true} : Finset (Fin (k.1 + 1) → Bool)))] at h
          · rwa [Finset.sum_pair hne] at h
          · intro y _ hy; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
            exact hQ_supp y hy.1 hy.2
        let Q2 : ProbDist Bool :=
          { pmf := fun b => if b then Qk.pmf (fun _ => true) else Qk.pmf (fun _ => false)
            nonneg := fun b => by cases b <;> exact Qk.nonneg _
            sum_one := by simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]; linarith }
        have hH_eq : shannonEntropy Qk = shannonEntropy Q2 := by
          unfold shannonEntropy
          rw [← Finset.sum_subset (Finset.subset_univ ({fun _ => false, fun _ => true} : Finset (Fin (k.1 + 1) → Bool)))]
          · rw [Finset.sum_pair hne, Fintype.sum_bool]; simp [Q2]; ring
          · intro y _ hy; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
            simp [hQ_supp y hy.1 hy.2, negPLogP]
        rw [hH_eq]
        have h2 := shannonEntropy_le_log2_card Q2
        simpa [Fintype.card_bool, log2, div_self (Real.log_pos one_lt_two).ne'] using h2
      unfold fixedLenMI
      exact (mutualInfo_le_entropy_snd _).trans hH_le1
    rw [Fin.sum_univ_succ]
    have hI0' : fixedLenMI P (0 : Fin (n + 1)).1 (Nat.lt_succ_iff.mp (Fin.isLt 0)) = 0 := hI0
    rw [hI0', mul_zero, zero_add, hB_sum]
    have hle : ∑ k : Fin n, (Nat.choose n k.succ.1 : ℝ) * p ^ k.succ.1 * (1 - p) ^ (n - k.succ.1) *
        fixedLenMI P k.succ.1 (Nat.lt_succ_iff.mp k.succ.2) ≤ ∑ k : Fin n, Pk k.succ := by
      refine Finset.sum_le_sum fun k _ => ?_
      have h := mul_le_mul_of_nonneg_left (hIk_le1 k) (hPk_nn k.succ); dsimp only [Pk] at h; simpa [Pk, Fin.val_succ, mul_one] using h
    have hrhs_nn : 0 ≤ C_small * t ^ 2 * (2 : ℝ) ^ (-balanceConst n hn / t) := by
      unfold C_small; positivity
    linarith
  -- Main case: b > 0!
  have hb_pos : 0 < b := lt_of_le_of_ne hb_nn (Ne.symm hb0)
  -- Step 1: For k = 1, I_1(P) ≤ 1 - a_n * b!
  have hI1_ub : fixedLenMI P 1 (by omega) ≤ 1 - balanceConst n hn * b := by
    unfold fixedLenMI
    rw [mutualInfo_eq_entropy_output_sub]
    have hH_out : shannonEntropy ((fixedLenChannel n 1 (by omega)).joint P).snd ≤ 1 := by
      have h := shannonEntropy_le_log2_card ((fixedLenChannel n 1 (by omega)).joint P).snd
      simpa [Fintype.card_fun, Fintype.card_bool, log2, div_self (Real.log_pos one_lt_two).ne'] using h
    have hrow : ∀ x : Word n,
        ∑ y : Fin 1 → Bool, negPLogP ((fixedLenChannel n 1 (by omega)).trans x y) = binaryEntropy (A x) := fun x => by
      let e : (Fin 1 → Bool) ≃ Bool := ⟨fun f => f 0, fun b _ => b, fun f => by funext i; fin_cases i; rfl, fun _ => rfl⟩
      rw [← Equiv.sum_comp e.symm, Fintype.sum_bool]
      have ht_true : (fixedLenChannel n 1 (by omega)).trans x (e.symm true) = A x := by
        simp only [fixedLenChannel, Nat.choose_one_right, A]
        congr 1
        have hcnt : subseqCount (List.ofFn x) (List.ofFn (e.symm true)) =
            (Finset.univ.filter (fun i : Fin n => x i = true)).card := by
          rw [subseqCount_eq_card_masks]
          refine Finset.card_bij (fun (D : Fin n → Bool) hD =>
            Classical.choose (Finset.card_pos.mp (by
              have hlen : (Finset.univ.filter (fun i : Fin n => D i = true)).card = 1 := by
                rw [← length_applyMask x D, (Finset.mem_filter.mp hD).2]; rfl
              omega : 0 < (Finset.univ.filter (fun i : Fin n => D i = true)).card))) ?_ ?_ ?_
          · intro D hD
            have hmask := (Finset.mem_filter.mp hD).2
            have hlen : (Finset.univ.filter (fun i : Fin n => D i = true)).card = 1 := by
              rw [← length_applyMask x D, hmask]; rfl
            set i0 := Classical.choose (Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun i : Fin n => D i = true)).card))
            have hi0 : D i0 = true := (Finset.mem_filter.mp (Classical.choose_spec (Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun i : Fin n => D i = true)).card)))).2
            have hmem : x i0 ∈ applyMask x D := by
              simp only [applyMask, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
              exact ⟨i0, hi0, rfl⟩
            rw [hmask] at hmem; simp [e] at hmem
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
          · intro D₁ hD₁ D₂ hD₂ heq
            have huniq : ∀ D : Fin n → Bool, (Finset.univ.filter (fun i : Fin n => D i = true)).card = 1 →
                ∀ j, D j = true → D = fun i => decide (i = j) := fun D hc j hj => by
              have hfeq := Finset.eq_of_subset_of_card_le (show {j} ⊆ Finset.univ.filter (fun i => D i = true) by simp [hj]) (by rw [hc]; simp)
              funext i; by_cases hij : i = j
              · subst hij; simp [hj]
              · simp only [hij, decide_false]; by_contra hDt
                have hi : i ∈ ({j} : Finset (Fin n)) := by rw [hfeq]; simp [Bool.eq_true_of_not_eq_false hDt]
                exact hij (Finset.mem_singleton.mp hi)
            have h1 : (Finset.univ.filter (fun i : Fin n => D₁ i = true)).card = 1 := by
              rw [← length_applyMask x D₁, (Finset.mem_filter.mp hD₁).2]; rfl
            have h2 : (Finset.univ.filter (fun i : Fin n => D₂ i = true)).card = 1 := by
              rw [← length_applyMask x D₂, (Finset.mem_filter.mp hD₂).2]; rfl
            have hs1 := (Finset.mem_filter.mp (Classical.choose_spec (Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun i : Fin n => D₁ i = true)).card)))).2
            have hs2 := (Finset.mem_filter.mp (Classical.choose_spec (Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun i : Fin n => D₂ i = true)).card)))).2
            calc D₁ = fun i => decide (i = Classical.choose (Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun i : Fin n => D₁ i = true)).card))) := huniq D₁ h1 _ hs1
              _ = fun i => decide (i = Classical.choose (Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun i : Fin n => D₂ i = true)).card))) := by
                  funext i; exact congr_arg (fun a => decide (i = a)) heq
              _ = D₂ := (huniq D₂ h2 _ hs2).symm
          · intro j hj
            have hxj : x j = true := (Finset.mem_filter.mp hj).2
            refine ⟨fun i => decide (i = j), ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hfilt : (List.finRange n).filter (fun i => decide (i = j)) = [j] := by
                have hnd := (List.nodup_finRange n).filter (fun i => decide (i = j))
                have hlen : ((List.finRange n).filter (fun i => decide (i = j))).length = 1 := by
                  rw [← List.toFinset_card_of_nodup hnd]
                  have : ((List.finRange n).filter (fun i => decide (i = j))).toFinset = {j} := by ext i; simp
                  rw [this, Finset.card_singleton]
                have hmem : j ∈ (List.finRange n).filter (fun i => decide (i = j)) := by simp
                cases h : (List.finRange n).filter (fun i => decide (i = j)) with
                | nil => simp [h] at hmem
                | cons a tl =>
                  have htl : tl = [] := by rw [h] at hlen; simp at hlen; exact hlen
                  subst htl; rw [h] at hmem; simp at hmem; subst hmem; rfl
              unfold applyMask; rw [hfilt]; simp [hxj, e]
            · have hset : Finset.univ.filter (fun i : Fin n => decide (i = j) = true) = {j} := by ext i; simp
              have hm := Classical.choose_spec (Finset.card_pos.mp (by rw [hset]; simp : 0 < (Finset.univ.filter (fun i : Fin n => decide (i = j) = true)).card))
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hm
              exact hm
        exact_mod_cast hcnt
      have ht_false : (fixedLenChannel n 1 (by omega)).trans x (e.symm false) = 1 - A x := by
        have hsum := (fixedLenChannel n 1 (by omega)).sum_one x
        rw [← Equiv.sum_comp e.symm, Fintype.sum_bool, ht_true] at hsum; linarith
      rw [ht_true, ht_false]
      unfold binaryEntropy negPLogP
      by_cases hA0 : A x = 0
      · simp [hA0, log2]
      by_cases hA1 : A x = 1
      · simp [hA1, log2]
      have hp : 0 < A x := lt_of_le_of_ne (hA_bounds x).1 (Ne.symm hA0)
      have h1p : 0 < 1 - A x := by have := (hA_bounds x).2; exact lt_of_le_of_ne (by linarith) (by intro h; apply hA1; linarith)
      rw [if_neg (not_le.mpr hp), if_neg (not_le.mpr h1p)]
    have hbin_ge : ∀ x : Word n, balanceConst n hn * (A x * (1 - A x)) ≤ binaryEntropy (A x) := fun x => by
      set j := (Finset.univ.filter (fun i : Fin n => x i = true)).card
      by_cases hj0 : j = 0
      · have hA0 : A x = 0 := by simp [A, j, hj0]
        rw [hA0]; simp [binaryEntropy, negPLogP, log2]
      by_cases hjn : j = n
      · have hA1 : A x = 1 := by simp [A, j, hjn, hn_pos.ne']
        rw [hA1]; simp [binaryEntropy, negPLogP, log2]
      have hj_mem : j ∈ Finset.Ico 1 n := by
        have hle : j ≤ n := (Finset.card_le_univ _).trans (by simp)
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hle : balanceConst n hn ≤ balanceRatio ((j : ℝ) / (n : ℝ)) := by
        unfold balanceConst; exact Finset.inf'_le (fun j' : ℕ => balanceRatio ((j' : ℝ) / (n : ℝ))) hj_mem
      have hprod_pos : 0 < A x * (1 - A x) := by
        have h1 : 0 < A x := div_pos (Nat.cast_pos.mpr (by omega)) hn_pos
        have h2 : A x < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr (by have := (Finset.mem_Ico.mp hj_mem).2; exact this))
        exact mul_pos h1 (by linarith)
      exact (le_div_iff₀ hprod_pos).mp hle
    have hcond_ge : balanceConst n hn * b ≤ ∑ x : Word n, P.pmf x * binaryEntropy (A x) := by
      dsimp only [b]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have := mul_le_mul_of_nonneg_left (hbin_ge x) (P.nonneg x); linarith
    simp_rw [hrow]; linarith
  -- Step 2: For k ≥ 2, let m_k = Pr(Y_[k] ∉ {0^k, 1^k}).
  -- Prove m_k ≤ (n / (n - 1)) * k * (k - 1) * b and I_k(P) ≤ 1 + h_2(m_k) + (k - 1) * m_k!
  have hIk_ub : ∀ (k : ℕ) (hk2 : 2 ≤ k) (hkn : k ≤ n),
      ∃ mk : ℝ, 0 ≤ mk ∧ mk ≤ 1 ∧
        mk ≤ ((n : ℝ) / ((n : ℝ) - 1)) * (k : ℝ) * ((k : ℝ) - 1) * b ∧
        fixedLenMI P k hkn ≤ 1 + binaryEntropy mk + ((k : ℝ) - 1) * mk := by
    intro k hk2 hkn
    let Qk := ((fixedLenChannel n k hkn).joint P).snd
    let Sconst : Finset (Fin k → Bool) := {fun _ => false, fun _ => true}
    let mk : ℝ := ∑ y ∈ Sconstᶜ, Qk.pmf y
    have hmk_nn : 0 ≤ mk := Finset.sum_nonneg fun y _ => Qk.nonneg y
    have hmk_le1 : mk ≤ 1 := by
      have := Finset.sum_le_univ_sum_of_nonneg (s := Sconstᶜ) (f := Qk.pmf) Qk.nonneg
      linarith [Qk.sum_one]
    -- Union bound on mk: for each x, Pr(Y_[k] ∉ {0^k, 1^k} | X = x) ≤ C(k, 2) * (2 n A(x)(1-A(x)) / (n-1)) = (n/(n-1)) k(k-1) A(x)(1-A(x))!
    have hmk_ub : mk ≤ ((n : ℝ) / ((n : ℝ) - 1)) * (k : ℝ) * ((k : ℝ) - 1) * b := by
      -- For fixed x, a uniform k-subset D of Fin n produces a nonconstant output iff ∃ i < j in D with x i ≠ x j.
      -- Counting pairs (i, j) with i < j and x i ≠ x j: there are (#true) * (#false) = n² A(x)(1-A(x)) such unordered pairs!
      -- Each unordered pair {i, j} lies in C(n - 2, k - 2) subsets D of size k!
      -- Hence #{D : |D| = k, applyMask x D nonconstant} ≤ n² A(x)(1-A(x)) * C(n - 2, k - 2)!
      -- Dividing by C(n, k) gives n² A(x)(1-A(x)) * (k(k-1) / (n(n-1))) = (n/(n-1)) k(k-1) A(x)(1-A(x))!
      have hper_x : ∀ x : Word n,
          ∑ y ∈ Sconstᶜ, (fixedLenChannel n k hkn).trans x y ≤
          ((n : ℝ) / ((n : ℝ) - 1)) * (k : ℝ) * ((k : ℝ) - 1) * (A x * (1 - A x)) := fun x => by
        simp only [fixedLenChannel, ← Finset.sum_div]
        have hck_pos : (0 : ℝ) < Nat.choose n k := Nat.cast_pos.mpr (Nat.choose_pos hkn)
        rw [div_le_iff₀ hck_pos]
        -- LHS = card {D : Fin n → Bool | |D| = k ∧ ∃ i j, D i = true ∧ D j = true ∧ x i ≠ x j}
        let S_bad := Finset.univ.filter (fun D : Fin n → Bool =>
          (Finset.univ.filter (fun i : Fin n => D i = true)).card = k ∧
          ∃ i j : Fin n, D i = true ∧ D j = true ∧ x i = true ∧ x j = false)
        have hL_le : (∑ y ∈ Sconstᶜ, subseqCount (List.ofFn x) (List.ofFn y)) ≤ S_bad.card := by
          simp_rw [subseqCount_eq_card_masks]
          rw [← Finset.card_biUnion]
          · refine Finset.card_le_card fun D hD => ?_
            simp only [Finset.mem_biUnion, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hD
            obtain ⟨y, hyc, hmask⟩ := hD
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ D, ?_, ?_⟩
            · rw [← length_applyMask x D, hmask, List.length_ofFn]
            · -- Since y ∉ {0^k, 1^k}, y has both a true bit and a false bit!
              have hne_f : y ≠ fun _ => false := fun h => hyc (by simp [Sconst, h])
              have hne_t : y ≠ fun _ => true := fun h => hyc (by simp [Sconst, h])
              have hex_t : ∃ r : Fin k, y r = true := by
                by_contra hall; push_neg at hall; apply hne_f; funext r; exact Bool.eq_false_iff.mpr (hall r)
              have hex_f : ∃ s : Fin k, y s = false := by
                by_contra hall; push_neg at hall; apply hne_t; funext s; exact Bool.eq_true_of_not_eq_false (hall s)
              obtain ⟨r, hr⟩ := hex_t; obtain ⟨s, hs⟩ := hex_f
              have hmem_t : true ∈ applyMask x D := by rw [hmask, ← hr]; exact List.mem_ofFn.mpr ⟨r, rfl⟩
              have hmem_f : false ∈ applyMask x D := by rw [hmask, ← hs]; exact List.mem_ofFn.mpr ⟨s, rfl⟩
              simp only [applyMask, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hmem_t hmem_f
              obtain ⟨i, hDi, hxi⟩ := hmem_t; obtain ⟨j, hDj, hxj⟩ := hmem_f
              exact ⟨i, j, hDi, hDj, hxi, hxj⟩
          · intro y₁ _ y₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]; intro D h1 h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            exact hne (List.ofFn_injective (h1.symm.trans h2))
        -- Bound S_bad.card ≤ (#true) * (#false) * C(n - 2, k - 2) by union over (i, j) ∈ T × F!
        let T := Finset.univ.filter (fun i : Fin n => x i = true)
        let F_set := Finset.univ.filter (fun j : Fin n => x j = false)
        have hS_bad_le : S_bad.card ≤ T.card * F_set.card * Nat.choose (n - 2) (k - 2) := by
          have hsub : S_bad ⊆ (T ×ˢ F_set).biUnion (fun ij =>
              Finset.univ.filter (fun D : Fin n → Bool =>
                (Finset.univ.filter (fun t : Fin n => D t = true)).card = k ∧ D ij.1 = true ∧ D ij.2 = true)) := by
            intro D hD
            simp only [S_bad, Finset.mem_filter, Finset.mem_univ, true_and] at hD
            obtain ⟨hcard, i, j, hDi, hDj, hxi, hxj⟩ := hD
            exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard, hDi, hDj⟩⟩
          refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
          have hfib : ∀ ij ∈ T ×ˢ F_set,
              (Finset.univ.filter (fun D : Fin n → Bool =>
                (Finset.univ.filter (fun t : Fin n => D t = true)).card = k ∧ D ij.1 = true ∧ D ij.2 = true)).card =
              Nat.choose (n - 2) (k - 2) := fun ⟨i, j⟩ hij => by
            have hij_ne : i ≠ j := by
              intro h; subst h
              have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hij).1).2
              have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hij).2).2
              rw [h1] at h2; simp at h2
            let U := (Finset.univ : Finset (Fin n)) \ {i, j}
            have hU_card : U.card = n - 2 := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, Finset.card_pair hij_ne]
            have hbij : (Finset.univ.filter (fun D : Fin n → Bool =>
                (Finset.univ.filter (fun t : Fin n => D t = true)).card = k ∧ D i = true ∧ D j = true)).card =
                (Finset.powersetCard (k - 2) U).card := by
              refine Finset.card_bij (fun D _ => (Finset.univ.filter (fun t : Fin n => D t = true)) \ {i, j}) ?_ ?_ ?_
              · intro D hD
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD
                rw [Finset.mem_powersetCard]
                refine ⟨fun t ht => by simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, U] at ht ⊢; exact ht.2, ?_⟩
                have hpair_sub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ.filter (fun t => D t = true) := by
                  intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                  rcases ht with rfl | rfl <;> simp [hD.2.1, hD.2.2]
                rw [Finset.card_sdiff_of_subset hpair_sub, hD.1, Finset.card_pair hij_ne]
              · intro D₁ hD₁ D₂ hD₂ heq
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD₁ hD₂
                funext t
                by_cases hti : t = i
                · subst hti; rw [hD₁.2.1, hD₂.2.1]
                by_cases htj : t = j
                · subst htj; rw [hD₁.2.2, hD₂.2.2]
                have hiff : D₁ t = true ↔ D₂ t = true := by
                  have := Finset.ext_iff.mp heq t
                  simpa [Finset.mem_sdiff, hti, htj] using this
                cases h1 : D₁ t <;> cases h2 : D₂ t <;> simp [h1, h2] at hiff ⊢
              · intro S hS
                rw [Finset.mem_powersetCard] at hS
                let D : Fin n → Bool := fun t => decide (t ∈ S ∪ {i, j})
                have hdisj : Disjoint S {i, j} := by
                  rw [Finset.disjoint_left]; intro t ht
                  exact (Finset.mem_sdiff.mp (hS.1 ht)).2
                have hfiltD : Finset.univ.filter (fun t : Fin n => D t = true) = S ∪ {i, j} := by
                  ext t; simp [D]
                refine ⟨D, ?_, ?_⟩
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  refine ⟨by rw [hfiltD, Finset.card_union_of_disjoint hdisj, hS.2, Finset.card_pair hij_ne]; omega,
                    by simp [D], by simp [D]⟩
                · rw [hfiltD, Finset.union_sdiff_cancel_right hdisj]
            rw [hbij, Finset.card_powersetCard, hU_card]
          rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_product, smul_eq_mul]
        have hT_F : (T.card : ℝ) * (F_set.card : ℝ) = (n : ℝ) ^ 2 * (A x * (1 - A x)) := by
          have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun i => x i = true)
          have hF_eq : F_set = Finset.univ.filter (fun i : Fin n => ¬x i = true) := by ext i; cases x i <;> simp [F_set]
          rw [← hF_eq, Finset.card_univ, Fintype.card_fin] at htot
          have hF_cast : (F_set.card : ℝ) = (n : ℝ) - (T.card : ℝ) := by
            have h1 : (T.card : ℝ) + (F_set.card : ℝ) = (n : ℝ) := by exact_mod_cast htot
            linarith
          dsimp only [A]; rw [hF_cast]; field_simp [hn_pos.ne']; ring
        -- Binomial identity: n(n-1) C(n-2, k-2) = k(k-1) C(n, k)
        have hbin_id : (n : ℝ) * ((n : ℝ) - 1) * (Nat.choose (n - 2) (k - 2) : ℝ) =
            (k : ℝ) * ((k : ℝ) - 1) * (Nat.choose n k : ℝ) := by
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
          have h1 : (Nat.choose (m + 2) (j + 2) : ℝ) * ((j + 2 : ℕ) : ℝ) =
              ((m + 2 : ℕ) : ℝ) * (Nat.choose (m + 1) (j + 1) : ℝ) := by
            exact_mod_cast (Nat.add_one_mul_choose_eq (m + 1) (j + 1)).symm.trans (by ring)
          have h2 : (Nat.choose (m + 1) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
              ((m + 1 : ℕ) : ℝ) * (Nat.choose m j : ℝ) := by
            exact_mod_cast (Nat.add_one_mul_choose_eq m j).symm.trans (by ring)
          simp only [Nat.add_sub_cancel]; push_cast at h1 h2 ⊢
          calc ((m : ℝ) + 2) * (((m : ℝ) + 2) - 1) * (Nat.choose m j : ℝ)
              = ((m : ℝ) + 2) * (((m : ℝ) + 1) * (Nat.choose m j : ℝ)) := by ring
            _ = ((m : ℝ) + 2) * (Nat.choose (m + 1) (j + 1) : ℝ) * ((j : ℝ) + 1) := by rw [← h2]; ring
            _ = ((Nat.choose (m + 2) (j + 2) : ℝ) * ((j : ℝ) + 2)) * ((j : ℝ) + 1) := by rw [← h1]
            _ = _ := by ring
        have hcast : (∑ y ∈ Sconstᶜ, (subseqCount (List.ofFn x) (List.ofFn y) : ℝ)) ≤
            (T.card : ℝ) * (F_set.card : ℝ) * (Nat.choose (n - 2) (k - 2) : ℝ) := by
          exact_mod_cast hL_le.trans hS_bad_le
        refine hcast.trans_eq ?_
        rw [hT_F]
        have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
        rw [show ((n : ℝ) / ((n : ℝ) - 1)) * (k : ℝ) * ((k : ℝ) - 1) * (A x * (1 - A x)) * (Nat.choose n k : ℝ) =
            ((n : ℝ) * ((k : ℝ) * ((k : ℝ) - 1) * (Nat.choose n k : ℝ)) * (A x * (1 - A x))) / ((n : ℝ) - 1) by ring,
          eq_div_iff hn1_pos.ne']
        calc (n : ℝ) ^ 2 * (A x * (1 - A x)) * (Nat.choose (n - 2) (k - 2) : ℝ) * ((n : ℝ) - 1)
            = (n : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) * (Nat.choose (n - 2) (k - 2) : ℝ)) * (A x * (1 - A x)) := by ring
          _ = (n : ℝ) * ((k : ℝ) * ((k : ℝ) - 1) * (Nat.choose n k : ℝ)) * (A x * (1 - A x)) := by rw [hbin_id]
      -- Average hper_x over P!
      have hmk_eq : mk = ∑ x : Word n, P.pmf x * ∑ y ∈ Sconstᶜ, (fixedLenChannel n k hkn).trans x y := by
        dsimp only [mk, Qk, ProbDist.snd, DMC.joint]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum]
      rw [hmk_eq]
      calc ∑ x : Word n, P.pmf x * ∑ y ∈ Sconstᶜ, (fixedLenChannel n k hkn).trans x y
          ≤ ∑ x : Word n, P.pmf x * (((n : ℝ) / ((n : ℝ) - 1)) * (k : ℝ) * ((k : ℝ) - 1) * (A x * (1 - A x))) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hper_x x) (P.nonneg x)
        _ = ((n : ℝ) / ((n : ℝ) - 1)) * (k : ℝ) * ((k : ℝ) - 1) * b := by
            dsimp only [b]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    -- Entropy bound I_k(P) ≤ H(Qk) ≤ 1 + binaryEntropy mk + (k - 1) * mk!
    have hH_ub : shannonEntropy Qk ≤ 1 + binaryEntropy mk + ((k : ℝ) - 1) * mk := by
      -- Split H(Qk) = ∑_{y ∈ Sconst} negPLogP (Qk y) + ∑_{y ∈ Sconstᶜ} negPLogP (Qk y)
      unfold shannonEntropy
      rw [← Finset.sum_add_sum_compl Sconst]
      -- On Sconst (size 2, total mass 1 - mk): ∑_{y ∈ Sconst} negPLogP(Qk y) ≤ (1 - mk) * log2 2 + negPLogP(1 - mk) = (1 - mk) + negPLogP(1 - mk)
      have hS_card : Sconst.card = 2 := by
        have hne : (fun _ : Fin k => false) ≠ (fun _ : Fin k => true) := fun h => by
          have := congr_fun h ⟨0, by omega⟩; simp at this
        exact Finset.card_pair hne
      have hSc_card : Sconstᶜ.card = 2 ^ k - 2 := by
        rw [Finset.card_compl, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hS_card]
      have hS_mass : ∑ y ∈ Sconst, Qk.pmf y = 1 - mk := by
        have h := Qk.sum_one; rw [← Finset.sum_add_sum_compl Sconst] at h; dsimp [mk]; linarith
      -- General Jensen bound: for any nonempty finset S with ∑_{y ∈ S} q(y) = M, ∑_{y ∈ S} negPLogP(q(y)) ≤ M * log2(|S|) + negPLogP(M)!
      have hjensen : ∀ (S : Finset (Fin k → Bool)), S.Nonempty →
          ∑ y ∈ S, negPLogP (Qk.pmf y) ≤ (∑ y ∈ S, Qk.pmf y) * log2 (S.card : ℝ) + negPLogP (∑ y ∈ S, Qk.pmf y) := by
        intro S hSne
        set M := ∑ y ∈ S, Qk.pmf y
        have hM_nn : 0 ≤ M := Finset.sum_nonneg fun y _ => Qk.nonneg y
        by_cases hM0 : M = 0
        · have hall0 : ∀ y ∈ S, Qk.pmf y = 0 := fun y hy => by
            have := Finset.single_le_sum (fun y' _ => Qk.nonneg y') hy; linarith [Qk.nonneg y]
          rw [hM0, zero_mul, show negPLogP 0 = 0 by simp [negPLogP], add_zero]
          have : ∑ y ∈ S, negPLogP (Qk.pmf y) = 0 := Finset.sum_eq_zero fun y hy => by simp [hall0 y hy, negPLogP]
          linarith
        · have hMp : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
          let R : ProbDist S :=
            { pmf := fun y => Qk.pmf y.1 / M
              nonneg := fun y => div_nonneg (Qk.nonneg y.1) hMp.le
              sum_one := by rw [← Finset.sum_div, Finset.sum_coe_sort, div_self hMp.ne'] }
          haveI : Nonempty S := hSne.to_subtype
          have hR_ub := shannonEntropy_le_log2_card R
          rw [Fintype.card_coe] at hR_ub
          have hH_rel : ∑ y ∈ S, negPLogP (Qk.pmf y) = M * shannonEntropy R + negPLogP M := by
            unfold shannonEntropy
            rw [Finset.mul_sum, ← Finset.sum_coe_sort S]
            have ht : ∀ y : S, negPLogP (Qk.pmf y.1) = R.pmf y * negPLogP M + M * negPLogP (R.pmf y) := fun y => by
              have hq : Qk.pmf y.1 = M * R.pmf y := by dsimp [R]; field_simp [hMp.ne']
              rw [hq, negPLogP_mul_eq hMp.le (R.nonneg y)]
            simp_rw [ht, Finset.sum_add_distrib, ← Finset.sum_mul, R.sum_one, one_mul]; ring
          rw [hH_rel]; nlinarith
      have h1 := hjensen Sconst ⟨fun _ => false, by simp [Sconst]⟩
      rw [hS_mass, hS_card, show (2 : ℕ) = (2 : ℝ) by norm_num, show log2 2 = 1 by simp [log2, div_self (Real.log_pos one_lt_two).ne'], mul_one] at h1
      have h2_le : ∑ y ∈ Sconstᶜ, negPLogP (Qk.pmf y) ≤ mk * (k : ℝ) + negPLogP mk := by
        have hSc_ne : Sconstᶜ.Nonempty := by
          rw [← Finset.card_pos, hSc_card]
          have : 4 ≤ 2 ^ k := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
          omega
        have h2 := hjensen Sconstᶜ hSc_ne
        have hcard_le : log2 (Sconstᶜ.card : ℝ) ≤ (k : ℝ) := by
          have hle_pow : (Sconstᶜ.card : ℝ) ≤ (2 : ℝ) ^ k := by
            have : Sconstᶜ.card ≤ 2 ^ k := by rw [hSc_card]; exact Nat.sub_le _ _
            exact_mod_cast this
          have hpos : (0 : ℝ) < Sconstᶜ.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hSc_ne)
          unfold log2
          have hlog := Real.log_le_log hpos hle_pow
          rw [Real.log_pow] at hlog
          exact (div_le_iff₀ (Real.log_pos one_lt_two)).mpr (by linarith)
        have : mk * log2 (Sconstᶜ.card : ℝ) ≤ mk * (k : ℝ) := mul_le_mul_of_nonneg_left hcard_le hmk_nn
        linarith
      have hbin_eq : negPLogP mk + negPLogP (1 - mk) = binaryEntropy mk := by
        unfold binaryEntropy negPLogP
        by_cases h0 : mk = 0
        · simp [h0, log2]
        by_cases h1' : mk = 1
        · simp [h1', log2]
        have hp : 0 < mk := lt_of_le_of_ne hmk_nn (Ne.symm h0)
        have h1p : 0 < 1 - mk := lt_of_le_of_ne (by linarith) (by intro h; apply h1'; linarith)
        rw [if_neg (not_le.mpr hp), if_neg (not_le.mpr h1p)]
      linarith
    exact ⟨mk, hmk_nn, hmk_le1, hmk_ub, (mutualInfo_le_entropy_snd _).trans hH_ub⟩
  -- Step 3: Choose mk for each k ≥ 2 and sum over k = 1..n!
  choose mk hmk_nn hmk_le1 hmk_ub hIk_le using hIk_ub
  -- Split ∑_{k=1}^n Pk I_k - ∑_{k=1}^n Pk into k = 1 and k ≥ 2
  rw [Fin.sum_univ_succ]
  have hI0' : fixedLenMI P (0 : Fin (n + 1)).1 (Nat.lt_succ_iff.mp (Fin.isLt 0)) = 0 := hI0
  rw [hI0', mul_zero, zero_add, hB_sum]
  -- Extract k = 1 from Fin n (since n ≥ 2)
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
  have hsplit_L : ∑ k : Fin (n' + 2),
      (Nat.choose (n' + 2) k.succ.1 : ℝ) * p ^ k.succ.1 * (1 - p) ^ (n' + 2 - k.succ.1) *
        fixedLenMI P k.succ.1 (Nat.lt_succ_iff.mp k.succ.2) =
      Pk 1 * fixedLenMI P 1 (by omega) +
      ∑ j : Fin (n' + 1), Pk j.succ.succ * fixedLenMI P (j.1 + 2) (by omega) := by
    rw [Fin.sum_univ_succ]; rfl
  have hsplit_R : ∑ k : Fin (n' + 2), Pk k.succ = Pk 1 + ∑ j : Fin (n' + 1), Pk j.succ.succ := by
    rw [Fin.sum_univ_succ]; rfl
  rw [hsplit_L, hsplit_R]
  -- k = 1 term: Pk 1 * (I_1 - 1) ≤ -a_n * Pk 1 * b
  have hk1_term : Pk 1 * fixedLenMI P 1 (by omega) - Pk 1 ≤ -balanceConst (n' + 2) hn * Pk 1 * b := by
    have := mul_le_mul_of_nonneg_left hI1_ub (hPk_nn 1); nlinarith
  -- k ≥ 2 terms: ∑_{j : Fin (n'+1)} Pk (j+2) * (I_{j+2} - 1)
  -- ≤ ∑_{j} Pk (j+2) * (binaryEntropy (mk (j+2)) + (j+1) * mk (j+2))
  -- ≤ (∑ Pk (j+2) mk (j+2)) * (log2 (1/b) + log2 e) + (∑ Pk (j+2)) * b/(e ln 2) + ∑ Pk (j+2) (j+1) mk (j+2)!
  have hk2_sum : ∑ j : Fin (n' + 1), Pk j.succ.succ * fixedLenMI P (j.1 + 2) (by omega) -
      ∑ j : Fin (n' + 1), Pk j.succ.succ ≤
      t ^ 2 * b * (log2 (1 / b) + log2 (Real.exp 1) + 1 / (2 * Real.exp 1 * Real.log 2) + 1 + t) := by
    rw [← Finset.sum_sub_distrib]
    have hstep1 : ∑ j : Fin (n' + 1), (Pk j.succ.succ * fixedLenMI P (j.1 + 2) (by omega) - Pk j.succ.succ) ≤
        ∑ j : Fin (n' + 1), Pk j.succ.succ *
          (mk (j.1 + 2) (by omega) (by omega) * (log2 (1 / b) + log2 (Real.exp 1)) +
           b / (Real.exp 1 * Real.log 2) +
           ((j.1 + 2 : ℕ) - 1 : ℝ) * mk (j.1 + 2) (by omega) (by omega)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have h1 := hIk_le (j.1 + 2) (by omega) (by omega)
      have h2 := binaryEntropy_split_ub (hmk_nn (j.1 + 2) (by omega) (by omega))
        (hmk_le1 (j.1 + 2) (by omega) (by omega)) hb_pos
      have h3 : fixedLenMI P (j.1 + 2) (by omega) - 1 ≤
          mk (j.1 + 2) (by omega) (by omega) * (log2 (1 / b) + log2 (Real.exp 1)) +
          b / (Real.exp 1 * Real.log 2) +
          ((j.1 + 2 : ℕ) - 1 : ℝ) * mk (j.1 + 2) (by omega) (by omega) := by linarith
      have h4 := mul_le_mul_of_nonneg_left h3 (hPk_nn j.succ.succ)
      linarith
    refine hstep1.trans ?_
    simp_rw [mul_add, Finset.sum_add_distrib]
    -- Bound the 3 sums using binom_factorial_moments!
    obtain ⟨hmom2, hmom3⟩ := binom_factorial_moments (n := n' + 2) (by omega) p
    have hsum_k2 : ∑ j : Fin (n' + 1), Pk j.succ.succ * (((j.1 + 2 : ℕ) : ℝ) * (((j.1 + 2 : ℕ) : ℝ) - 1)) =
        ((n' + 2 : ℕ) : ℝ) * (((n' + 2 : ℕ) : ℝ) - 1) * p ^ 2 := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hmom2
      simp only [Fin.val_zero, Nat.cast_zero, zero_mul, mul_zero, zero_add, Fin.val_succ,
        Nat.cast_one, sub_self] at hmom2
      rw [← hmom2]
      refine Finset.sum_congr rfl fun j _ => by simp only [Pk, Fin.val_succ]
    have hsum_k3 : ∑ j : Fin (n' + 1), Pk j.succ.succ * (((j.1 + 2 : ℕ) : ℝ) * (((j.1 + 2 : ℕ) : ℝ) - 1) ^ 2) =
        ((n' + 2 : ℕ) : ℝ) * (((n' + 2 : ℕ) : ℝ) - 1) * p ^ 2 * (1 + (((n' + 2 : ℕ) : ℝ) - 2) * p) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hmom3
      simp only [Fin.val_zero, Nat.cast_zero, zero_mul, mul_zero, zero_add, Fin.val_succ,
        Nat.cast_one, sub_self, zero_pow two_ne_zero] at hmom3
      rw [← hmom3]
      refine Finset.sum_congr rfl fun j _ => by simp only [Pk, Fin.val_succ]
    have hnp : ((n' + 2 : ℕ) : ℝ) * p = t := by dsimp [p]; field_simp [hn_pos.ne']
    have hn1_pos : (0 : ℝ) < ((n' + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
    -- 1. ∑ Pk * mk ≤ t² * b
    have hS1 : ∑ j : Fin (n' + 1), Pk j.succ.succ * mk (j.1 + 2) (by omega) (by omega) ≤ t ^ 2 * b := by
      calc ∑ j : Fin (n' + 1), Pk j.succ.succ * mk (j.1 + 2) (by omega) (by omega)
          ≤ ∑ j : Fin (n' + 1), Pk j.succ.succ *
              ((((n' + 2 : ℕ) : ℝ) / (((n' + 2 : ℕ) : ℝ) - 1)) * ((j.1 + 2 : ℕ) : ℝ) * (((j.1 + 2 : ℕ) : ℝ) - 1) * b) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hmk_ub (j.1 + 2) (by omega) (by omega)) (hPk_nn _)
        _ = ((((n' + 2 : ℕ) : ℝ) / (((n' + 2 : ℕ) : ℝ) - 1)) * b) *
            ∑ j : Fin (n' + 1), Pk j.succ.succ * (((j.1 + 2 : ℕ) : ℝ) * (((j.1 + 2 : ℕ) : ℝ) - 1)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = t ^ 2 * b := by
            rw [hsum_k2]
            have h1 : (((n' + 2 : ℕ) : ℝ) / (((n' + 2 : ℕ) : ℝ) - 1)) * b *
                (((n' + 2 : ℕ) : ℝ) * (((n' + 2 : ℕ) : ℝ) - 1) * p ^ 2) =
                (((n' + 2 : ℕ) : ℝ) * p) ^ 2 * b := by field_simp [hn1_pos.ne']
            rw [h1, hnp]
    -- 2. ∑ Pk ≤ t² / 2 (since 2 ≤ k(k-1) for k ≥ 2)
    have hS2 : ∑ j : Fin (n' + 1), Pk j.succ.succ ≤ t ^ 2 / 2 := by
      have h2le : 2 * ∑ j : Fin (n' + 1), Pk j.succ.succ ≤
          ∑ j : Fin (n' + 1), Pk j.succ.succ * (((j.1 + 2 : ℕ) : ℝ) * (((j.1 + 2 : ℕ) : ℝ) - 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have hge2 : (2 : ℝ) ≤ ((j.1 + 2 : ℕ) : ℝ) * (((j.1 + 2 : ℕ) : ℝ) - 1) := by
          push_cast; nlinarith
        nlinarith [hPk_nn j.succ.succ]
      rw [hsum_k2] at h2le
      have hlt : ((n' + 2 : ℕ) : ℝ) * (((n' + 2 : ℕ) : ℝ) - 1) * p ^ 2 ≤ t ^ 2 := by
        have h1 : (((n' + 2 : ℕ) : ℝ) - 1) ≤ ((n' + 2 : ℕ) : ℝ) := by linarith
        have h2 : ((n' + 2 : ℕ) : ℝ) * (((n' + 2 : ℕ) : ℝ) - 1) * p ^ 2 ≤ (((n' + 2 : ℕ) : ℝ) * p) ^ 2 := by
          nlinarith [sq_nonneg p]
        rwa [hnp] at h2
      linarith
    -- 3. ∑ Pk * (k - 1) * mk ≤ (t² + t³) * b
    have hS3 : ∑ j : Fin (n' + 1), Pk j.succ.succ * ((((j.1 + 2 : ℕ) : ℝ) - 1) * mk (j.1 + 2) (by omega) (by omega)) ≤
        (t ^ 2 + t ^ 3) * b := by
      calc ∑ j : Fin (n' + 1), Pk j.succ.succ * ((((j.1 + 2 : ℕ) : ℝ) - 1) * mk (j.1 + 2) (by omega) (by omega))
          ≤ ∑ j : Fin (n' + 1), Pk j.succ.succ * ((((j.1 + 2 : ℕ) : ℝ) - 1) *
              ((((n' + 2 : ℕ) : ℝ) / (((n' + 2 : ℕ) : ℝ) - 1)) * ((j.1 + 2 : ℕ) : ℝ) * (((j.1 + 2 : ℕ) : ℝ) - 1) * b)) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hmk_ub (j.1 + 2) (by omega) (by omega)) (by push_cast; linarith)) (hPk_nn _)
        _ = ((((n' + 2 : ℕ) : ℝ) / (((n' + 2 : ℕ) : ℝ) - 1)) * b) *
            ∑ j : Fin (n' + 1), Pk j.succ.succ * (((j.1 + 2 : ℕ) : ℝ) * (((j.1 + 2 : ℕ) : ℝ) - 1) ^ 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = t ^ 2 * b * (1 + (((n' + 2 : ℕ) : ℝ) - 2) * p) := by
            rw [hsum_k3]
            have h1 : (((n' + 2 : ℕ) : ℝ) / (((n' + 2 : ℕ) : ℝ) - 1)) * b *
                (((n' + 2 : ℕ) : ℝ) * (((n' + 2 : ℕ) : ℝ) - 1) * p ^ 2 * (1 + (((n' + 2 : ℕ) : ℝ) - 2) * p)) =
                (((n' + 2 : ℕ) : ℝ) * p) ^ 2 * b * (1 + (((n' + 2 : ℕ) : ℝ) - 2) * p) := by field_simp [hn1_pos.ne']
            rw [h1, hnp]
        _ ≤ (t ^ 2 + t ^ 3) * b := by
            have hle : (((n' + 2 : ℕ) : ℝ) - 2) * p ≤ t := by
              have : 0 ≤ 2 * p := by linarith
              linarith [hnp]
            have hmul : t ^ 2 * b * (1 + (((n' + 2 : ℕ) : ℝ) - 2) * p) ≤ t ^ 2 * b * (1 + t) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            linarith
    -- Combine the 3 bounds! Note log2 (1/b) + log2 e > 0 because b ≤ 1/4 < 1!
    have hb_le1 : b ≤ 1 := by
      have : ∀ x : Word (n' + 2), A x * (1 - A x) ≤ 1 := fun x => by nlinarith [(hA_bounds x).1, (hA_bounds x).2]
      calc b ≤ ∑ x, P.pmf x * 1 := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (this x) (P.nonneg x)
        _ = 1 := by simp [P.sum_one]
    have hlog_nn : 0 ≤ log2 (1 / b) + log2 (Real.exp 1) := by
      unfold log2
      have h1 : 0 ≤ Real.log (1 / b) := Real.log_nonneg ((one_le_div hb_pos).mpr hb_le1)
      have h2 : 0 ≤ Real.log (Real.exp 1) := by rw [Real.log_exp]; norm_num
      exact add_nonneg (div_nonneg h1 (Real.log_pos one_lt_two).le) (div_nonneg h2 (Real.log_pos one_lt_two).le)
    have hT1 : ∑ j : Fin (n' + 1), Pk j.succ.succ * (mk (j.1 + 2) (by omega) (by omega) * (log2 (1 / b) + log2 (Real.exp 1))) ≤
        t ^ 2 * b * (log2 (1 / b) + log2 (Real.exp 1)) := by
      have hrew : ∑ j : Fin (n' + 1), Pk j.succ.succ * (mk (j.1 + 2) (by omega) (by omega) * (log2 (1 / b) + log2 (Real.exp 1))) =
          (∑ j : Fin (n' + 1), Pk j.succ.succ * mk (j.1 + 2) (by omega) (by omega)) * (log2 (1 / b) + log2 (Real.exp 1)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hrew]; exact mul_le_mul_of_nonneg_right hS1 hlog_nn
    have hT2 : ∑ j : Fin (n' + 1), Pk j.succ.succ * (b / (Real.exp 1 * Real.log 2)) ≤
        t ^ 2 * b * (1 / (2 * Real.exp 1 * Real.log 2)) := by
      rw [← Finset.sum_mul]
      have hmul := mul_le_mul_of_nonneg_right hS2 (by positivity : 0 ≤ b / (Real.exp 1 * Real.log 2))
      linarith [show t ^ 2 / 2 * (b / (Real.exp 1 * Real.log 2)) = t ^ 2 * b * (1 / (2 * Real.exp 1 * Real.log 2)) by ring]
    have hT1_split : ∑ j : Fin (n' + 1), Pk j.succ.succ * (mk (j.1 + 2) (by omega) (by omega) * log2 (1 / b)) +
        ∑ j : Fin (n' + 1), Pk j.succ.succ * (mk (j.1 + 2) (by omega) (by omega) * log2 (Real.exp 1)) =
        ∑ j : Fin (n' + 1), Pk j.succ.succ * (mk (j.1 + 2) (by omega) (by omega) * (log2 (1 / b) + log2 (Real.exp 1))) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  -- Step 4: Bernoulli's inequality Pk 1 = t * (1 - t/n)^{n-1} ≥ t * (1 - t), hence -a_n Pk 1 b ≤ -a_n t b + a_n t² b ≤ -a_n t b + (9/2) t² b!
  have hP1_lb : t * (1 - t) ≤ Pk 1 := by
    have h1 : Pk 1 = t * (1 - p) ^ (n' + 1) := by
      simp only [Pk, Fin.val_one, Nat.choose_one_right, pow_one, show n' + 2 - 1 = n' + 1 by omega]
      dsimp [p]; field_simp [hn_pos.ne']
    rw [h1]
    have hbern : 1 - ((n' + 1 : ℕ) : ℝ) * p ≤ (1 - p) ^ (n' + 1) := by
      have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -p by linarith) (n' + 1)
      rw [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at h
      exact h
    have hnp_le : ((n' + 1 : ℕ) : ℝ) * p ≤ t := by
      dsimp [p]; rw [mul_div_assoc', div_le_iff₀ hn_pos]; push_cast; nlinarith
    nlinarith
  have han_ub : balanceConst (n' + 2) hn ≤ 9 / 2 := balanceConst_le_nine_halves hn
  have hcomb : (Pk 1 * fixedLenMI P 1 (by omega) + ∑ j : Fin (n' + 1), Pk j.succ.succ * fixedLenMI P (j.1 + 2) (by omega)) -
      (Pk 1 + ∑ j : Fin (n' + 1), Pk j.succ.succ) ≤
      t ^ 2 * (b * (log2 (1 / b) + (M_prime - balanceConst (n' + 2) hn / t))) := by
    have h1 : -balanceConst (n' + 2) hn * Pk 1 * b ≤ -balanceConst (n' + 2) hn * t * b + (9 / 2) * t ^ 2 * b := by
      have h4 : 0 ≤ balanceConst (n' + 2) hn := by linarith [balanceConst_ge_four hn]
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP1_lb h4) hb_pos.le
      have h3 : balanceConst (n' + 2) hn * (t ^ 2 * b) ≤ (9 / 2) * (t ^ 2 * b) :=
        mul_le_mul_of_nonneg_right han_ub (by positivity)
      linarith [show balanceConst (n' + 2) hn * (t * (1 - t)) * b =
          balanceConst (n' + 2) hn * t * b - balanceConst (n' + 2) hn * (t ^ 2 * b) by ring]
    have h2 : t ^ 2 * (b * (log2 (1 / b) + (M_prime - balanceConst (n' + 2) hn / t))) =
        -balanceConst (n' + 2) hn * t * b + (9 / 2) * t ^ 2 * b +
        t ^ 2 * b * (log2 (1 / b) + log2 (Real.exp 1) + 1 / (2 * Real.exp 1 * Real.log 2) + 1 + 1 / 2) := by
      unfold M_prime; field_simp [ht0.ne']; ring
    have h3 : t ^ 2 * b * t ≤ t ^ 2 * b * (1 / 2) := mul_le_mul_of_nonneg_left ht1 (by positivity)
    linarith
  refine hcomb.trans ?_
  have hmax := max_b_log2_ub (b := b) (θ := M_prime - balanceConst (n' + 2) hn / t) hb_pos
  have hmul := mul_le_mul_of_nonneg_left hmax (sq_nonneg t)
  refine hmul.trans_eq ?_
  unfold C_small
  rw [show (2 : ℝ) ^ (M_prime - balanceConst (n' + 2) hn / t) =
      (2 : ℝ) ^ M_prime * (2 : ℝ) ^ (-balanceConst (n' + 2) hn / t) by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring]
  ring

/-! ### Part 3: Uniform limit and growing-block midpoint concavity (eq. (704)) -/

/-- Taylor bounds on `B_n(u / n) = 1 - (1 - u / n)^n` for `n ≥ 2` and `u ∈ [0, 1/2]`. -/
lemma B_const_taylor_bounds {n : ℕ} (hn : 2 ≤ n) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    u - ((n : ℝ) - 1) / (2 * (n : ℝ)) * u ^ 2 ≤ B_const n (u / (n : ℝ)) ∧
    B_const n (u / (n : ℝ)) ≤ u - ((n : ℝ) - 1) / (2 * (n : ℝ)) * u ^ 2 + u ^ 3 / 6 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set p : ℝ := u / (n : ℝ)
  have hp0 : 0 ≤ p := div_nonneg hu0 hn_pos.le
  have hp1 : p ≤ 1 := (div_le_one hn_pos).mpr (by have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith)
  have hpoly : ∀ k : ℕ,
      1 - (k : ℝ) * p + (k : ℝ) * ((k : ℝ) - 1) / 2 * p ^ 2 -
        (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 * p ^ 3 ≤ (1 - p) ^ k ∧
      (1 - p) ^ k ≤ 1 - (k : ℝ) * p + (k : ℝ) * ((k : ℝ) - 1) / 2 * p ^ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ (1 - p) k]
      have h1mp : 0 ≤ 1 - p := by linarith
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hkk1 : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
        cases k with
        | zero => simp
        | succ m => push_cast; nlinarith
      have hkk2 : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
        cases k with
        | zero => simp
        | succ m =>
          cases m with
          | zero => simp
          | succ m' =>
            push_cast
            have hm' : (0 : ℝ) ≤ (m' : ℝ) := Nat.cast_nonneg m'
            exact mul_nonneg (by nlinarith) (by linarith)
      constructor
      · have hmul := mul_le_mul_of_nonneg_right ih.1 h1mp
        have hrem : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 * p ^ 4 := by positivity
        push_cast
        linarith [show (1 - (k : ℝ) * p + (k : ℝ) * ((k : ℝ) - 1) / 2 * p ^ 2 -
              (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 * p ^ 3) * (1 - p) =
            1 - ((k : ℝ) + 1) * p + ((k : ℝ) + 1) * (((k : ℝ) + 1) - 1) / 2 * p ^ 2 -
              ((k : ℝ) + 1) * (((k : ℝ) + 1) - 1) * (((k : ℝ) + 1) - 2) / 6 * p ^ 3 +
              (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 * p ^ 4 by ring]
      · have hmul := mul_le_mul_of_nonneg_right ih.2 h1mp
        have hrem : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 * p ^ 3 := by positivity
        push_cast
        linarith [show (1 - (k : ℝ) * p + (k : ℝ) * ((k : ℝ) - 1) / 2 * p ^ 2) * (1 - p) =
            1 - ((k : ℝ) + 1) * p + ((k : ℝ) + 1) * (((k : ℝ) + 1) - 1) / 2 * p ^ 2 -
              (k : ℝ) * ((k : ℝ) - 1) / 2 * p ^ 3 by ring]
  obtain ⟨hlo, hhi⟩ := hpoly n
  have hnp : (n : ℝ) * p = u := by dsimp [p]; field_simp [hn_pos.ne']
  have hquad : (n : ℝ) * ((n : ℝ) - 1) / 2 * p ^ 2 = ((n : ℝ) - 1) / (2 * (n : ℝ)) * u ^ 2 := by
    dsimp [p]; field_simp [hn_pos.ne']
  have hcub : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 * p ^ 3 ≤ u ^ 3 / 6 := by
    have h1 : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) ≤ (n : ℝ) ^ 3 := by
      have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
      nlinarith
    have h2 : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 * p ^ 3 ≤ (n : ℝ) ^ 3 / 6 * p ^ 3 := by
      have : 0 ≤ p ^ 3 / 6 := by positivity
      nlinarith
    have h3 : (n : ℝ) ^ 3 / 6 * p ^ 3 = u ^ 3 / 6 := by
      calc (n : ℝ) ^ 3 / 6 * p ^ 3 = ((n : ℝ) * p) ^ 3 / 6 := by ring
        _ = u ^ 3 / 6 := by rw [hnp]
    linarith
  unfold B_const
  rw [hnp, hquad] at hlo hhi
  constructor <;> linarith

/-- Constant-word codebook achieves `B_const n p ≤ J n p`. -/
lemma B_const_le_J {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    B_const n p ≤ J n p := by
  let Pconst : ProbDist (Word n) :=
    { pmf := fun x => if x = (fun _ => false) ∨ x = (fun _ => true) then 1 / 2 else 0
      nonneg := fun x => by split_ifs <;> norm_num
      sum_one := by
        have hne : (fun _ : Fin n => false) ≠ (fun _ : Fin n => true) := fun h => by
          have := congr_fun h ⟨0, by omega⟩; simp at this
        rw [← Finset.sum_subset (Finset.subset_univ ({fun _ => false, fun _ => true} : Finset (Word n)))]
        · rw [Finset.sum_pair hne]; simp; norm_num
        · intro x _ hx; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          simp [hx.1, hx.2] }
  refine le_trans ?_ (deletionChannelMI_le_J hp0 hp1 n Pconst)
  rw [bernstein_decomp hp0 hp1 Pconst]
  -- For every k ≥ 1, fixedLenMI Pconst k = 1!
  have hIk : ∀ k : Fin n, fixedLenMI Pconst (k.1 + 1) (by omega) = 1 := fun k => by
    unfold fixedLenMI
    rw [mutualInfo_eq_entropy_output_sub]
    have hne : (fun _ : Fin (k.1 + 1) => false) ≠ (fun _ : Fin (k.1 + 1) => true) := fun h => by
      have := congr_fun h ⟨0, by omega⟩; simp at this
    have htrans_f : ∀ y : Fin (k.1 + 1) → Bool,
        (fixedLenChannel n (k.1 + 1) (by omega)).trans (fun _ => false) y = if y = (fun _ => false) then 1 else 0 := fun y => by
      simp only [fixedLenChannel]
      have hck : (0 : ℝ) < Nat.choose n (k.1 + 1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      by_cases hy : y = fun _ => false
      · subst hy
        have hcnt : subseqCount (List.ofFn (fun _ : Fin n => false)) (List.ofFn (fun _ : Fin (k.1 + 1) => false)) = Nat.choose n (k.1 + 1) := by
          rw [subseqCount_eq_card_masks]
          have hfilt : Finset.univ.filter (fun D : Fin n → Bool => applyMask (fun _ : Fin n => false) D = List.ofFn (fun _ : Fin (k.1 + 1) => false)) =
              Finset.univ.filter (fun D : Fin n → Bool => (Finset.univ.filter (fun i : Fin n => D i = true)).card = k.1 + 1) := by
            ext D; simp only [Finset.mem_filter, Finset.mem_univ, true_and, applyMask_const, List.ofFn_const]
            constructor
            · intro h; simpa using congr_arg List.length h
            · intro h; rw [h]
          rw [hfilt]
          let e : (Fin n → Bool) ≃ Finset (Fin n) :=
            ⟨fun D => Finset.univ.filter (fun i => D i = true), fun S i => decide (i ∈ S),
             fun D => by funext i; cases h : D i <;> simp [h], fun S => by ext i; simp⟩
          have h1 : (Finset.univ.filter (fun D : Fin n → Bool => (Finset.univ.filter (fun i : Fin n => D i = true)).card = k.1 + 1)).card =
              (Finset.powersetCard (k.1 + 1) (Finset.univ : Finset (Fin n))).card :=
            Finset.card_bij (fun D _ => e D)
              (fun D hD => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hD).2⟩)
              (fun _ _ _ _ h => e.injective h)
              (fun S hS => ⟨e.symm S, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (congr_arg Finset.card (e.apply_symm_apply S)).trans (Finset.mem_powersetCard.mp hS).2⟩, e.apply_symm_apply S⟩)
          rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        rw [if_pos rfl, hcnt, div_self hck.ne']
      · rw [if_neg hy, subseqCount_const_ne false hy]; simp
    have htrans_t : ∀ y : Fin (k.1 + 1) → Bool,
        (fixedLenChannel n (k.1 + 1) (by omega)).trans (fun _ => true) y = if y = (fun _ => true) then 1 else 0 := fun y => by
      simp only [fixedLenChannel]
      have hck : (0 : ℝ) < Nat.choose n (k.1 + 1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      by_cases hy : y = fun _ => true
      · subst hy
        have hcnt : subseqCount (List.ofFn (fun _ : Fin n => true)) (List.ofFn (fun _ : Fin (k.1 + 1) => true)) = Nat.choose n (k.1 + 1) := by
          rw [subseqCount_eq_card_masks]
          have hfilt : Finset.univ.filter (fun D : Fin n → Bool => applyMask (fun _ : Fin n => true) D = List.ofFn (fun _ : Fin (k.1 + 1) => true)) =
              Finset.univ.filter (fun D : Fin n → Bool => (Finset.univ.filter (fun i : Fin n => D i = true)).card = k.1 + 1) := by
            ext D; simp only [Finset.mem_filter, Finset.mem_univ, true_and, applyMask_const, List.ofFn_const]
            constructor
            · intro h; simpa using congr_arg List.length h
            · intro h; rw [h]
          rw [hfilt]
          let e : (Fin n → Bool) ≃ Finset (Fin n) :=
            ⟨fun D => Finset.univ.filter (fun i => D i = true), fun S i => decide (i ∈ S),
             fun D => by funext i; cases h : D i <;> simp [h], fun S => by ext i; simp⟩
          have h1 : (Finset.univ.filter (fun D : Fin n → Bool => (Finset.univ.filter (fun i : Fin n => D i = true)).card = k.1 + 1)).card =
              (Finset.powersetCard (k.1 + 1) (Finset.univ : Finset (Fin n))).card :=
            Finset.card_bij (fun D _ => e D)
              (fun D hD => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hD).2⟩)
              (fun _ _ _ _ h => e.injective h)
              (fun S hS => ⟨e.symm S, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (congr_arg Finset.card (e.apply_symm_apply S)).trans (Finset.mem_powersetCard.mp hS).2⟩, e.apply_symm_apply S⟩)
          rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        rw [if_pos rfl, hcnt, div_self hck.ne']
      · rw [if_neg hy, subseqCount_const_ne true hy]; simp
    have hne_n : (fun _ : Fin n => false) ≠ (fun _ : Fin n => true) := fun h => by
      have := congr_fun h ⟨0, by omega⟩; simp at this
    have hsnd : ∀ y : Fin (k.1 + 1) → Bool,
        ((fixedLenChannel n (k.1 + 1) (by omega)).joint Pconst).snd.pmf y =
        if y = (fun _ => false) ∨ y = (fun _ => true) then 1 / 2 else 0 := fun y => by
      simp only [ProbDist.snd, DMC.joint]
      rw [← Finset.sum_subset (Finset.subset_univ ({fun _ => false, fun _ => true} : Finset (Word n)))]
      · rw [Finset.sum_pair hne_n, htrans_f y, htrans_t y]
        simp only [Pconst, true_or, or_true, ↓reduceIte]
        by_cases h1 : y = fun _ => false
        · subst h1; simp [hne]
        · by_cases h2 : y = fun _ => true
          · subst h2; simp [h1]
          · simp [h1, h2]
      · intro x _ hx; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        simp [Pconst, hx.1, hx.2]
    have hH_snd : shannonEntropy ((fixedLenChannel n (k.1 + 1) (by omega)).joint Pconst).snd = 1 := by
      unfold shannonEntropy
      rw [← Finset.sum_subset (Finset.subset_univ ({fun _ => false, fun _ => true} : Finset (Fin (k.1 + 1) → Bool)))]
      · rw [Finset.sum_pair hne, hsnd, hsnd]
        simp only [true_or, or_true, ↓reduceIte, negPLogP, log2, show ¬((1 / 2 : ℝ) ≤ 0) by norm_num]
        rw [one_div, Real.log_inv]; field_simp [(Real.log_pos one_lt_two).ne']; ring
      · intro y _ hy; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        rw [hsnd]; simp [hy.1, hy.2, negPLogP]
    have hH_cond : ∑ x : Word n, Pconst.pmf x * ∑ y : Fin (k.1 + 1) → Bool,
        negPLogP ((fixedLenChannel n (k.1 + 1) (by omega)).trans x y) = 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ ({fun _ => false, fun _ => true} : Finset (Word n)))]
      · rw [Finset.sum_pair hne_n]
        have hf0 : ∑ y, negPLogP ((fixedLenChannel n (k.1 + 1) (by omega)).trans (fun _ => false) y) = 0 :=
          Finset.sum_eq_zero fun y _ => by rw [htrans_f y]; split_ifs <;> simp [negPLogP, log2]
        have ht0 : ∑ y, negPLogP ((fixedLenChannel n (k.1 + 1) (by omega)).trans (fun _ => true) y) = 0 :=
          Finset.sum_eq_zero fun y _ => by rw [htrans_t y]; split_ifs <;> simp [negPLogP, log2]
        rw [hf0, ht0]; ring
      · intro x _ hx; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        simp [Pconst, hx.1, hx.2]
    rw [hH_snd, hH_cond, sub_zero]
  rw [Fin.sum_univ_succ]
  have hI0 : fixedLenMI Pconst 0 (Nat.zero_le n) = 0 := by
    unfold fixedLenMI
    have h1 := mutualInfo_le_entropy_snd ((fixedLenChannel n 0 (Nat.zero_le n)).joint Pconst)
    have h2 := shannonEntropy_le_log2_card ((fixedLenChannel n 0 (Nat.zero_le n)).joint Pconst).snd
    have hcard : Fintype.card (Fin 0 → Bool) = 1 := by simp
    rw [hcard, Nat.cast_one, show log2 1 = 0 by simp [log2]] at h2
    exact le_antisymm (h1.trans h2) (mutualInfo_nonneg _)
  have hI0' : fixedLenMI Pconst (0 : Fin (n + 1)).1 (Nat.lt_succ_iff.mp (Fin.isLt 0)) = 0 := hI0
  rw [hI0', mul_zero, zero_add]
  have hsum : ∑ k : Fin n, (Nat.choose n (k.1 + 1) : ℝ) * p ^ (k.1 + 1) * (1 - p) ^ (n - (k.1 + 1)) *
      fixedLenMI Pconst (k.1 + 1) (by omega) = B_const n p := by
    simp_rw [hIk, mul_one]
    have htot := add_pow p (1 - p) n
    rw [add_sub_cancel, one_pow] at htot
    have hsum_all : ∑ k : Fin (n + 1), (Nat.choose n k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (n - k.1) = 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k))]
      calc ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)
          = ∑ k ∈ Finset.range (n + 1), p ^ k * (1 - p) ^ (n - k) * (Nat.choose n k : ℝ) :=
            Finset.sum_congr rfl fun k _ => by ring
        _ = 1 := htot.symm
    rw [Fin.sum_univ_succ] at hsum_all
    simp only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero, Fin.val_succ] at hsum_all
    unfold B_const; linarith
  exact hsum.ge

/-- **Theorem 7, Part 3 (`thm:small-survival`, Growing-Block Midpoint Concavity, eq. (704)):**
For every `n ≥ 2` and every `t ∈ (0, 1/8]`,
`2 J_n(t / n) - J_n(2 t / n) ≥ t² / 4`.
Moreover, `J_n(t / n) / t → 1` as `t ↓ 0` uniformly over `n ≥ 2`. -/
theorem thm_small_survival_midpoint :
    (∀ (n : ℕ) (hn : 2 ≤ n) (t : ℝ), 0 < t → t ≤ 1 / 8 →
      t ^ 2 / 4 ≤ 2 * J n (t / (n : ℝ)) - J n (2 * t / (n : ℝ))) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ (n : ℕ), 2 ≤ n → ∀ t : ℝ, 0 < t → t < δ →
      |J n (t / (n : ℝ)) / t - 1| < ε) := by
  have hC_lt : C_small < 112 := small_survival_constants.2.2
  have hC_nn : 0 ≤ C_small := by unfold C_small; positivity
  constructor
  · intro n hn t ht0 ht1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hB1 := (B_const_taylor_bounds hn ht0.le (by linarith)).1
    have hB2 := (B_const_taylor_bounds hn (by linarith : 0 ≤ 2 * t) (by linarith)).2
    have hJ1 : B_const n (t / (n : ℝ)) ≤ J n (t / (n : ℝ)) :=
      B_const_le_J (by omega) (div_nonneg ht0.le hn_pos.le)
        ((div_le_one hn_pos).mpr (by have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith))
    have hJ2 := thm_small_survival_upper hn (by linarith : 0 < 2 * t) (by linarith : 2 * t ≤ 1 / 2)
    have han_ge4 : 4 ≤ balanceConst n hn := balanceConst_ge_four hn
    have hpow_le : (2 : ℝ) ^ (-balanceConst n hn / (2 * t)) ≤ (2 : ℝ) ^ (-16 : ℤ) := by
      have hexp : -balanceConst n hn / (2 * t) ≤ (-16 : ℝ) := by
        have h1 : 16 ≤ 2 / t := by rw [le_div_iff₀ ht0]; linarith
        have h2 : 2 / t ≤ balanceConst n hn / (2 * t) := by
          rw [div_le_div_iff₀ ht0 (by linarith)]; nlinarith
        have h3 : -balanceConst n hn / (2 * t) = -(balanceConst n hn / (2 * t)) := by ring
        linarith
      calc (2 : ℝ) ^ (-balanceConst n hn / (2 * t))
          ≤ (2 : ℝ) ^ (-16 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hexp
        _ = (2 : ℝ) ^ (-16 : ℤ) := by norm_cast
    have hC_pow : 4 * C_small * (2 : ℝ) ^ (-balanceConst n hn / (2 * t)) ≤ 1 / 12 := by
      have h1 : 4 * C_small * (2 : ℝ) ^ (-balanceConst n hn / (2 * t)) ≤ 4 * 112 * (2 : ℝ) ^ (-16 : ℤ) := by
        have : 0 ≤ (2 : ℝ) ^ (-balanceConst n hn / (2 * t)) := (Real.rpow_pos_of_pos (by norm_num) _).le
        nlinarith
      have h2 : (4 : ℝ) * 112 * (2 : ℝ) ^ (-16 : ℤ) < 1 / 12 := by norm_num
      linarith
    have hn_ratio : (1 / 2 : ℝ) ≤ ((n : ℝ) - 1) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]; have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
    have hmain : 2 * B_const n (t / (n : ℝ)) - B_const n (2 * t / (n : ℝ)) ≥
        (((n : ℝ) - 1) / (n : ℝ) - 4 / 3 * t) * t ^ 2 := by
      linarith [show (2 * t) ^ 3 / 6 = 4 / 3 * t * t ^ 2 by ring,
                show 2 * (t - ((n : ℝ) - 1) / (2 * (n : ℝ)) * t ^ 2) -
                  (2 * t - ((n : ℝ) - 1) / (2 * (n : ℝ)) * (2 * t) ^ 2 + (2 * t) ^ 3 / 6) =
                  (((n : ℝ) - 1) / (n : ℝ) - 4 / 3 * t) * t ^ 2 by ring]
    have hJ2_err : J n (2 * t / (n : ℝ)) - B_const n (2 * t / (n : ℝ)) ≤ (1 / 12) * t ^ 2 := by
      calc J n (2 * t / (n : ℝ)) - B_const n (2 * t / (n : ℝ))
          ≤ C_small * (2 * t) ^ 2 * (2 : ℝ) ^ (-balanceConst n hn / (2 * t)) := hJ2
        _ = (4 * C_small * (2 : ℝ) ^ (-balanceConst n hn / (2 * t))) * t ^ 2 := by ring
        _ ≤ (1 / 12) * t ^ 2 := mul_le_mul_of_nonneg_right hC_pow (sq_nonneg t)
    have hcoef : (1 / 4 : ℝ) ≤ ((n : ℝ) - 1) / (n : ℝ) - 4 / 3 * t - 1 / 12 := by linarith
    nlinarith [sq_nonneg t]
  · -- Uniform limit J_n(t/n) / t → 1 as t ↓ 0 uniformly over n ≥ 2!
    intro ε hε
    let δ : ℝ := min (1 / 2) (min ε (ε / 112))
    have hδ : 0 < δ := lt_min (by norm_num) (lt_min hε (div_pos hε (by norm_num)))
    refine ⟨δ, hδ, fun n hn t ht0 htδ => ?_⟩
    have ht_half : t ≤ 1 / 2 := (htδ.le).trans (min_le_left _ _)
    have ht_eps : t < ε := lt_of_lt_of_le htδ ((min_le_right _ _).trans (min_le_left _ _))
    have ht_112 : 112 * t < ε := by
      have := lt_of_lt_of_le htδ ((min_le_right _ _).trans (min_le_right _ _))
      rwa [lt_div_iff₀ (by norm_num : (0 : ℝ) < 112), mul_comm] at this
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hB := B_const_taylor_bounds hn ht0.le ht_half
    have hJ_lo : B_const n (t / (n : ℝ)) ≤ J n (t / (n : ℝ)) :=
      B_const_le_J (by omega) (div_nonneg ht0.le hn_pos.le)
        ((div_le_one hn_pos).mpr (by have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith))
    have hJ_hi := thm_small_survival_upper hn ht0 ht_half
    have hpow_le1 : (2 : ℝ) ^ (-balanceConst n hn / t) ≤ 1 := by
      have hexp : -balanceConst n hn / t ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (by linarith [balanceConst_ge_four hn]) ht0.le
      simpa [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le one_le_two hexp
    have hrat_le1 : ((n : ℝ) - 1) / (2 * (n : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hlo_div : 1 - t / 2 ≤ J n (t / (n : ℝ)) / t := by
      rw [le_div_iff₀ ht0]
      nlinarith [sq_nonneg t]
    have hhi_div : J n (t / (n : ℝ)) / t ≤ 1 + 112 * t := by
      rw [div_le_iff₀ ht0]
      have h1 : B_const n (t / (n : ℝ)) ≤ t := by
        have : ((n : ℝ) - 1) / (2 * (n : ℝ)) ≥ 1 / 4 := by
          rw [ge_iff_le, div_le_div_iff₀ (by norm_num) (by positivity)]
          have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
        nlinarith [sq_nonneg t]
      have h2 : C_small * t ^ 2 * (2 : ℝ) ^ (-balanceConst n hn / t) ≤ 112 * t ^ 2 := by
        have hct : 0 ≤ C_small * t ^ 2 := by positivity
        nlinarith [sq_nonneg t]
      nlinarith
    rw [abs_lt]; constructor <;> linarith

end InfoTheory.PaperProofs.DeletionChannelCapacityBounds
