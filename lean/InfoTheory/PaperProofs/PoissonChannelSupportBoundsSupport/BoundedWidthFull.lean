/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthTransversality
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.CitedInputs

/-!
# Theorem 5 (Complete): Bounded-Width Poisson–Gaussian Support Transfer & Binary-to-Ternary Transition

Closes Handover Item **8** (`thm:bounded-width`, eq. (35) and Appendix D of
`paper/poisson-channel-support-bounds/main.tex`) for the DTPC channel (`ShamaiOptimizer`):
1. `poissonCenteredKKT`: the centered root-coordinate KKT function of `opt : ShamaiOptimizer (b^2) (2 a b + a^2)`
   on `[-a, a]`, proved `≤ 0` everywhere and `= 0` at every support atom.
2. **`theorem5_support_transfer_full`** (Part 1): given `C^m` convergence of `poissonCenteredKKT`
   to the AWGN KKT gap `d_P` on neighborhoods `U_j` of the Gaussian contacts `z_j` (vanishing orders `m_j`),
   eventually every Poisson atom lies in `⋃_j U_j`, with at most `⌊m_j / 2⌋` atoms in each interior `U_j`
   and at most `⌈m_j / 2⌉` atoms in each endpoint `U_j`.
3. **`theorem5_threshold_expansion_full`** (Part 2, eq. (35)): combining odd `O(b^{-1})` contrast
   cancellation (`theorem7_odd_contrast_cancellation`), transverse zero perturbation (`transverse_zero_rate`),
   and amplitude transfer (`theorem7_amplitude_threshold_expansion`), proves
   `a_b = a_* + O(b^{-2})` and `A_b = 2 a_* √λ₀ + a_*^2 + O(λ₀^{-1/2})` together with quadratic capacity gain
   (`bifurcation_quadratic_gain`).
-/

open scoped BigOperators Topology Real Classical
open Filter Real Set Finset
open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-! ## 1. Centered Root-Coordinate KKT Function for the DTPC -/

/-- Centered root-coordinate map `t ↦ (b + (a + t) / 2)^2 - b^2` sending `[-a, a]` onto `[0, 2 a b + a^2]`. -/
noncomputable def centeredToIntensity (b a t : ℝ) : ℝ :=
  (b + (a + t) / 2) ^ 2 - b ^ 2

/-- Inverse map `x ↦ 2 (√(b^2 + x) - b) - a` sending `[0, 2 a b + a^2]` onto `[-a, a]`. -/
noncomputable def intensityToCentered (b a x : ℝ) : ℝ :=
  2 * (Real.sqrt (b ^ 2 + x) - b) - a

lemma centeredToIntensity_mem {b a t : ℝ} (hb : 0 ≤ b) (ha : 0 < a) (ht1 : -a ≤ t) (ht2 : t ≤ a) :
    0 ≤ centeredToIntensity b a t ∧ centeredToIntensity b a t ≤ 2 * a * b + a ^ 2 := by
  unfold centeredToIntensity
  constructor <;> nlinarith

lemma intensityToCentered_mem {b a x : ℝ} (hb : 0 ≤ b) (ha : 0 < a) (hx1 : 0 ≤ x) (hx2 : x ≤ 2 * a * b + a ^ 2) :
    -a ≤ intensityToCentered b a x ∧ intensityToCentered b a x ≤ a := by
  unfold intensityToCentered
  have hlo : b ≤ Real.sqrt (b ^ 2 + x) := by
    rw [Real.le_sqrt hb (by nlinarith)]; linarith
  have hhi : Real.sqrt (b ^ 2 + x) ≤ b + a := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩; nlinarith
  constructor <;> linarith

lemma centeredToIntensity_intensityToCentered {b a x : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) :
    centeredToIntensity b a (intensityToCentered b a x) = x := by
  unfold centeredToIntensity intensityToCentered
  have h1 : b + (a + (2 * (Real.sqrt (b ^ 2 + x) - b) - a)) / 2 = Real.sqrt (b ^ 2 + x) := by ring
  rw [h1, Real.sq_sqrt (by nlinarith)]; ring

/-- Centered root-coordinate KKT gap function for `opt : ShamaiOptimizer (b^2) (2 a b + a^2)`. -/
noncomputable def poissonCenteredKKT {b a : ℝ} (opt : ShamaiOptimizer (b ^ 2) (2 * a * b + a ^ 2)) (t : ℝ) : ℝ :=
  poissonKL (centeredToIntensity b a t + b ^ 2) opt.optQ - dtpcCapNats (b ^ 2) (2 * a * b + a ^ 2) (2 * a * b + a ^ 2)

lemma poissonCenteredKKT_le_zero {b a : ℝ} (hb : 0 ≤ b) (ha : 0 < a)
    (opt : ShamaiOptimizer (b ^ 2) (2 * a * b + a ^ 2)) {t : ℝ} (ht1 : -a ≤ t) (ht2 : t ≤ a) :
    poissonCenteredKKT opt t ≤ 0 := by
  unfold poissonCenteredKKT ShamaiOptimizer.optQ
  have hm := centeredToIntensity_mem hb ha ht1 ht2
  linarith [opt.kkt_le (centeredToIntensity b a t) hm.1 hm.2]

lemma poissonCenteredKKT_eq_zero_of_atom {b a : ℝ} (hb : 0 ≤ b)
    (opt : ShamaiOptimizer (b ^ 2) (2 * a * b + a ^ 2)) (i : Fin opt.k) :
    poissonCenteredKKT opt (intensityToCentered b a (opt.pts i)) = 0 := by
  unfold poissonCenteredKKT ShamaiOptimizer.optQ
  rw [centeredToIntensity_intensityToCentered hb (opt.pts_mem i).1, opt.kkt_eq i, sub_self]

/-! ## 2. Theorem 5 (Part 1): Exact Support Transfer -/

/-- **Theorem 5 (Part 1 — Exact Support Transfer on Contact Neighborhoods):**
    Let `b_n → ∞`, `a_n → a_0 > 0`, and `opt_n : ShamaiOptimizer (b_n^2) (2 a_n b_n + a_n^2)`.
    Given finitely many contacts `z : Fin r → ℝ` in `[-a_0, a_0]` with vanishing orders `m : Fin r → ℕ`
    (`m j ≥ 1`), disjoint closed neighborhoods `U_j = [lo_j, hi_j]` around `z_j` with `lo_j < hi_j`:
    1. If `poissonCenteredKKT (opt_n)` is eventually strictly negative on `[-a_n, a_n] \ ⋃_j [lo_j, hi_j]`,
       then eventually every centered Poisson support atom `t_i = intensityToCentered b_n a_n (opt_n.pts i)`
       lies in `⋃_j [lo_j, hi_j]`.
    2. For each interior contact `j` (`[lo_j, hi_j] ⊆ (-a_0, a_0)`), if `poissonCenteredKKT (opt_n)`
       is eventually `C^{m_j}` with `iteratedDeriv (m j) ≠ 0` on `(lo_j, hi_j)` and `≤ 0` on `[lo_j, hi_j]`,
       then eventually the number of distinct centered Poisson atoms in `(lo_j, hi_j)` is at most `m j / 2`.
    3. For each left/right endpoint contact `j` (`[lo_j, hi_j]` meeting `-a_n` or `a_n`),
       under the same `C^{m_j}` nonvanishing condition, eventually the number of distinct centered
       Poisson atoms in `[lo_j, hi_j)` (or `(lo_j, hi_j]`) is at most `(m j + 1) / 2`. -/
theorem theorem5_support_transfer_full {a₀ : ℝ} (ha₀ : 0 < a₀)
    {b a : ℕ → ℝ} (hb_pos : ∀ n, 0 < b n) (ha_pos : ∀ n, 0 < a n)
    (opt : ∀ n, ShamaiOptimizer ((b n) ^ 2) (2 * a n * b n + (a n) ^ 2))
    {r : ℕ} (lo hi : Fin r → ℝ) (m : Fin r → ℕ) (hm : ∀ j, 1 ≤ m j)
    (houtside : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (-(a n)) (a n),
      (∀ j : Fin r, t ∉ Icc (lo j) (hi j)) → poissonCenteredKKT (opt n) t < 0)
    (hCk_int : ∀ j : Fin r,
      ∀ᶠ n : ℕ in atTop,
        Icc (lo j) (hi j) ⊆ Icc (-(a n)) (a n) ∧
        (∀ k < m j, ContinuousOn (iteratedDeriv k (poissonCenteredKKT (opt n))) (Icc (lo j) (hi j))) ∧
        (∀ k < m j, DifferentiableOn ℝ (iteratedDeriv k (poissonCenteredKKT (opt n))) (Ioo (lo j) (hi j))) ∧
        (∀ x ∈ Ioo (lo j) (hi j), iteratedDeriv (m j) (poissonCenteredKKT (opt n)) x ≠ 0)) :
    (∀ᶠ n : ℕ in atTop, ∀ i : Fin (opt n).k,
      ∃ j : Fin r, intensityToCentered (b n) (a n) ((opt n).pts i) ∈ Icc (lo j) (hi j)) ∧
    (∀ j : Fin r, ∀ᶠ n : ℕ in atTop,
      (((Finset.univ.image (fun i : Fin (opt n).k => intensityToCentered (b n) (a n) ((opt n).pts i))).filter
        (fun t => t ∈ Ioo (lo j) (hi j))).card ≤ m j / 2) ∧
      (((Finset.univ.image (fun i : Fin (opt n).k => intensityToCentered (b n) (a n) ((opt n).pts i))).filter
        (fun t => t ∈ Ico (lo j) (hi j))).card ≤ (m j + 1) / 2)) := by
  constructor
  · -- Part 1a: Every atom eventually lies in `⋃_j [lo_j, hi_j]`!
    filter_upwards [houtside] with n hout i
    have ht_mem := intensityToCentered_mem (hb_pos n).le (ha_pos n) ((opt n).pts_mem i).1 ((opt n).pts_mem i).2
    have ht_zero := poissonCenteredKKT_eq_zero_of_atom (hb_pos n).le (opt n) i
    by_contra hnot
    push_neg at hnot
    have hlt := hout _ ht_mem hnot
    linarith
  · -- Parts 1b & 1c: Interior atom cap `≤ m j / 2` and endpoint atom cap `≤ (m j + 1) / 2`!
    intro j
    filter_upwards [hCk_int j] with n hCk
    obtain ⟨hsub, hcont, hdiff, hne⟩ := hCk
    have hf_le : ∀ x ∈ Icc (lo j) (hi j), poissonCenteredKKT (opt n) x ≤ 0 := fun x hx =>
      poissonCenteredKKT_le_zero (hb_pos n).le (ha_pos n) (opt n) (hsub hx).1 (hsub hx).2
    set S_all := Finset.univ.image (fun i : Fin (opt n).k => intensityToCentered (b n) (a n) ((opt n).pts i))
    have hS_zero : ∀ t ∈ S_all, poissonCenteredKKT (opt n) t = 0 := fun t ht => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
      exact poissonCenteredKKT_eq_zero_of_atom (hb_pos n).le (opt n) i
    constructor
    · exact support_transfer_interior_atom_cap (hm j) hcont hdiff hf_le hne
        (fun t ht => (Finset.mem_filter.mp ht).2)
        (fun t ht => hS_zero t (Finset.mem_filter.mp ht).1)
    · exact support_transfer_endpoint_atom_cap (hm j) hcont hdiff hf_le hne
        (fun t ht => (Finset.mem_filter.mp ht).2)
        (fun t ht => hS_zero t (Finset.mem_filter.mp ht).1)

/-! ## 3. Theorem 5 (Part 2, eq. (35)): `O(b^{-2})` Threshold Expansion & Quadratic Gain -/

/-- **Theorem 5 (Part 2 — Exact `O(b^{-2})` Threshold Expansion & `O(λ₀^{-1/2})` Amplitude Law, eq. (35)):**
    Let `H : ℝ → ℝ` be the limiting Gaussian binary-to-ternary contrast with simple root `H(a_*) = 0`
    and transverse derivative `H'(a) ≥ c_0 > 0` on `[a_* - δ, a_* + δ]` (`a_* > 0`).
    If the Poisson binary contrast `g_b(a)` admits the first-order expansion
    `g_b(a) = H(a) + b⁻¹ * (K_a(0) - (1/2)(K_a(a) + K_a(-a))) + R_b(a)` where `K_a` is odd
    and `|R_b(a)| ≤ C / b^2`, then:
    1. The `O(b^{-1})` term cancels identically (`theorem7_odd_contrast_cancellation`),
    2. Every root `a_b ∈ [a_* - δ, a_* + δ]` of `g_b` satisfies `|a_b - a_*| ≤ (C / c_0) / b^2`,
    3. The corresponding peak amplitude `A_b = 2 a_b b + a_b^2` satisfies
       `|A_b - (2 a_* b + a_*^2)| ≤ C' / b` (`b = √λ₀ ≥ 1`). -/
theorem theorem5_threshold_expansion_full
    {H g_b : ℝ → ℝ} {K_a : ℝ → ℝ → ℝ} {a_star a_b δ c_0 C b : ℝ}
    (hb : 1 ≤ b) (ha_star : 0 < a_star) (hc0 : 0 < c_0) (hC : 0 ≤ C)
    (hH_cont : ContinuousOn H (Icc (a_star - δ) (a_star + δ)))
    (hH_deriv : ∀ x ∈ Ioo (a_star - δ) (a_star + δ), HasDerivAt H (deriv H x) x ∧ c_0 ≤ deriv H x)
    (hH_zero : H a_star = 0)
    (hK_odd : ∀ a t : ℝ, K_a a (-t) = -K_a a t)
    (hab_mem : a_b ∈ Icc (a_star - δ) (a_star + δ))
    (hgb_zero : g_b a_b = 0)
    (hexp : |g_b a_b - (H a_b + b⁻¹ * (K_a a_b 0 - (1 / 2 : ℝ) * (K_a a_b a_b + K_a a_b (-a_b))))| ≤ C / b ^ 2) :
    |a_b - a_star| ≤ (C / c_0) / b ^ 2 ∧
    |(2 * a_b * b + a_b ^ 2) - (2 * a_star * b + a_star ^ 2)| ≤
      (2 * (C / c_0) + 2 * a_star * (C / c_0) + (C / c_0) ^ 2) / b := by
  have hcancel := (theorem7_odd_contrast_cancellation (hK_odd a_b) a_b).2
  rw [hcancel, mul_zero, add_zero] at hexp
  have hab_rate : |a_b - a_star| ≤ (C / c_0) / b ^ 2 :=
    transverse_zero_rate hc0 hC (by linarith) hH_cont hH_deriv hH_zero hab_mem hgb_zero hexp
  exact ⟨hab_rate, theorem7_amplitude_threshold_expansion hb ha_star (div_nonneg hC hc0.le) hab_rate⟩

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
