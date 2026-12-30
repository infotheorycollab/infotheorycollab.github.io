import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.FixedLineBenchmark
import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.AirySignConverseMain
import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# Mass-Leakage Lemma (Lemma 2) and Airy-Zero Second-Order Lower Bound (Theorem 3)

This module proves:
1. Uniform Fourier finite-difference bounds on the normalized even-support coefficients `c_{n,i}`
   for dual polynomials with `g(1) < (1/2) exp(n r(s_n))`.
2. Helly selection for pairs of bounded monotone CDFs via `StieltjesFunction`, together with
   convergence of integrals of continuous functions on continuity-point intervals `(a, b]`.
3. **Lemma 2 (`mass_leakage_lemma`)**: under `SalmonLocalPotentialHyp`, for every `δ ∈ (0, 1/2)`
   with `s = 1 - 2δ` and `0 < h_0 < (12 a(s))^{1/3} |a_1|`, there exist `η > 0` and `n_0` such that
   every dual polynomial `g` with `g(1) < (1/2) exp(n r(s + h_0 n^{-2/3}))` satisfies
   `evenTailPos n ⌈δ n⌉ b ≥ η * evenTotalVar n b`.
4. **Theorem 3 (`delsarte_lp_airy_second_order_lower_bound`, `delsarte_lp_capped_even_primal`)**:
   under `SalmonLocalPotentialHyp`,
   `liminf_{n → ∞} (log (delsarteLP n ⌈δ n⌉) - n r(s)) / n^{1/3} ≥ r'(s) (12 a(s))^{1/3} |a_1|`,
   together with simultaneous binomial-capped even-support primal feasibility for every
   `0 < κ < r'(s) (12 a(s))^{1/3} |a_1|` and `1 ≤ M ≤ exp(n r(s) + κ n^{1/3})`.
-/

open MeasureTheory Set Filter Topology Complex
open scoped Real BigOperators Classical

namespace InfoTheory.PaperProofs.DelsarteLpAirySecondOrder

/-! ### 1. Rescaled Grid and Uniform Fourier Finite-Difference Bounds -/

/-- The Airy scaling constant `α(s) = (12 a(s))^{-1/3} > 0`. -/
noncomputable def airyScale (s : ℝ) : ℝ :=
  (12 * cubicCurvature s) ^ (-(1 / 3 : ℝ))

lemma airyScale_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : 0 < airyScale s := by
  unfold airyScale
  exact Real.rpow_pos_of_pos (mul_pos (by norm_num) (cubicCurvature_pos hs0 hs1)) _

lemma airyScale_cube {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    airyScale s ^ 3 * (12 * cubicCurvature s) = 1 := by
  unfold airyScale
  have hpos : 0 < 12 * cubicCurvature s := mul_pos (by norm_num) (cubicCurvature_pos hs0 hs1)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
  norm_num
  rw [Real.rpow_neg_one, inv_mul_cancel₀ hpos.ne']

/-- The rescaled even grid point `τ_{n,i} = α(s) * n^{-1/3} * (n - 2 i - n s)`. -/
noncomputable def gridPt (s : ℝ) (n : ℕ) (i : ℤ) : ℝ :=
  airyScale s * ((n : ℝ) ^ (-(1 / 3 : ℝ))) * ((n : ℝ) - 2 * (i : ℝ) - (n : ℝ) * s)

/-- The grid spacing `Δ_n = 4 α(s) n^{-1/3}`. -/
noncomputable def gridStep (s : ℝ) (n : ℕ) : ℝ :=
  4 * airyScale s * ((n : ℝ) ^ (-(1 / 3 : ℝ)))

lemma gridPt_sub_next (s : ℝ) (n : ℕ) (i : ℤ) :
    gridPt s n i - gridPt s n (i + 2) = gridStep s n := by
  unfold gridPt gridStep; push_cast; ring

lemma gridPt_pos_iff {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) {n : ℕ} (hn : 1 ≤ n) (i : ℤ) :
    0 < gridPt (1 - 2 * δ) n i ↔ i < (Nat.ceil (δ * (n : ℝ)) : ℤ) := by
  have hs0 : 0 < 1 - 2 * δ := by linarith
  have hs1 : 1 - 2 * δ < 1 := by linarith
  have hα : 0 < airyScale (1 - 2 * δ) := airyScale_pos hs0 hs1
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac : 0 < airyScale (1 - 2 * δ) * ((n : ℝ) ^ (-(1 / 3 : ℝ))) :=
    mul_pos hα (Real.rpow_pos_of_pos hn0 _)
  unfold gridPt
  rw [mul_pos_iff_of_pos_left hfac]
  have hlin : 0 < (n : ℝ) - 2 * (i : ℝ) - (n : ℝ) * (1 - 2 * δ) ↔ (i : ℝ) < δ * (n : ℝ) := by
    constructor <;> intro h <;> linarith
  rw [hlin]
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    have h1 : (Nat.ceil (δ * (n : ℝ)) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hge
    have h2 : δ * (n : ℝ) ≤ (Nat.ceil (δ * (n : ℝ)) : ℝ) := Nat.le_ceil _
    linarith
  · intro hlt
    by_contra hge
    push Not at hge
    by_cases hi : 0 ≤ i
    · lift i to ℕ using hi
      have hceil : Nat.ceil (δ * (n : ℝ)) ≤ i := Nat.ceil_le.mpr hge
      have : (Nat.ceil (δ * (n : ℝ)) : ℤ) ≤ (i : ℤ) := by exact_mod_cast hceil
      omega
    · push Not at hi
      have : (i : ℝ) < 0 := by exact_mod_cast hi
      nlinarith [mul_pos hδ0 hn0]

lemma evenNormCoeff_eq_zero_of_lt_zero (n : ℕ) (b : Fin n → ℝ) {i : ℤ} (hi : i < 0) :
    evenNormCoeff n b i = 0 := by
  unfold evenNormCoeff
  have hnot : ¬ (0 ≤ i ∧ i ≤ (n : ℤ) ∧ Even i) := by omega
  simp [hnot]

lemma evenNormCoeff_eq_zero_of_gt (n : ℕ) (b : Fin n → ℝ) {i : ℤ} (hi : (n : ℤ) < i) :
    evenNormCoeff n b i = 0 := by
  unfold evenNormCoeff
  have hnot : ¬ (0 ≤ i ∧ i ≤ (n : ℤ) ∧ Even i) := by omega
  simp [hnot]

lemma evenNormCoeff_sum_abs_eq_one {n : ℕ} (hn : 1 ≤ n) {b : Fin n → ℝ} (hb : ∀ j, 0 ≤ b j) :
    ∑ i : Fin (n + 1), (if Even i.1 then |evenNormCoeff n b (i.1 : ℤ)| else 0) = 1 := by
  have hT_pos : 0 < evenTotalVar n b := lt_of_lt_of_le (by norm_num) (evenTotalVar_ge_half hb)
  have hsum : ∑ i : Fin (n + 1), (if Even i.1 then |evenNormCoeff n b (i.1 : ℤ)| else 0) =
      (∑ i ∈ (Finset.range (n + 1)).filter Even, binomWeight n i * |dualPoly n b i|) /
        evenTotalVar n b := by
    rw [Finset.sum_div, Finset.sum_filter, Fin.sum_univ_eq_sum_range
      (fun i => if Even i then |evenNormCoeff n b (i : ℤ)| else 0)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    split_ifs with hev
    · unfold evenNormCoeff
      have hcond : 0 ≤ (i : ℤ) ∧ (i : ℤ) ≤ (n : ℤ) ∧ Even (i : ℤ) :=
        ⟨Int.natCast_nonneg _, by exact_mod_cast hle, by obtain ⟨k, hk⟩ := hev; exact ⟨k, by omega⟩⟩
      rw [dif_pos hcond, Int.toNat_natCast, abs_div, abs_mul,
        abs_of_nonneg (binomWeight_nonneg n i), abs_of_pos hT_pos]
    · simp
  rw [hsum]
  exact div_self hT_pos.ne'

lemma evenNormCoeff_sum_pos {n : ℕ} {b : Fin n → ℝ} (hb : ∀ j, 0 ≤ b j) :
    0 < ∑ i : Fin (n + 1), (if Even i.1 then evenNormCoeff n b (i.1 : ℤ) else 0) := by
  have hT_pos : 0 < evenTotalVar n b := lt_of_lt_of_le (by norm_num) (evenTotalVar_ge_half hb)
  have hsum : ∑ i : Fin (n + 1), (if Even i.1 then evenNormCoeff n b (i.1 : ℤ) else 0) =
      (∑ i ∈ (Finset.range (n + 1)).filter Even, binomWeight n i * dualPoly n b i) /
        evenTotalVar n b := by
    rw [Finset.sum_div, Finset.sum_filter, Fin.sum_univ_eq_sum_range
      (fun i => if Even i then evenNormCoeff n b (i : ℤ) else 0)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    split_ifs with hev
    · unfold evenNormCoeff
      have hcond : 0 ≤ (i : ℤ) ∧ (i : ℤ) ≤ (n : ℤ) ∧ Even (i : ℤ) :=
        ⟨Int.natCast_nonneg _, by exact_mod_cast hle, by obtain ⟨k, hk⟩ := hev; exact ⟨k, by omega⟩⟩
      rw [dif_pos hcond, Int.toNat_natCast]
    · simp
  rw [hsum, sum_even_dualPoly_eq b]
  exact div_pos (lt_of_lt_of_le (by norm_num) (symDualCoeff_zero_ge_half hb)) hT_pos

set_option maxHeartbeats 800000 in
/-- Uniform Fourier finite-difference bounds (Step 2 of Lemma 2): for fixed `s ∈ (0, 1)`, `h_0 > 0`,
and `u > 0`, there exist `C₁(u), C₂(u) > 0` and `N₀(u)` such that for all `n ≥ N₀(u)`, all dual
vectors `b ≥ 0` with `dualPoly n b 0 < (1/2) exp(n r(s_n))`, and all even `i : ℤ`:
`|c_{n,i}| ≤ C₁(u) n^{-1/3} e^{-u τ_{n,i}}` and
`|c_{n,i} - c_{n,i+2}| ≤ C₂(u) n^{-2/3} e^{-u τ_{n,i}}`. -/
theorem coeff_bounds_of_dual (hHyp : SalmonLocalPotentialHyp)
    {s h₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hh₀ : 0 < h₀) (u : ℝ) (hu : 0 < u) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n →
        ∀ b : Fin n → ℝ, (∀ j, 0 ≤ b j) →
          dualPoly n b 0 < (1 / 2 : ℝ) * Real.exp ((n : ℝ) * salmonRate (s + h₀ * (n : ℝ) ^ (-(2 / 3 : ℝ)))) →
          ∀ i : ℤ, Even i →
            |evenNormCoeff n b i| ≤ C₁ * (n : ℝ) ^ (-(1 / 3 : ℝ)) * Real.exp (-u * gridPt s n i) ∧
            |evenNormCoeff n b i - evenNormCoeff n b (i + 2)| ≤
              C₂ * (n : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (-u * gridPt s n i) := by
  obtain ⟨δ_s, hδ_s, ε, hε_pos, hε_lt, C_R, hCR_pos, hlocal⟩ := perronEnvelope_local_cubic_bound hHyp hs0 hs1
  have hα : 0 < airyScale s := airyScale_pos hs0 hs1
  have ha : 0 < cubicCurvature s := cubicCurvature_pos hs0 hs1
  -- Choose `N₀` large enough that for all `n ≥ N₀`:
  -- 1. `s_n = s + h₀ n^{-2/3}` satisfies `|s_n - s| ≤ δ_s` and `s_n < 1`.
  -- 2. `x_n = α u n^{-1/3} ≤ ε` and `x_n ≤ 1 / 4`.
  -- 3. `(n : ℝ) * (s_n - s) * x_n + 2 a(s) n x_n^3 - 2 a(s) n x_n ε^2 ≤ -a(s) ε^2 α u n^{2/3}`!
  let c₂ : ℝ := cubicCurvature s * ε ^ 2 * airyScale s * u
  have hc₂_pos : 0 < c₂ := by dsimp only [c₂]; positivity
  -- Thresholds on `n^{1/3}`:
  let K : ℝ := max (max (1 + (h₀ / δ_s) ^ 2 + (h₀ / (1 - s)) ^ 2)
    (1 + airyScale s * u / ε + 4 * airyScale s * u))
    (1 + (h₀ * airyScale s * u + 2 * cubicCurvature s * (airyScale s * u) ^ 3) / c₂)
  have hK_pos : 0 < K := by
    dsimp only [K]; exact lt_of_lt_of_le (by positivity : (0 : ℝ) < 1)
      ((le_add_of_nonneg_right (by positivity)).trans (le_max_right _ _))
  let N₀ : ℕ := max 1 (Nat.ceil (K ^ 3) + 1)
  have hN₀_ge1 : 1 ≤ N₀ := le_max_left _ _
  -- Constants `C₁` and `C₂`:
  let E_u : ℝ := Real.exp (h₀ * airyScale s * u + 2 * cubicCurvature s * (airyScale s * u) ^ 3)
  let G0 : ℝ := ∫ t : ℝ, Real.exp (-(2 * cubicCurvature s * airyScale s * u) * t ^ 2)
  let G1 : ℝ := ∫ t : ℝ, |t| * Real.exp (-(2 * cubicCurvature s * airyScale s * u) * t ^ 2)
  have hga : 0 < 2 * cubicCurvature s * airyScale s * u := by positivity
  have hG0_int : Integrable (fun t : ℝ => Real.exp (-(2 * cubicCurvature s * airyScale s * u) * t ^ 2)) volume :=
    integrable_exp_neg_mul_sq hga
  have hG1_int : Integrable (fun t : ℝ => |t| * Real.exp (-(2 * cubicCurvature s * airyScale s * u) * t ^ 2)) volume :=
    integrable_abs_mul_exp_neg_mul_sq hga
  have hG0_nn : 0 ≤ G0 := integral_nonneg fun t => (Real.exp_pos _).le
  have hG1_nn : 0 ≤ G1 := integral_nonneg fun t => by positivity
  -- On `|y| ≤ ε`: `|1 - exp(4(x_n + i y))| ≤ 4 * exp(4 * (1/4 + π/4)) * (x_n + |y|) ≤ M_diff * (x_n + |y|)`.
  let M_diff : ℝ := 4 * Real.exp (1 + Real.pi)
  let C_outer : ℝ := (2 / Real.pi) * (Real.pi / 2) * (1 / c₂)
  let C₁ : ℝ := (2 / Real.pi) * E_u * G0 + (1 + Real.exp (1 + Real.pi)) * (1 / c₂) + 1
  let C₂ : ℝ := (2 / Real.pi) * M_diff * E_u * (airyScale s * u * G0 + G1) +
    (1 + Real.exp (1 + Real.pi)) * (1 / c₂) + 1
  refine ⟨C₁, by dsimp only [C₁]; positivity, C₂, by dsimp only [C₂]; positivity, N₀, hN₀_ge1, ?_⟩
  intro n hn b hb hdual i hi
  have hn1 : 1 ≤ n := le_trans hN₀_ge1 hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let m : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
  have hm_pos : 0 < m := Real.rpow_pos_of_pos hn_pos _
  have hm_gt_K : K < m := by
    have h1 : K ^ 3 < (n : ℝ) := by
      have h2 : (Nat.ceil (K ^ 3) + 1 : ℕ) ≤ n := le_trans (le_max_right _ _) hn
      have h3 : (Nat.ceil (K ^ 3) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h2
      linarith [Nat.le_ceil (K ^ 3)]
    have hpow : m ^ 3 = (n : ℝ) := by
      dsimp only [m]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    by_contra hle; push Not at hle
    have : m ^ 3 ≤ K ^ 3 := pow_le_pow_left₀ hm_pos.le hle 3
    linarith
  have hm_ge1 : 1 ≤ m := by
    have : 1 ≤ K := le_trans (by linarith [show (0 : ℝ) ≤ (h₀ * airyScale s * u + 2 * cubicCurvature s * (airyScale s * u) ^ 3) / c₂ by positivity])
      (le_max_right _ _)
    linarith
  have hinv_m : (n : ℝ) ^ (-(1 / 3 : ℝ)) = m⁻¹ := by
    dsimp only [m]; exact Real.rpow_neg hn_pos.le (1 / 3 : ℝ)
  have hinv_m2 : (n : ℝ) ^ (-(2 / 3 : ℝ)) = (m ^ 2)⁻¹ := by
    dsimp only [m]
    rw [Real.rpow_neg hn_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hm_cube : m ^ 3 = (n : ℝ) := by
    dsimp only [m]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  let s_n : ℝ := s + h₀ * (n : ℝ) ^ (-(2 / 3 : ℝ))
  let x_n : ℝ := airyScale s * u * m⁻¹
  have hx_pos : 0 < x_n := by dsimp only [x_n]; positivity
  have hs_n_close : |s_n - s| ≤ δ_s := by
    dsimp only [s_n]
    rw [add_sub_cancel_left, abs_of_pos (by positivity), hinv_m2]
    have hK1 : (h₀ / δ_s) ^ 2 ≤ K := by
      have : (h₀ / δ_s) ^ 2 ≤ 1 + (h₀ / δ_s) ^ 2 + (h₀ / (1 - s)) ^ 2 := by
        linarith [sq_nonneg (h₀ / (1 - s))]
      exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
    have hm2 : h₀ / δ_s ≤ m ^ 2 := by
      have h1 : h₀ / δ_s ≤ m := by
        by_cases hle1 : h₀ / δ_s ≤ 1
        · linarith
        · push Not at hle1
          have : h₀ / δ_s ≤ (h₀ / δ_s) ^ 2 := by nlinarith
          linarith
      nlinarith
    rw [mul_inv_le_iff₀ (sq_pos_of_pos hm_pos)]
    exact (div_le_iff₀ hδ_s).mp hm2 |>.trans (by rw [mul_comm])
  have hx_le_ε : x_n ≤ ε := by
    dsimp only [x_n]
    have hK2 : airyScale s * u / ε ≤ K := by
      have : airyScale s * u / ε ≤ 1 + airyScale s * u / ε + 4 * airyScale s * u := by
        linarith [show 0 ≤ 4 * airyScale s * u by positivity]
      exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
    rw [mul_inv_le_iff₀ hm_pos]
    have : airyScale s * u / ε ≤ m := by linarith
    exact (div_le_iff₀ hε_pos).mp this |>.trans (by rw [mul_comm])
  have hx_le_quarter : x_n ≤ 1 / 4 := by
    dsimp only [x_n]
    have hK3 : 4 * airyScale s * u ≤ K := by
      have : 4 * airyScale s * u ≤ 1 + airyScale s * u / ε + 4 * airyScale s * u := by
        linarith [show 0 ≤ airyScale s * u / ε by positivity]
      exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
    rw [mul_inv_le_iff₀ hm_pos]
    linarith
  have hHbd : ∀ z : ℂ, ‖evenExpPoly n b z‖ ≤ Real.exp ((n : ℝ) * perronEnvelope (salmonRate s_n) z) :=
    fun z => norm_evenExpPoly_le_exp_perronEnvelope hn1 hb hdual z
  have hloc := hlocal s_n hs_n_close
  -- Common algebraic identity: `-(n - 2i) x_n + n s x_n = -u * gridPt s n i`!
  have hshift : -(((n : ℝ) - 2 * (i : ℝ)) * x_n) + (n : ℝ) * (s * x_n) = -u * gridPt s n i := by
    unfold gridPt; dsimp only [x_n]; rw [hinv_m]; ring
  -- Bound `exp(n * (V(x_n + i y) - s x_n))`:
  have hinner_exp : ∀ y : ℝ, |y| ≤ ε →
      Real.exp ((n : ℝ) * (perronEnvelope (salmonRate s_n) ((x_n : ℂ) + (y : ℂ) * Complex.I) - s * x_n)) ≤
        E_u * Real.exp (-(2 * cubicCurvature s * airyScale s * u) * (m * y) ^ 2) := by
    intro y hy
    have hV := hloc.2.1 x_n y hx_pos hx_le_ε hy
    have h1 : (n : ℝ) * (perronEnvelope (salmonRate s_n) ((x_n : ℂ) + (y : ℂ) * Complex.I) - s * x_n) ≤
        h₀ * airyScale s * u + 2 * cubicCurvature s * (airyScale s * u) ^ 3 -
          (2 * cubicCurvature s * airyScale s * u) * (m * y) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hV hn_pos.le
      have heq : (n : ℝ) * ((s_n - s) * x_n + 2 * cubicCurvature s * x_n ^ 3 - 2 * cubicCurvature s * x_n * y ^ 2) =
          h₀ * airyScale s * u + 2 * cubicCurvature s * (airyScale s * u) ^ 3 -
            (2 * cubicCurvature s * airyScale s * u) * (m * y) ^ 2 := by
        dsimp only [s_n, x_n]
        rw [add_sub_cancel_left, hinv_m2, ← hm_cube]
        field_simp [hm_pos.ne']
      linarith
    calc Real.exp ((n : ℝ) * (perronEnvelope (salmonRate s_n) ((x_n : ℂ) + (y : ℂ) * Complex.I) - s * x_n))
        ≤ Real.exp (h₀ * airyScale s * u + 2 * cubicCurvature s * (airyScale s * u) ^ 3 -
            (2 * cubicCurvature s * airyScale s * u) * (m * y) ^ 2) := Real.exp_le_exp.mpr h1
      _ = E_u * Real.exp (-(2 * cubicCurvature s * airyScale s * u) * (m * y) ^ 2) := by
          dsimp only [E_u]; rw [sub_eq_add_neg, Real.exp_add, ← neg_mul]
  have houter_exp : ∀ y : ℝ, ε ≤ |y| → |y| ≤ Real.pi / 4 →
      Real.exp ((n : ℝ) * (perronEnvelope (salmonRate s_n) ((x_n : ℂ) + (y : ℂ) * Complex.I) - s * x_n)) ≤
        Real.exp (-c₂ * m ^ 2) := by
    intro y hy1 hy2
    have hV := hloc.2.2 x_n y hx_pos hx_le_ε hy1 hy2
    have h1 : (n : ℝ) * (perronEnvelope (salmonRate s_n) ((x_n : ℂ) + (y : ℂ) * Complex.I) - s * x_n) ≤
        -c₂ * m ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hV hn_pos.le
      have heq : (n : ℝ) * ((s_n - s) * x_n + 2 * cubicCurvature s * x_n ^ 3 - 2 * cubicCurvature s * x_n * ε ^ 2) =
          h₀ * airyScale s * u + 2 * cubicCurvature s * (airyScale s * u) ^ 3 - 2 * c₂ * m ^ 2 := by
        dsimp only [s_n, x_n, c₂]
        rw [add_sub_cancel_left, hinv_m2, ← hm_cube]
        field_simp [hm_pos.ne']
      have hK4 : (h₀ * airyScale s * u + 2 * cubicCurvature s * (airyScale s * u) ^ 3) / c₂ ≤ K := by
        have : (h₀ * airyScale s * u + 2 * cubicCurvature s * (airyScale s * u) ^ 3) / c₂ ≤
            1 + (h₀ * airyScale s * u + 2 * cubicCurvature s * (airyScale s * u) ^ 3) / c₂ := by linarith
        exact this.trans (le_max_right _ _)
      have hcm2 : h₀ * airyScale s * u + 2 * cubicCurvature s * (airyScale s * u) ^ 3 ≤ c₂ * m ^ 2 := by
        have hlt : (h₀ * airyScale s * u + 2 * cubicCurvature s * (airyScale s * u) ^ 3) / c₂ ≤ m ^ 2 := by
          have : m ≤ m ^ 2 := by nlinarith
          linarith
        exact (div_le_iff₀ hc₂_pos).mp hlt |>.trans (by rw [mul_comm])
      linarith
    exact Real.exp_le_exp.mpr h1
  -- Key decay bound: `exp(-c₂ * m^2) ≤ (1 / c₂) * m⁻² ≤ (1 / c₂) * m⁻¹`!
  have hexp_outer_le : Real.exp (-c₂ * m ^ 2) ≤ (1 / c₂) * (m ^ 2)⁻¹ := by
    have h1 : c₂ * m ^ 2 ≤ Real.exp (c₂ * m ^ 2) := by linarith [Real.add_one_le_exp (c₂ * m ^ 2)]
    rw [neg_mul, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    calc ((1 / c₂) * (m ^ 2)⁻¹)⁻¹ = c₂ * m ^ 2 := by field_simp [hc₂_pos.ne', hm_pos.ne']
      _ ≤ Real.exp (c₂ * m ^ 2) := h1
  -- Integrand norm bound at any `y ∈ [-π/4, π/4]`:
  have hnorm_base : ∀ y : ℝ, |y| ≤ Real.pi / 4 →
      ‖evenExpPoly n b ((x_n : ℂ) + (y : ℂ) * Complex.I) *
        Complex.exp (-(((n : ℂ) - 2 * (i : ℂ)) * ((x_n : ℂ) + (y : ℂ) * Complex.I)))‖ ≤
      Real.exp (-u * gridPt s n i) *
        Real.exp ((n : ℝ) * (perronEnvelope (salmonRate s_n) ((x_n : ℂ) + (y : ℂ) * Complex.I) - s * x_n)) := by
    intro y _
    rw [norm_mul, Complex.norm_exp]
    have hre : (-(((n : ℂ) - 2 * (i : ℂ)) * ((x_n : ℂ) + (y : ℂ) * Complex.I))).re =
        -((n : ℝ) - 2 * (i : ℝ)) * x_n := by simp; ring
    rw [hre]
    calc ‖evenExpPoly n b ((x_n : ℂ) + (y : ℂ) * Complex.I)‖ * Real.exp (-((n : ℝ) - 2 * (i : ℝ)) * x_n)
        ≤ Real.exp ((n : ℝ) * perronEnvelope (salmonRate s_n) ((x_n : ℂ) + (y : ℂ) * Complex.I)) *
            Real.exp (-((n : ℝ) - 2 * (i : ℝ)) * x_n) :=
          mul_le_mul_of_nonneg_right (hHbd _) (Real.exp_pos _).le
      _ = Real.exp (-u * gridPt s n i) *
            Real.exp ((n : ℝ) * (perronEnvelope (salmonRate s_n) ((x_n : ℂ) + (y : ℂ) * Complex.I) - s * x_n)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; linarith [hshift]
  -- Helper: Gaussian integral scaled by `m`:
  have hG0_scale : ∫ y in (-ε)..ε, Real.exp (-(2 * cubicCurvature s * airyScale s * u) * (m * y) ^ 2) ≤ m⁻¹ * G0 := by
    have h1 : ∫ y in (-ε)..ε, Real.exp (-(2 * cubicCurvature s * airyScale s * u) * (m * y) ^ 2) ≤
        ∫ y : ℝ, Real.exp (-(2 * cubicCurvature s * airyScale s * u) * (m * y) ^ 2) := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_le_integral (hG0_int.comp_mul_left' hm_pos.ne')
        (Filter.Eventually.of_forall fun y => (Real.exp_pos _).le)
    have h2 : ∫ y : ℝ, Real.exp (-(2 * cubicCurvature s * airyScale s * u) * (m * y) ^ 2) = m⁻¹ * G0 := by
      have := Measure.integral_comp_mul_left (fun t : ℝ => Real.exp (-(2 * cubicCurvature s * airyScale s * u) * t ^ 2)) m
      simpa [G0, abs_of_pos hm_pos] using this
    linarith
  have hG1_scale : ∫ y in (-ε)..ε, |y| * Real.exp (-(2 * cubicCurvature s * airyScale s * u) * (m * y) ^ 2) ≤
      (m ^ 2)⁻¹ * G1 := by
    have hint_y : Integrable (fun y : ℝ => |y| * Real.exp (-(2 * cubicCurvature s * airyScale s * u) * (m * y) ^ 2)) volume := by
      have h := (hG1_int.comp_mul_left' hm_pos.ne').const_mul m⁻¹
      refine h.congr (Filter.Eventually.of_forall fun y => ?_)
      simp only [abs_mul, abs_of_pos hm_pos]
      field_simp [hm_pos.ne']
    have h1 : ∫ y in (-ε)..ε, |y| * Real.exp (-(2 * cubicCurvature s * airyScale s * u) * (m * y) ^ 2) ≤
        ∫ y : ℝ, |y| * Real.exp (-(2 * cubicCurvature s * airyScale s * u) * (m * y) ^ 2) := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_le_integral hint_y (Filter.Eventually.of_forall fun y => by positivity)
    have h2 : ∫ y : ℝ, |y| * Real.exp (-(2 * cubicCurvature s * airyScale s * u) * (m * y) ^ 2) = (m ^ 2)⁻¹ * G1 := by
      have hcomp := Measure.integral_comp_mul_left (fun t : ℝ => |t| * Real.exp (-(2 * cubicCurvature s * airyScale s * u) * t ^ 2)) m
      have heq : (fun y : ℝ => |y| * Real.exp (-(2 * cubicCurvature s * airyScale s * u) * (m * y) ^ 2)) =
          (fun y : ℝ => m⁻¹ * (|m * y| * Real.exp (-(2 * cubicCurvature s * airyScale s * u) * (m * y) ^ 2))) := by
        ext y; rw [abs_mul, abs_of_pos hm_pos]; field_simp [hm_pos.ne']
      rw [heq, integral_const_mul, hcomp]
      simp only [smul_eq_mul, abs_inv, abs_of_pos hm_pos, G1]
      field_simp [hm_pos.ne']
    linarith
  -- Construct BOTH bounds!
  constructor
  · -- Bound 1: `|c_{n,i}| ≤ C₁ n^{-1/3} e^{-u τ_{n,i}}`:
    have hinv := evenNormCoeff_fourier_inversion n b i hi x_n
    have hnorm_eq : |evenNormCoeff n b i| = ‖((evenNormCoeff n b i : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq, hinv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi)]
    let f : ℝ → ℂ := fun y =>
      evenExpPoly n b ((x_n : ℂ) + (y : ℂ) * Complex.I) *
        Complex.exp (-(((n : ℂ) - 2 * (i : ℂ)) * ((x_n : ℂ) + (y : ℂ) * Complex.I)))
    have hf_cont : Continuous f :=
      ((differentiable_evenExpPoly n b).continuous.comp (by fun_prop)).mul
        (Complex.continuous_exp.comp (by fun_prop))
    have hsplit : ∫ y in (-(Real.pi / 4))..(Real.pi / 4), ‖f y‖ ≤
        Real.exp (-u * gridPt s n i) * (E_u * (m⁻¹ * G0) + (Real.pi / 2) * Real.exp (-c₂ * m ^ 2)) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.norm.intervalIntegrable (μ := volume) (-(Real.pi / 4)) (-ε))
        (hf_cont.norm.intervalIntegrable (μ := volume) (-ε) ε)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.norm.intervalIntegrable (μ := volume) (-(Real.pi / 4)) ε)
        (hf_cont.norm.intervalIntegrable (μ := volume) ε (Real.pi / 4))
      rw [← h2, ← h1]
      have hL : ∫ y in (-(Real.pi / 4))..(-ε), ‖f y‖ ≤
          Real.exp (-u * gridPt s n i) * ((Real.pi / 4 - ε) * Real.exp (-c₂ * m ^ 2)) := by
        calc ∫ y in (-(Real.pi / 4))..(-ε), ‖f y‖
            ≤ ∫ _y in (-(Real.pi / 4))..(-ε), Real.exp (-u * gridPt s n i) * Real.exp (-c₂ * m ^ 2) := by
              refine intervalIntegral.integral_mono_on (by linarith) (hf_cont.norm.intervalIntegrable _ _)
                intervalIntegrable_const fun y hy => ?_
              have hy_abs1 : ε ≤ |y| := by rw [abs_of_neg (by linarith [hy.2])]; linarith [hy.2]
              have hy_abs2 : |y| ≤ Real.pi / 4 := by rw [abs_of_neg (by linarith [hy.2])]; linarith [hy.1]
              exact (hnorm_base y hy_abs2).trans (mul_le_mul_of_nonneg_left (houter_exp y hy_abs1 hy_abs2) (Real.exp_pos _).le)
          _ = Real.exp (-u * gridPt s n i) * ((Real.pi / 4 - ε) * Real.exp (-c₂ * m ^ 2)) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hR : ∫ y in ε..(Real.pi / 4), ‖f y‖ ≤
          Real.exp (-u * gridPt s n i) * ((Real.pi / 4 - ε) * Real.exp (-c₂ * m ^ 2)) := by
        calc ∫ y in ε..(Real.pi / 4), ‖f y‖
            ≤ ∫ _y in ε..(Real.pi / 4), Real.exp (-u * gridPt s n i) * Real.exp (-c₂ * m ^ 2) := by
              refine intervalIntegral.integral_mono_on (by linarith) (hf_cont.norm.intervalIntegrable _ _)
                intervalIntegrable_const fun y hy => ?_
              have hy_abs1 : ε ≤ |y| := by rw [abs_of_pos (by linarith [hy.1])]; exact hy.1
              have hy_abs2 : |y| ≤ Real.pi / 4 := by rw [abs_of_pos (by linarith [hy.1])]; exact hy.2
              exact (hnorm_base y hy_abs2).trans (mul_le_mul_of_nonneg_left (houter_exp y hy_abs1 hy_abs2) (Real.exp_pos _).le)
          _ = Real.exp (-u * gridPt s n i) * ((Real.pi / 4 - ε) * Real.exp (-c₂ * m ^ 2)) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hM : ∫ y in (-ε)..ε, ‖f y‖ ≤ Real.exp (-u * gridPt s n i) * (E_u * (m⁻¹ * G0)) := by
        calc ∫ y in (-ε)..ε, ‖f y‖
            ≤ ∫ y in (-ε)..ε, (Real.exp (-u * gridPt s n i) * E_u) *
                Real.exp (-(2 * cubicCurvature s * airyScale s * u) * (m * y) ^ 2) := by
              refine intervalIntegral.integral_mono_on (by linarith) (hf_cont.norm.intervalIntegrable _ _)
                ((Continuous.intervalIntegrable (by fun_prop) _ _)) fun y hy => ?_
              have hy_abs : |y| ≤ ε := abs_le.mpr ⟨hy.1, hy.2⟩
              have hy_pi : |y| ≤ Real.pi / 4 := hy_abs.trans hε_lt.le
              calc ‖f y‖ ≤ Real.exp (-u * gridPt s n i) *
                      Real.exp ((n : ℝ) * (perronEnvelope (salmonRate s_n) ((x_n : ℂ) + (y : ℂ) * Complex.I) - s * x_n)) :=
                    hnorm_base y hy_pi
                _ ≤ Real.exp (-u * gridPt s n i) *
                      (E_u * Real.exp (-(2 * cubicCurvature s * airyScale s * u) * (m * y) ^ 2)) :=
                    mul_le_mul_of_nonneg_left (hinner_exp y hy_abs) (Real.exp_pos _).le
                _ = (Real.exp (-u * gridPt s n i) * E_u) *
                      Real.exp (-(2 * cubicCurvature s * airyScale s * u) * (m * y) ^ 2) := by ring
          _ = (Real.exp (-u * gridPt s n i) * E_u) *
                ∫ y in (-ε)..ε, Real.exp (-(2 * cubicCurvature s * airyScale s * u) * (m * y) ^ 2) :=
              intervalIntegral.integral_const_mul _ _
          _ ≤ (Real.exp (-u * gridPt s n i) * E_u) * (m⁻¹ * G0) :=
              mul_le_mul_of_nonneg_left hG0_scale (by positivity)
          _ = Real.exp (-u * gridPt s n i) * (E_u * (m⁻¹ * G0)) := by ring
      have hpos_e : 0 ≤ Real.exp (-u * gridPt s n i) * Real.exp (-c₂ * m ^ 2) := by positivity
      nlinarith
    have hm_inv_le : (m ^ 2)⁻¹ ≤ m⁻¹ := by
      rw [inv_le_inv₀ (sq_pos_of_pos hm_pos) hm_pos]; nlinarith
    calc 2 / Real.pi * ‖∫ y in (-(Real.pi / 4))..(Real.pi / 4), f y‖
        ≤ 2 / Real.pi * ∫ y in (-(Real.pi / 4))..(Real.pi / 4), ‖f y‖ :=
          mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm (by linarith [Real.pi_pos])) (by positivity)
      _ ≤ 2 / Real.pi * (Real.exp (-u * gridPt s n i) * (E_u * (m⁻¹ * G0) + (Real.pi / 2) * Real.exp (-c₂ * m ^ 2))) :=
          mul_le_mul_of_nonneg_left hsplit (by positivity)
      _ = ((2 / Real.pi) * E_u * G0 * m⁻¹ + Real.exp (-c₂ * m ^ 2)) * Real.exp (-u * gridPt s n i) := by
          field_simp [Real.pi_ne_zero]
      _ ≤ ((2 / Real.pi) * E_u * G0 * m⁻¹ + (1 / c₂) * m⁻¹) * Real.exp (-u * gridPt s n i) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          have : Real.exp (-c₂ * m ^ 2) ≤ (1 / c₂) * m⁻¹ :=
            hexp_outer_le.trans (mul_le_mul_of_nonneg_left hm_inv_le (by positivity))
          linarith
      _ ≤ C₁ * (n : ℝ) ^ (-(1 / 3 : ℝ)) * Real.exp (-u * gridPt s n i) := by
          rw [hinv_m]; apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          dsimp only [C₁]
          have : (2 / Real.pi) * E_u * G0 + 1 / c₂ ≤
              (2 / Real.pi) * E_u * G0 + (1 + Real.exp (1 + Real.pi)) * (1 / c₂) + 1 := by
            nlinarith [Real.exp_pos (1 + Real.pi), show 0 < 1 / c₂ by positivity]
          nlinarith [inv_pos.mpr hm_pos]
  · -- Bound 2: `|c_{n,i} - c_{n,i+2}| ≤ C₂ n^{-2/3} e^{-u τ_{n,i}}`:
    have hinv := evenNormCoeff_diff_fourier_inversion n b i hi x_n
    have hnorm_eq : |evenNormCoeff n b i - evenNormCoeff n b (i + 2)| =
        ‖(((evenNormCoeff n b i - evenNormCoeff n b (i + 2) : ℝ) : ℂ))‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq, hinv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi)]
    let f : ℝ → ℂ := fun y =>
      evenExpPoly n b ((x_n : ℂ) + (y : ℂ) * Complex.I) *
        Complex.exp (-(((n : ℂ) - 2 * (i : ℂ)) * ((x_n : ℂ) + (y : ℂ) * Complex.I))) *
        (1 - Complex.exp (4 * ((x_n : ℂ) + (y : ℂ) * Complex.I)))
    have hf_cont : Continuous f :=
      (((differentiable_evenExpPoly n b).continuous.comp (by fun_prop)).mul
        (Complex.continuous_exp.comp (by fun_prop))).mul
        (continuous_const.sub (Complex.continuous_exp.comp (by fun_prop)))
    have hdiff_inner : ∀ y : ℝ, |y| ≤ Real.pi / 4 →
        ‖1 - Complex.exp (4 * ((x_n : ℂ) + (y : ℂ) * Complex.I))‖ ≤ M_diff * (x_n + |y|) := by
      intro y hy
      have h1 : ‖4 * ((x_n : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 4 * (x_n + |y|) := by
        rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
        have htri : ‖(x_n : ℂ) + (y : ℂ) * Complex.I‖ ≤ x_n + |y| := by
          calc ‖(x_n : ℂ) + (y : ℂ) * Complex.I‖
              ≤ ‖(x_n : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = x_n + |y| := by
                rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos, norm_mul,
                  Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
        linarith
      have h2 : 4 * (x_n + |y|) ≤ 1 + Real.pi := by linarith
      have h3 : ‖1 - Complex.exp (4 * ((x_n : ℂ) + (y : ℂ) * Complex.I))‖ ≤
          ‖4 * ((x_n : ℂ) + (y : ℂ) * Complex.I)‖ * Real.exp ‖4 * ((x_n : ℂ) + (y : ℂ) * Complex.I)‖ := by
        rw [norm_sub_rev]
        have hftc : ∫ t in (0 : ℝ)..1, (4 * ((x_n : ℂ) + (y : ℂ) * Complex.I)) *
            Complex.exp ((t : ℂ) * (4 * ((x_n : ℂ) + (y : ℂ) * Complex.I))) =
            Complex.exp (4 * ((x_n : ℂ) + (y : ℂ) * Complex.I)) - 1 := by
          let z := 4 * ((x_n : ℂ) + (y : ℂ) * Complex.I)
          have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
              HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * z)) (z * Complex.exp ((t : ℂ) * z)) t := by
            intro t _
            have h1' : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z t := by
              simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
            simpa [mul_comm] using h1'.cexp
          simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable 0 1)
        rw [← hftc]
        calc ‖∫ t in (0 : ℝ)..1, (4 * ((x_n : ℂ) + (y : ℂ) * Complex.I)) *
                Complex.exp ((t : ℂ) * (4 * ((x_n : ℂ) + (y : ℂ) * Complex.I)))‖
            ≤ ∫ t in (0 : ℝ)..1, ‖(4 * ((x_n : ℂ) + (y : ℂ) * Complex.I)) *
                Complex.exp ((t : ℂ) * (4 * ((x_n : ℂ) + (y : ℂ) * Complex.I)))‖ :=
              intervalIntegral.norm_integral_le_integral_norm zero_le_one
          _ ≤ ∫ _t in (0 : ℝ)..1, ‖4 * ((x_n : ℂ) + (y : ℂ) * Complex.I)‖ *
                Real.exp ‖4 * ((x_n : ℂ) + (y : ℂ) * Complex.I)‖ := by
              refine intervalIntegral.integral_mono_on zero_le_one
                ((continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).norm.intervalIntegrable 0 1)
                intervalIntegrable_const fun t ht => ?_
              rw [norm_mul, Complex.norm_exp]
              apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (norm_nonneg _)
              calc ((t : ℂ) * (4 * ((x_n : ℂ) + (y : ℂ) * Complex.I))).re
                  ≤ ‖(t : ℂ) * (4 * ((x_n : ℂ) + (y : ℂ) * Complex.I))‖ := Complex.re_le_norm _
                _ = t * ‖4 * ((x_n : ℂ) + (y : ℂ) * Complex.I)‖ := by
                    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
                _ ≤ 1 * ‖4 * ((x_n : ℂ) + (y : ℂ) * Complex.I)‖ :=
                    mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
                _ = ‖4 * ((x_n : ℂ) + (y : ℂ) * Complex.I)‖ := one_mul _
          _ = ‖4 * ((x_n : ℂ) + (y : ℂ) * Complex.I)‖ * Real.exp ‖4 * ((x_n : ℂ) + (y : ℂ) * Complex.I)‖ := by simp
      calc ‖1 - Complex.exp (4 * ((x_n : ℂ) + (y : ℂ) * Complex.I))‖
          ≤ (4 * (x_n + |y|)) * Real.exp (1 + Real.pi) :=
            h3.trans (mul_le_mul h1 (Real.exp_le_exp.mpr (h1.trans h2)) (Real.exp_pos _).le (by positivity))
        _ = M_diff * (x_n + |y|) := by dsimp only [M_diff]; ring
    have hdiff_outer : ∀ y : ℝ, |y| ≤ Real.pi / 4 →
        ‖1 - Complex.exp (4 * ((x_n : ℂ) + (y : ℂ) * Complex.I))‖ ≤ 1 + Real.exp (1 + Real.pi) := by
      intro y _
      calc ‖1 - Complex.exp (4 * ((x_n : ℂ) + (y : ℂ) * Complex.I))‖
          ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (4 * ((x_n : ℂ) + (y : ℂ) * Complex.I))‖ := norm_sub_le _ _
        _ = 1 + Real.exp (4 * x_n) := by rw [norm_one, Complex.norm_exp]; simp
        _ ≤ 1 + Real.exp (1 + Real.pi) := by linarith [Real.exp_le_exp.mpr (by linarith [Real.pi_pos] : 4 * x_n ≤ 1 + Real.pi)]
    have hsplit : ∫ y in (-(Real.pi / 4))..(Real.pi / 4), ‖f y‖ ≤
        Real.exp (-u * gridPt s n i) * (M_diff * E_u * ((airyScale s * u * G0 + G1) * (m ^ 2)⁻¹) +
          (Real.pi / 2) * (1 + Real.exp (1 + Real.pi)) * Real.exp (-c₂ * m ^ 2)) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.norm.intervalIntegrable (μ := volume) (-(Real.pi / 4)) (-ε))
        (hf_cont.norm.intervalIntegrable (μ := volume) (-ε) ε)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.norm.intervalIntegrable (μ := volume) (-(Real.pi / 4)) ε)
        (hf_cont.norm.intervalIntegrable (μ := volume) ε (Real.pi / 4))
      rw [← h2, ← h1]
      have hL : ∫ y in (-(Real.pi / 4))..(-ε), ‖f y‖ ≤
          Real.exp (-u * gridPt s n i) * ((Real.pi / 4 - ε) * (1 + Real.exp (1 + Real.pi)) * Real.exp (-c₂ * m ^ 2)) := by
        calc ∫ y in (-(Real.pi / 4))..(-ε), ‖f y‖
            ≤ ∫ _y in (-(Real.pi / 4))..(-ε),
                Real.exp (-u * gridPt s n i) * (1 + Real.exp (1 + Real.pi)) * Real.exp (-c₂ * m ^ 2) := by
              refine intervalIntegral.integral_mono_on (by linarith) (hf_cont.norm.intervalIntegrable _ _)
                intervalIntegrable_const fun y hy => ?_
              have hy_abs1 : ε ≤ |y| := by rw [abs_of_neg (by linarith [hy.2])]; linarith [hy.2]
              have hy_abs2 : |y| ≤ Real.pi / 4 := by rw [abs_of_neg (by linarith [hy.2])]; linarith [hy.1]
              dsimp only [f]; rw [norm_mul]
              calc ‖evenExpPoly n b ((x_n : ℂ) + (y : ℂ) * Complex.I) *
                      Complex.exp (-(((n : ℂ) - 2 * (i : ℂ)) * ((x_n : ℂ) + (y : ℂ) * Complex.I)))‖ *
                    ‖1 - Complex.exp (4 * ((x_n : ℂ) + (y : ℂ) * Complex.I))‖
                  ≤ (Real.exp (-u * gridPt s n i) * Real.exp (-c₂ * m ^ 2)) * (1 + Real.exp (1 + Real.pi)) :=
                    mul_le_mul ((hnorm_base y hy_abs2).trans (mul_le_mul_of_nonneg_left (houter_exp y hy_abs1 hy_abs2) (Real.exp_pos _).le))
                      (hdiff_outer y hy_abs2) (norm_nonneg _) (by positivity)
                _ = Real.exp (-u * gridPt s n i) * (1 + Real.exp (1 + Real.pi)) * Real.exp (-c₂ * m ^ 2) := by ring
          _ = Real.exp (-u * gridPt s n i) * ((Real.pi / 4 - ε) * (1 + Real.exp (1 + Real.pi)) * Real.exp (-c₂ * m ^ 2)) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hR : ∫ y in ε..(Real.pi / 4), ‖f y‖ ≤
          Real.exp (-u * gridPt s n i) * ((Real.pi / 4 - ε) * (1 + Real.exp (1 + Real.pi)) * Real.exp (-c₂ * m ^ 2)) := by
        calc ∫ y in ε..(Real.pi / 4), ‖f y‖
            ≤ ∫ _y in ε..(Real.pi / 4),
                Real.exp (-u * gridPt s n i) * (1 + Real.exp (1 + Real.pi)) * Real.exp (-c₂ * m ^ 2) := by
              refine intervalIntegral.integral_mono_on (by linarith) (hf_cont.norm.intervalIntegrable _ _)
                intervalIntegrable_const fun y hy => ?_
              have hy_abs1 : ε ≤ |y| := by rw [abs_of_pos (by linarith [hy.1])]; exact hy.1
              have hy_abs2 : |y| ≤ Real.pi / 4 := by rw [abs_of_pos (by linarith [hy.1])]; exact hy.2
              dsimp only [f]; rw [norm_mul]
              calc ‖evenExpPoly n b ((x_n : ℂ) + (y : ℂ) * Complex.I) *
                      Complex.exp (-(((n : ℂ) - 2 * (i : ℂ)) * ((x_n : ℂ) + (y : ℂ) * Complex.I)))‖ *
                    ‖1 - Complex.exp (4 * ((x_n : ℂ) + (y : ℂ) * Complex.I))‖
                  ≤ (Real.exp (-u * gridPt s n i) * Real.exp (-c₂ * m ^ 2)) * (1 + Real.exp (1 + Real.pi)) :=
                    mul_le_mul ((hnorm_base y hy_abs2).trans (mul_le_mul_of_nonneg_left (houter_exp y hy_abs1 hy_abs2) (Real.exp_pos _).le))
                      (hdiff_outer y hy_abs2) (norm_nonneg _) (by positivity)
                _ = Real.exp (-u * gridPt s n i) * (1 + Real.exp (1 + Real.pi)) * Real.exp (-c₂ * m ^ 2) := by ring
          _ = Real.exp (-u * gridPt s n i) * ((Real.pi / 4 - ε) * (1 + Real.exp (1 + Real.pi)) * Real.exp (-c₂ * m ^ 2)) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hM : ∫ y in (-ε)..ε, ‖f y‖ ≤
          Real.exp (-u * gridPt s n i) * (M_diff * E_u * ((airyScale s * u * G0 + G1) * (m ^ 2)⁻¹)) := by
        have hint_sum : IntervalIntegrable (fun y : ℝ =>
            (Real.exp (-u * gridPt s n i) * M_diff * E_u) *
              (x_n * Real.exp (-(2 * cubicCurvature s * airyScale s * u) * (m * y) ^ 2) +
                |y| * Real.exp (-(2 * cubicCurvature s * airyScale s * u) * (m * y) ^ 2))) volume (-ε) ε :=
          Continuous.intervalIntegrable (by fun_prop) _ _
        calc ∫ y in (-ε)..ε, ‖f y‖
            ≤ ∫ y in (-ε)..ε, (Real.exp (-u * gridPt s n i) * M_diff * E_u) *
                (x_n * Real.exp (-(2 * cubicCurvature s * airyScale s * u) * (m * y) ^ 2) +
                  |y| * Real.exp (-(2 * cubicCurvature s * airyScale s * u) * (m * y) ^ 2)) := by
              refine intervalIntegral.integral_mono_on (by linarith) (hf_cont.norm.intervalIntegrable _ _)
                hint_sum fun y hy => ?_
              have hy_abs : |y| ≤ ε := abs_le.mpr ⟨hy.1, hy.2⟩
              have hy_pi : |y| ≤ Real.pi / 4 := hy_abs.trans hε_lt.le
              dsimp only [f]; rw [norm_mul]
              calc ‖evenExpPoly n b ((x_n : ℂ) + (y : ℂ) * Complex.I) *
                      Complex.exp (-(((n : ℂ) - 2 * (i : ℂ)) * ((x_n : ℂ) + (y : ℂ) * Complex.I)))‖ *
                    ‖1 - Complex.exp (4 * ((x_n : ℂ) + (y : ℂ) * Complex.I))‖
                  ≤ (Real.exp (-u * gridPt s n i) * (E_u * Real.exp (-(2 * cubicCurvature s * airyScale s * u) * (m * y) ^ 2))) *
                      (M_diff * (x_n + |y|)) :=
                    mul_le_mul ((hnorm_base y hy_pi).trans (mul_le_mul_of_nonneg_left (hinner_exp y hy_abs) (Real.exp_pos _).le))
                      (hdiff_inner y hy_pi) (norm_nonneg _) (by positivity)
                _ = (Real.exp (-u * gridPt s n i) * M_diff * E_u) *
                      (x_n * Real.exp (-(2 * cubicCurvature s * airyScale s * u) * (m * y) ^ 2) +
                        |y| * Real.exp (-(2 * cubicCurvature s * airyScale s * u) * (m * y) ^ 2)) := by ring
          _ = (Real.exp (-u * gridPt s n i) * M_diff * E_u) *
                (x_n * (∫ y in (-ε)..ε, Real.exp (-(2 * cubicCurvature s * airyScale s * u) * (m * y) ^ 2)) +
                  ∫ y in (-ε)..ε, |y| * Real.exp (-(2 * cubicCurvature s * airyScale s * u) * (m * y) ^ 2)) := by
              rw [intervalIntegral.integral_const_mul,
                intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
                  (Continuous.intervalIntegrable (by fun_prop) _ _),
                intervalIntegral.integral_const_mul]
          _ ≤ (Real.exp (-u * gridPt s n i) * M_diff * E_u) * (x_n * (m⁻¹ * G0) + (m ^ 2)⁻¹ * G1) := by
              apply mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hG0_scale hx_pos.le) hG1_scale) (by positivity)
          _ = Real.exp (-u * gridPt s n i) * (M_diff * E_u * ((airyScale s * u * G0 + G1) * (m ^ 2)⁻¹)) := by
              dsimp only [x_n]; field_simp [hm_pos.ne']
      have hpos_e : 0 ≤ Real.exp (-u * gridPt s n i) * (1 + Real.exp (1 + Real.pi)) * Real.exp (-c₂ * m ^ 2) := by positivity
      nlinarith
    calc 2 / Real.pi * ‖∫ y in (-(Real.pi / 4))..(Real.pi / 4), f y‖
        ≤ 2 / Real.pi * ∫ y in (-(Real.pi / 4))..(Real.pi / 4), ‖f y‖ :=
          mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm (by linarith [Real.pi_pos])) (by positivity)
      _ ≤ 2 / Real.pi * (Real.exp (-u * gridPt s n i) *
            (M_diff * E_u * ((airyScale s * u * G0 + G1) * (m ^ 2)⁻¹) +
              (Real.pi / 2) * (1 + Real.exp (1 + Real.pi)) * Real.exp (-c₂ * m ^ 2))) :=
          mul_le_mul_of_nonneg_left hsplit (by positivity)
      _ = ((2 / Real.pi) * M_diff * E_u * (airyScale s * u * G0 + G1) * (m ^ 2)⁻¹ +
            (1 + Real.exp (1 + Real.pi)) * Real.exp (-c₂ * m ^ 2)) * Real.exp (-u * gridPt s n i) := by
          field_simp [Real.pi_ne_zero]
      _ ≤ ((2 / Real.pi) * M_diff * E_u * (airyScale s * u * G0 + G1) * (m ^ 2)⁻¹ +
            (1 + Real.exp (1 + Real.pi)) * ((1 / c₂) * (m ^ 2)⁻¹)) * Real.exp (-u * gridPt s n i) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          linarith [mul_le_mul_of_nonneg_left hexp_outer_le (by positivity : 0 ≤ 1 + Real.exp (1 + Real.pi))]
      _ ≤ C₂ * (n : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (-u * gridPt s n i) := by
          rw [hinv_m2]; apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          have hle_C : (2 / Real.pi) * M_diff * E_u * (airyScale s * u * G0 + G1) +
              (1 + Real.exp (1 + Real.pi)) * (1 / c₂) ≤ C₂ := by
            dsimp only [C₂]; linarith
          have hrew : (2 / Real.pi) * M_diff * E_u * (airyScale s * u * G0 + G1) * (m ^ 2)⁻¹ +
              (1 + Real.exp (1 + Real.pi)) * ((1 / c₂) * (m ^ 2)⁻¹) =
              ((2 / Real.pi) * M_diff * E_u * (airyScale s * u * G0 + G1) +
                (1 + Real.exp (1 + Real.pi)) * (1 / c₂)) * (m ^ 2)⁻¹ := by ring
          rw [hrew]; exact mul_le_mul_of_nonneg_right hle_C (by positivity)

/-! ### 2. Helly Selection for Pairs of Bounded Monotone CDFs -/

/-- Diagonal subsequence extraction for a countable family of bounded sequences in `[0, 1]`. -/
lemma exists_subseq_tendsto_countable (f : ℕ → ℕ → ℝ) (h0 : ∀ m k, 0 ≤ f m k) (h1 : ∀ m k, f m k ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m : ℕ, ∃ L : ℝ, Tendsto (fun k => f m (φ k)) atTop (nhds L) := by
  let Sub := {ψ : ℕ → ℕ // StrictMono ψ}
  have hstep' : ∀ (m : ℕ) (ψ : Sub),
      ∃ ψ' : Sub, (∃ L : ℝ, Tendsto (fun k => f m (ψ.1 (ψ'.1 k))) atTop (nhds L)) := by
    intro m ψ
    obtain ⟨L, _, ψ', hψ'_mono, hψ'_lim⟩ := isCompact_Icc.tendsto_subseq (x := fun k => f m (ψ.1 k))
      (fun k => ⟨h0 m (ψ.1 k), h1 m (ψ.1 k)⟩)
    exact ⟨⟨ψ', hψ'_mono⟩, L, hψ'_lim⟩
  choose g hg_lim using hstep'
  let chain : ℕ → Sub := Nat.rec ⟨id, strictMono_id⟩ fun m prev =>
    ⟨prev.1 ∘ (g m prev).1, prev.2.comp (g m prev).2⟩
  have hchain_sub : ∀ m d : ℕ, ∃ r : ℕ → ℕ, StrictMono r ∧ (chain (m + d)).1 = (chain m).1 ∘ r := by
    intro m d
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨r, hr, heq⟩ := ih
      refine ⟨r ∘ (g (m + d) (chain (m + d))).1, hr.comp (g (m + d) (chain (m + d))).2, ?_⟩
      change (chain (m + d)).1 ∘ (g (m + d) (chain (m + d))).1 = (chain m).1 ∘ (r ∘ (g (m + d) (chain (m + d))).1)
      rw [heq]; rfl
  let φ : ℕ → ℕ := fun k => (chain (k + 1)).1 k
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    dsimp only [φ]
    have hcomp : (chain (k + 2)).1 = (chain (k + 1)).1 ∘ (g (k + 1) (chain (k + 1))).1 := rfl
    rw [hcomp, Function.comp_apply]
    exact (chain (k + 1)).2 (lt_of_lt_of_le (Nat.lt_succ_self k) ((g (k + 1) (chain (k + 1))).2.id_le (k + 1)))
  refine ⟨φ, hφ_mono, fun m => ?_⟩
  obtain ⟨L, hL⟩ := hg_lim m (chain m)
  refine ⟨L, ?_⟩
  rw [Metric.tendsto_atTop] at hL ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hL ε hε
  refine ⟨max K m, fun k hk => ?_⟩
  have hkm : m ≤ k := le_trans (le_max_right _ _) hk
  have hkK : K ≤ k := le_trans (le_max_left _ _) hk
  have hstep_k : ∃ r : ℕ → ℕ, StrictMono r ∧ (chain (k + 1)).1 = (chain (m + 1)).1 ∘ r := by
    have : k + 1 = (m + 1) + (k - m) := by omega
    rw [this]; exact hchain_sub (m + 1) (k - m)
  obtain ⟨r, hr_mono, hr_eq⟩ := hstep_k
  have hval : φ k = (chain m).1 ((g m (chain m)).1 (r k)) := by
    dsimp only [φ]; rw [hr_eq, Function.comp_apply]; rfl
  rw [hval]
  exact hK (r k) (le_trans hkK (hr_mono.id_le k))

/-- Build a `StieltjesFunction ℝ` from a monotone function `L : ℚ → ℝ` bounded in `[0, 1]`. -/
noncomputable def stieltjesOfRat (L : ℚ → ℝ) (hmono : Monotone L) (h0 : ∀ q, 0 ≤ L q) (h1 : ∀ q, L q ≤ 1) :
    StieltjesFunction ℝ where
  toFun x := sInf ((fun q : ℚ => L q) '' {q : ℚ | x < (q : ℝ)})
  mono' := by
    intro x y hxy
    apply csInf_le_csInf
    · refine ⟨0, ?_⟩; rintro _ ⟨q, _, rfl⟩; exact h0 q
    · obtain ⟨q, hq⟩ := exists_rat_gt y; exact ⟨L q, q, hq, rfl⟩
    · rintro _ ⟨q, hq, rfl⟩; exact ⟨q, lt_of_le_of_lt hxy hq, rfl⟩
  right_continuous' := by
    intro x
    let G : ℝ → ℝ := fun z => sInf ((fun q : ℚ => L q) '' {q : ℚ | z < (q : ℝ)})
    have hG_mono : Monotone G := by
      intro a b hab
      apply csInf_le_csInf
      · refine ⟨0, ?_⟩; rintro _ ⟨q, _, rfl⟩; exact h0 q
      · obtain ⟨q, hq⟩ := exists_rat_gt b; exact ⟨L q, q, hq, rfl⟩
      · rintro _ ⟨q, hq, rfl⟩; exact ⟨q, lt_of_le_of_lt hab hq, rfl⟩
    have hG_le : ∀ z (q : ℚ), z < (q : ℝ) → G z ≤ L q := fun z q hq =>
      csInf_le ⟨0, by rintro _ ⟨r, _, rfl⟩; exact h0 r⟩ ⟨q, hq, rfl⟩
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hne : ((fun q : ℚ => L q) '' {q : ℚ | x < (q : ℝ)}).Nonempty := by
      obtain ⟨q, hq⟩ := exists_rat_gt x; exact ⟨L q, q, hq, rfl⟩
    obtain ⟨_, ⟨q, hq, rfl⟩, hq_lt⟩ := Real.lt_sInf_add_pos hne hε
    have hq_gt : x < (q : ℝ) := hq
    refine ⟨(q : ℝ) - x, by linarith, fun y hy hdist => ?_⟩
    have hxy : x ≤ y := hy
    have hyq : y < (q : ℝ) := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)] at hdist; linarith
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hG_mono hxy))]
    have : G y ≤ L q := hG_le y q hyq
    linarith

lemma stieltjesOfRat_bounds (L : ℚ → ℝ) (hmono : Monotone L) (h0 : ∀ q, 0 ≤ L q) (h1 : ∀ q, L q ≤ 1) (x : ℝ) :
    0 ≤ stieltjesOfRat L hmono h0 h1 x ∧ stieltjesOfRat L hmono h0 h1 x ≤ 1 := by
  obtain ⟨q, hq⟩ := exists_rat_gt x
  unfold stieltjesOfRat
  change 0 ≤ sInf ((fun r : ℚ => L r) '' {r : ℚ | x < (r : ℝ)}) ∧
    sInf ((fun r : ℚ => L r) '' {r : ℚ | x < (r : ℝ)}) ≤ 1
  have hne : ((fun r : ℚ => L r) '' {r : ℚ | x < (r : ℝ)}).Nonempty := ⟨L q, q, hq, rfl⟩
  have hbdd : BddBelow ((fun r : ℚ => L r) '' {r : ℚ | x < (r : ℝ)}) :=
    ⟨0, by rintro _ ⟨r, _, rfl⟩; exact h0 r⟩
  constructor
  · exact le_csInf hne (by rintro _ ⟨r, _, rfl⟩; exact h0 r)
  · exact (csInf_le hbdd ⟨q, hq, rfl⟩).trans (h1 q)

lemma stieltjesOfRat_tendsto_at_cont {G_k : ℕ → ℝ → ℝ} (hmono_k : ∀ k, Monotone (G_k k))
    {L : ℚ → ℝ} (hmono : Monotone L) (h0 : ∀ q, 0 ≤ L q) (h1 : ∀ q, L q ≤ 1)
    (hlim : ∀ q : ℚ, Tendsto (fun k => G_k k (q : ℝ)) atTop (nhds (L q)))
    {x : ℝ} (hcont : ContinuousAt (stieltjesOfRat L hmono h0 h1) x) :
    Tendsto (fun k => G_k k x) atTop (nhds (stieltjesOfRat L hmono h0 h1 x)) := by
  let G := stieltjesOfRat L hmono h0 h1
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hball⟩ := hcont (ε / 2) (by positivity)
  obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (show x - δ < x by linarith)
  obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (show x < x + δ by linarith)
  obtain ⟨q₁', hq₁'_lo, hq₁'_hi⟩ := exists_rat_btwn (show x - δ < (q₁ : ℝ) by linarith)
  obtain ⟨q₂', hq₂'_lo, hq₂'_hi⟩ := exists_rat_btwn (show (q₂ : ℝ) < x + δ by linarith)
  have hGq₁' : G x - ε / 2 < G (q₁' : ℝ) := by
    have := hball (show dist (q₁' : ℝ) x < δ by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]
  have hGq₂' : G (q₂' : ℝ) < G x + ε / 2 := by
    have := hball (show dist (q₂' : ℝ) x < δ by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
  have hG_le_L : ∀ z (q : ℚ), z < (q : ℝ) → G z ≤ L q := fun z q hq =>
    csInf_le ⟨0, by rintro _ ⟨r, _, rfl⟩; exact h0 r⟩ ⟨q, hq, rfl⟩
  have hL_le_G : ∀ (q : ℚ) z, (q : ℝ) < z → L q ≤ G z := by
    intro q z hqz
    obtain ⟨r, hr⟩ := exists_rat_gt z
    change L q ≤ sInf ((fun r' : ℚ => L r') '' {r' : ℚ | z < (r' : ℝ)})
    have hne : ((fun r' : ℚ => L r') '' {r' : ℚ | z < (r' : ℝ)}).Nonempty := ⟨L r, r, hr, rfl⟩
    exact le_csInf hne (by
      rintro _ ⟨r', hr', rfl⟩
      exact hmono (Rat.cast_le.mp (lt_trans hqz hr').le))
  have hLq₁ : G x - ε / 2 < L q₁ := lt_of_lt_of_le hGq₁' (hG_le_L (q₁' : ℝ) q₁ hq₁'_hi)
  have hLq₂ : L q₂ < G x + ε / 2 := lt_of_le_of_lt (hL_le_G q₂ (q₂' : ℝ) hq₂'_lo) hGq₂'
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp (hlim q₁) (ε / 2) (by positivity)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp (hlim q₂) (ε / 2) (by positivity)
  refine ⟨max K₁ K₂, fun k hk => ?_⟩
  have h1k := hK₁ k (le_trans (le_max_left _ _) hk)
  have h2k := hK₂ k (le_trans (le_max_right _ _) hk)
  rw [Real.dist_eq] at h1k h2k ⊢
  have hlo : G_k k (q₁ : ℝ) ≤ G_k k x := hmono_k k hq₁_hi.le
  have hhi : G_k k x ≤ G_k k (q₂ : ℝ) := hmono_k k hq₂_lo.le
  rw [abs_lt]
  constructor
  · linarith [(abs_lt.mp h1k).1]
  · linarith [(abs_lt.mp h2k).2]

lemma stieltjesOfRat_isFiniteMeasure (L : ℚ → ℝ) (hmono : Monotone L) (h0 : ∀ q, 0 ≤ L q) (h1 : ∀ q, L q ≤ 1) :
    IsFiniteMeasure (stieltjesOfRat L hmono h0 h1).measure ∧
      (stieltjesOfRat L hmono h0 h1).measure Set.univ ≤ 1 := by
  let G := stieltjesOfRat L hmono h0 h1
  have hbdd_top : BddAbove (Set.range G) := ⟨1, by rintro _ ⟨x, rfl⟩; exact (stieltjesOfRat_bounds L hmono h0 h1 x).2⟩
  have hbdd_bot : BddBelow (Set.range G) := ⟨0, by rintro _ ⟨x, rfl⟩; exact (stieltjesOfRat_bounds L hmono h0 h1 x).1⟩
  have hlim_top : Tendsto G atTop (nhds (⨆ x : ℝ, G x)) := tendsto_atTop_ciSup G.mono hbdd_top
  have hlim_bot : Tendsto G atBot (nhds (⨅ x : ℝ, G x)) := tendsto_atBot_ciInf G.mono hbdd_bot
  have huniv : G.measure Set.univ = ENNReal.ofReal ((⨆ x : ℝ, G x) - (⨅ x : ℝ, G x)) := by
    have hsplit : (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 := (Set.Iic_union_Ioi (a := (0 : ℝ))).symm
    rw [hsplit, measure_union (Set.Iic_disjoint_Ioi (le_refl _)) measurableSet_Ioi,
      G.measure_Iic hlim_bot 0, G.measure_Ioi hlim_top 0, ← ENNReal.ofReal_add]
    · congr 1; ring
    · exact sub_nonneg.mpr (ciInf_le hbdd_bot 0)
    · exact sub_nonneg.mpr (le_ciSup hbdd_top 0)
  have hsup_le : (⨆ x : ℝ, G x) ≤ 1 := ciSup_le fun x => (stieltjesOfRat_bounds L hmono h0 h1 x).2
  have hinf_ge : 0 ≤ (⨅ x : ℝ, G x) := le_ciInf fun x => (stieltjesOfRat_bounds L hmono h0 h1 x).1
  have hle1 : G.measure Set.univ ≤ 1 := by
    rw [huniv, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact ⟨⟨lt_of_le_of_lt hle1 ENNReal.one_lt_top⟩, hle1⟩

/-- Every nonempty open interval `(a, b)` contains a joint continuity point of two monotone functions. -/
lemma exists_joint_cont_btwn {G₁ G₂ : ℝ → ℝ} (h1 : Monotone G₁) (h2 : Monotone G₂)
    {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Set.Ioo a b, ContinuousAt G₁ x ∧ ContinuousAt G₂ x := by
  have hc1 : {x : ℝ | ¬ ContinuousAt G₁ x}.Countable := h1.countable_not_continuousAt
  have hc2 : {x : ℝ | ¬ ContinuousAt G₂ x}.Countable := h2.countable_not_continuousAt
  have hc : ({x : ℝ | ¬ ContinuousAt G₁ x} ∪ {x : ℝ | ¬ ContinuousAt G₂ x}).Countable := hc1.union hc2
  have hunc : ¬ (Set.Ioo a b).Countable := by
    intro hcnt
    have hcard := hcnt.le_aleph0
    have hlt := Cardinal.aleph0_lt_continuum
    rw [Cardinal.mk_Ioo_real hab] at hcard
    exact not_lt_of_ge hcard hlt
  have hne : (Set.Ioo a b \ ({x : ℝ | ¬ ContinuousAt G₁ x} ∪ {x : ℝ | ¬ ContinuousAt G₂ x})).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hempty
    exact hunc (hc.mono hempty)
  obtain ⟨x, hx_ioo, hx_not⟩ := hne
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hx_not
  exact ⟨x, hx_ioo, hx_not.1, hx_not.2⟩

/-- Convergence of `∫_{Ioc a b} f ∂ν_k → ∫_{Ioc a b} f ∂μ` for continuous `f : ℝ → ℂ`
when `ν_k (Ioc c d) → μ (Ioc c d)` for all joint continuity points `c < d`. -/
private lemma tendsto_finset_sum_aux {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℕ → E} {a : ι → E}
    (h : ∀ i ∈ s, Tendsto (f i) atTop (nhds (a i))) :
    Tendsto (fun k => ∑ i ∈ s, f i k) atTop (nhds (∑ i ∈ s, a i)) := by
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

set_option maxHeartbeats 400000 in
lemma tendsto_setIntegral_Ioc_of_cdf
    {ν : ℕ → Measure ℝ} {μ : Measure ℝ} [∀ k, IsFiniteMeasure (ν k)] [IsFiniteMeasure μ]
    (hν_le : ∀ k, (ν k Set.univ).toReal ≤ 1) (hμ_le : (μ Set.univ).toReal ≤ 1)
    {G₁ G₂ : ℝ → ℝ} (hG₁ : Monotone G₁) (hG₂ : Monotone G₂)
    (hIoc : ∀ c d : ℝ, c ≤ d → ContinuousAt G₁ c → ContinuousAt G₂ c →
      ContinuousAt G₁ d → ContinuousAt G₂ d →
      Tendsto (fun k => (ν k (Set.Ioc c d)).toReal) atTop (nhds ((μ (Set.Ioc c d)).toReal)))
    {a b : ℝ} (hab : a < b) (ha1 : ContinuousAt G₁ a) (ha2 : ContinuousAt G₂ a)
    (hb1 : ContinuousAt G₁ b) (hb2 : ContinuousAt G₂ b)
    {f : ℝ → ℂ} (hf : Continuous f) :
    Tendsto (fun k => ∫ x in Set.Ioc a b, f x ∂(ν k)) atTop (nhds (∫ x in Set.Ioc a b, f x ∂μ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Uniform continuity of `f` on compact `[a, b]`:
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous (hf.continuousOn (s := Set.Icc a b))
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_uc⟩ := huc (ε / 4) (by positivity)
  -- Partition `(a, b]` into `M` subintervals `(p j, p (j+1)]` of length `< δ` with joint continuity endpoints:
  let M : ℕ := Nat.ceil ((b - a) / (δ / 2)) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hstep_lt : (b - a) / (M : ℝ) < δ / 2 := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)]
    have h1 : (b - a) / (δ / 2) < (M : ℝ) := by
      dsimp only [M]; push_cast; linarith [Nat.le_ceil ((b - a) / (δ / 2))]
    have := (div_lt_iff₀ (by positivity : 0 < δ / 2)).mp h1
    linarith
  -- Choose `p : Fin (M + 1) → ℝ` with `p 0 = a`, `p M = b`, and `p j ∈ (a + (j - 1/4) h, a + (j + 1/4) h)` for `0 < j < M`:
  let h : ℝ := (b - a) / (M : ℝ)
  have hh_pos : 0 < h := div_pos (by linarith) (Nat.cast_pos.mpr hM_pos)
  have hex_p : ∀ j : Fin (M + 1), ∃ x : ℝ,
      (j.1 = 0 → x = a) ∧ (j.1 = M → x = b) ∧
      (0 < j.1 → j.1 < M → x ∈ Set.Ioo (a + ((j.1 : ℝ) - 1 / 4) * h) (a + ((j.1 : ℝ) + 1 / 4) * h)) ∧
      ContinuousAt G₁ x ∧ ContinuousAt G₂ x := by
    intro j
    by_cases h0 : j.1 = 0
    · exact ⟨a, fun _ => rfl, fun hM => by omega, fun hlt => by omega, ha1, ha2⟩
    · by_cases hM : j.1 = M
      · exact ⟨b, fun h0' => by omega, fun _ => rfl, fun _ hlt => by omega, hb1, hb2⟩
      · obtain ⟨x, hx, h1, h2⟩ := exists_joint_cont_btwn hG₁ hG₂
          (show a + ((j.1 : ℝ) - 1 / 4) * h < a + ((j.1 : ℝ) + 1 / 4) * h by nlinarith)
        exact ⟨x, fun h0' => absurd h0' h0, fun hM' => absurd hM' hM, fun _ _ => hx, h1, h2⟩
  choose p hp0 hpM hpmid hp1 hp2 using hex_p
  have hp_lt : ∀ j : Fin M, p j.castSucc < p j.succ := by
    intro j
    have hjlt := j.isLt
    have hcs : j.castSucc.1 = j.1 := rfl
    have hsc : j.succ.1 = j.1 + 1 := rfl
    by_cases h0 : j.1 = 0
    · rw [hp0 j.castSucc h0]
      by_cases h1 : j.1 + 1 = M
      · rw [hpM j.succ h1]; exact hab
      · have hm := hpmid j.succ (by omega) (by omega)
        have : (j.succ.1 : ℝ) = 1 := by simp [h0]
        rw [this] at hm; nlinarith [hm.1]
    · by_cases h1 : j.1 + 1 = M
      · rw [hpM j.succ h1]
        have hm := hpmid j.castSucc (by omega) (by omega)
        have hM_eq : a + (M : ℝ) * h = b := by
          dsimp only [h]; field_simp [(Nat.cast_pos.mpr hM_pos).ne']; ring
        have hj_le : (j.castSucc.1 : ℝ) + 1 = (M : ℝ) := by exact_mod_cast h1
        nlinarith [hm.2]
      · have hm1 := hpmid j.castSucc (by omega) (by omega)
        have hm2 := hpmid j.succ (by omega) (by omega)
        have hsucc : (j.succ.1 : ℝ) = (j.castSucc.1 : ℝ) + 1 := by simp
        rw [hsucc] at hm2; nlinarith [hm1.2, hm2.1]
  have hp_diff : ∀ j : Fin M, p j.succ - p j.castSucc < δ := by
    intro j
    have hjlt := j.isLt
    have hcs : j.castSucc.1 = j.1 := rfl
    have hsc : j.succ.1 = j.1 + 1 := rfl
    have hM_eq : a + (M : ℝ) * h = b := by
      dsimp only [h]; field_simp [(Nat.cast_pos.mpr hM_pos).ne']; ring
    by_cases h0 : j.1 = 0
    · rw [hp0 j.castSucc h0]
      by_cases h1 : j.1 + 1 = M
      · rw [hpM j.succ h1]
        have hM1 : (M : ℝ) = 1 := by exact_mod_cast (show M = 1 by omega)
        nlinarith
      · have hm := hpmid j.succ (by omega) (by omega)
        have : (j.succ.1 : ℝ) = 1 := by simp [h0]
        rw [this] at hm; nlinarith [hm.2]
    · by_cases h1 : j.1 + 1 = M
      · rw [hpM j.succ h1]
        have hm := hpmid j.castSucc (by omega) (by omega)
        have hj_le : (j.castSucc.1 : ℝ) + 1 = (M : ℝ) := by exact_mod_cast h1
        nlinarith [hm.1]
      · have hm1 := hpmid j.castSucc (by omega) (by omega)
        have hm2 := hpmid j.succ (by omega) (by omega)
        have hsucc : (j.succ.1 : ℝ) = (j.castSucc.1 : ℝ) + 1 := by simp
        rw [hsucc] at hm2; nlinarith [hm1.1, hm2.2]
  have hp_mem : ∀ j : Fin (M + 1), p j ∈ Set.Icc a b := by
    intro j
    have hM_eq : a + (M : ℝ) * h = b := by
      dsimp only [h]; field_simp [(Nat.cast_pos.mpr hM_pos).ne']; ring
    by_cases h0 : j.1 = 0
    · rw [hp0 j h0]; exact ⟨le_refl a, hab.le⟩
    · by_cases hM : j.1 = M
      · rw [hpM j hM]; exact ⟨hab.le, le_refl b⟩
      · have hm := hpmid j (by omega) (by omega)
        have hj1 : (1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast (show 1 ≤ j.1 by omega)
        have hjM : (j.1 : ℝ) ≤ (M : ℝ) - 1 := by
          have : j.1 + 1 ≤ M := by omega
          have : (j.1 : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast this
          linarith
        exact ⟨by nlinarith [hm.1], by nlinarith [hm.2]⟩
  -- For ANY finite measure `ρ` with `(ρ Set.univ).toReal ≤ 1`, `∫_{Ioc a b} f ∂ρ` is within `ε / 4` of the Riemann sum:
  have happrox : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ], (ρ Set.univ).toReal ≤ 1 →
      ‖(∫ x in Set.Ioc a b, f x ∂ρ) -
        ∑ j : Fin M, ((ρ (Set.Ioc (p j.castSucc) (p j.succ))).toReal : ℂ) * f (p j.succ)‖ ≤ ε / 4 := by
    intro ρ _ hρ1
    -- Split `∫_{Ioc a b} f ∂ρ = ∑ j : Fin M, ∫_{Ioc (p j) (p (j+1))} f ∂ρ` by induction on `m ≤ M`:
    have hsplit_int : ∀ (m : ℕ) (hm : m ≤ M),
        ∫ x in Set.Ioc a (p ⟨m, Nat.lt_succ_of_le hm⟩), f x ∂ρ =
          ∑ j : Fin m, ∫ x in Set.Ioc (p ⟨j.1, by omega⟩) (p ⟨j.1 + 1, by omega⟩), f x ∂ρ := by
      intro m hm
      induction m with
      | zero =>
        rw [hp0 ⟨0, Nat.lt_succ_of_le hm⟩ rfl, Set.Ioc_self, setIntegral_empty, Fin.sum_univ_zero]
      | succ m ih =>
        have hle1 : a ≤ p ⟨m, by omega⟩ := (hp_mem ⟨m, by omega⟩).1
        have hlt2 : p ⟨m, by omega⟩ < p ⟨m + 1, Nat.lt_succ_of_le hm⟩ := hp_lt ⟨m, by omega⟩
        have hunion : Set.Ioc a (p ⟨m + 1, Nat.lt_succ_of_le hm⟩) =
            Set.Ioc a (p ⟨m, by omega⟩) ∪ Set.Ioc (p ⟨m, by omega⟩) (p ⟨m + 1, Nat.lt_succ_of_le hm⟩) :=
          (Set.Ioc_union_Ioc_eq_Ioc hle1 hlt2.le).symm
        have hdisj : Disjoint (Set.Ioc a (p ⟨m, by omega⟩)) (Set.Ioc (p ⟨m, by omega⟩) (p ⟨m + 1, Nat.lt_succ_of_le hm⟩)) :=
          Set.Ioc_disjoint_Ioc_of_le (le_refl _)
        have hint1 : IntegrableOn f (Set.Ioc a (p ⟨m, by omega⟩)) ρ :=
          (hf.continuousOn.integrableOn_Icc (μ := ρ)).mono_set Set.Ioc_subset_Icc_self
        have hint2 : IntegrableOn f (Set.Ioc (p ⟨m, by omega⟩) (p ⟨m + 1, Nat.lt_succ_of_le hm⟩)) ρ :=
          (hf.continuousOn.integrableOn_Icc (μ := ρ)).mono_set Set.Ioc_subset_Icc_self
        rw [hunion, setIntegral_union hdisj measurableSet_Ioc hint1 hint2, ih (by omega), Fin.sum_univ_castSucc]
        rfl
    have htot := hsplit_int M (le_refl M)
    rw [hpM ⟨M, Nat.lt_succ_self M⟩ rfl] at htot
    rw [htot, ← Finset.sum_sub_distrib]
    calc ‖∑ j : Fin M, ((∫ x in Set.Ioc (p j.castSucc) (p j.succ), f x ∂ρ) -
            ((ρ (Set.Ioc (p j.castSucc) (p j.succ))).toReal : ℂ) * f (p j.succ))‖
        ≤ ∑ j : Fin M, ‖(∫ x in Set.Ioc (p j.castSucc) (p j.succ), f x ∂ρ) -
            ((ρ (Set.Ioc (p j.castSucc) (p j.succ))).toReal : ℂ) * f (p j.succ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j : Fin M, (ε / 4) * (ρ (Set.Ioc (p j.castSucc) (p j.succ))).toReal := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hconst : ((ρ (Set.Ioc (p j.castSucc) (p j.succ))).toReal : ℂ) * f (p j.succ) =
              ∫ _x in Set.Ioc (p j.castSucc) (p j.succ), f (p j.succ) ∂ρ := by
            rw [setIntegral_const, Measure.real_def, Complex.real_smul]
          rw [hconst, ← integral_sub
            ((hf.continuousOn.integrableOn_Icc (μ := ρ)).mono_set Set.Ioc_subset_Icc_self)
            (integrableOn_const (hs := measure_ne_top ρ _))]
          calc ‖∫ x in Set.Ioc (p j.castSucc) (p j.succ), (f x - f (p j.succ)) ∂ρ‖
              ≤ ∫ x in Set.Ioc (p j.castSucc) (p j.succ), ‖f x - f (p j.succ)‖ ∂ρ :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ _x in Set.Ioc (p j.castSucc) (p j.succ), (ε / 4) ∂ρ := by
                refine setIntegral_mono_on
                  (((hf.sub continuous_const).norm.continuousOn.integrableOn_Icc (μ := ρ)).mono_set Set.Ioc_subset_Icc_self)
                  (integrableOn_const (hs := measure_ne_top ρ _)) measurableSet_Ioc fun x hx => ?_
                have hx_ab : x ∈ Set.Icc a b :=
                  ⟨le_trans (hp_mem j.castSucc).1 hx.1.le, le_trans hx.2 (hp_mem j.succ).2⟩
                have hdist_x : dist x (p j.succ) < δ := by
                  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2)]
                  linarith [hx.1, hp_diff j]
                have hlt := hδ_uc x hx_ab (p j.succ) (hp_mem j.succ) hdist_x
                rw [dist_eq_norm] at hlt; exact hlt.le
            _ = (ε / 4) * (ρ (Set.Ioc (p j.castSucc) (p j.succ))).toReal := by
                rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
      _ = (ε / 4) * ∑ j : Fin M, (ρ (Set.Ioc (p j.castSucc) (p j.succ))).toReal := by
          rw [← Finset.mul_sum]
      _ ≤ (ε / 4) * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hsum_meas : ∀ (m : ℕ) (hm : m ≤ M),
              ∑ j : Fin m, (ρ (Set.Ioc (p ⟨j.1, by omega⟩) (p ⟨j.1 + 1, by omega⟩))).toReal =
                (ρ (Set.Ioc a (p ⟨m, Nat.lt_succ_of_le hm⟩))).toReal := by
            intro m hm
            induction m with
            | zero => rw [Fin.sum_univ_zero, hp0 ⟨0, Nat.lt_succ_of_le hm⟩ rfl, Set.Ioc_self, measure_empty, ENNReal.toReal_zero]
            | succ m ih =>
              rw [Fin.sum_univ_castSucc]
              have hle1 : a ≤ p ⟨m, by omega⟩ := (hp_mem ⟨m, by omega⟩).1
              have hlt2 : p ⟨m, by omega⟩ < p ⟨m + 1, Nat.lt_succ_of_le hm⟩ := hp_lt ⟨m, by omega⟩
              have hunion : Set.Ioc a (p ⟨m + 1, Nat.lt_succ_of_le hm⟩) =
                  Set.Ioc a (p ⟨m, by omega⟩) ∪ Set.Ioc (p ⟨m, by omega⟩) (p ⟨m + 1, Nat.lt_succ_of_le hm⟩) :=
                (Set.Ioc_union_Ioc_eq_Ioc hle1 hlt2.le).symm
              rw [hunion, measure_union (Set.Ioc_disjoint_Ioc_of_le (le_refl _)) measurableSet_Ioc,
                ENNReal.toReal_add (measure_ne_top ρ _) (measure_ne_top ρ _), ← ih (by omega)]
              rfl
          have hsm : ∑ j : Fin M, (ρ (Set.Ioc (p j.castSucc) (p j.succ))).toReal = (ρ (Set.Ioc a b)).toReal := by
            have h := hsum_meas M (le_refl M)
            rwa [hpM ⟨M, Nat.lt_succ_self M⟩ rfl] at h
          rw [hsm]
          exact (ENNReal.toReal_mono (measure_ne_top ρ Set.univ) (measure_mono (Set.subset_univ _))).trans hρ1
      _ = ε / 4 := mul_one _
  -- The Riemann sums converge as `k → ∞`!
  have hsum_lim : Tendsto (fun k => ∑ j : Fin M, ((ν k (Set.Ioc (p j.castSucc) (p j.succ))).toReal : ℂ) * f (p j.succ))
      atTop (nhds (∑ j : Fin M, ((μ (Set.Ioc (p j.castSucc) (p j.succ))).toReal : ℂ) * f (p j.succ))) := by
    refine tendsto_finset_sum_aux Finset.univ fun j _ => ?_
    have h1 := hIoc (p j.castSucc) (p j.succ) (hp_lt j).le (hp1 j.castSucc) (hp2 j.castSucc) (hp1 j.succ) (hp2 j.succ)
    exact (Complex.continuous_ofReal.tendsto _ |>.comp h1).mul_const (f (p j.succ))
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hsum_lim (ε / 2) (by positivity)
  refine ⟨K, fun k hk => ?_⟩
  rw [dist_eq_norm]
  have h1 := happrox (ν k) (hν_le k)
  have h2 := happrox μ hμ_le
  have h3 := hK k hk
  rw [dist_eq_norm] at h3
  have htri : ‖(∫ x in Set.Ioc a b, f x ∂(ν k)) - ∫ x in Set.Ioc a b, f x ∂μ‖ ≤
      ‖(∫ x in Set.Ioc a b, f x ∂(ν k)) - ∑ j : Fin M, ((ν k (Set.Ioc (p j.castSucc) (p j.succ))).toReal : ℂ) * f (p j.succ)‖ +
      ‖(∑ j : Fin M, ((ν k (Set.Ioc (p j.castSucc) (p j.succ))).toReal : ℂ) * f (p j.succ)) -
        (∑ j : Fin M, ((μ (Set.Ioc (p j.castSucc) (p j.succ))).toReal : ℂ) * f (p j.succ))‖ +
      ‖(∫ x in Set.Ioc a b, f x ∂μ) - ∑ j : Fin M, ((μ (Set.Ioc (p j.castSucc) (p j.succ))).toReal : ℂ) * f (p j.succ)‖ := by
    have hsub : (∫ x in Set.Ioc a b, f x ∂(ν k)) - ∫ x in Set.Ioc a b, f x ∂μ =
        ((∫ x in Set.Ioc a b, f x ∂(ν k)) - ∑ j : Fin M, ((ν k (Set.Ioc (p j.castSucc) (p j.succ))).toReal : ℂ) * f (p j.succ)) +
        ((∑ j : Fin M, ((ν k (Set.Ioc (p j.castSucc) (p j.succ))).toReal : ℂ) * f (p j.succ)) -
          (∑ j : Fin M, ((μ (Set.Ioc (p j.castSucc) (p j.succ))).toReal : ℂ) * f (p j.succ))) -
        ((∫ x in Set.Ioc a b, f x ∂μ) - ∑ j : Fin M, ((μ (Set.Ioc (p j.castSucc) (p j.succ))).toReal : ℂ) * f (p j.succ)) := by
      ring
    rw [hsub]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

/-! ### 3. Mass-Leakage Lemma (Lemma 2) -/

/-- Discrete positive/negative measures attached to a dual vector `b : Fin n → ℝ`. -/
noncomputable def posGridMeasure (s : ℝ) (n : ℕ) (b : Fin n → ℝ) : Measure ℝ :=
  ∑ i : Fin (n + 1),
    if Even i.1 then ENNReal.ofReal (max (evenNormCoeff n b (i.1 : ℤ)) 0) • Measure.dirac (gridPt s n (i.1 : ℤ))
    else 0

noncomputable def negGridMeasure (s : ℝ) (n : ℕ) (b : Fin n → ℝ) : Measure ℝ :=
  ∑ i : Fin (n + 1),
    if Even i.1 then ENNReal.ofReal (max (-evenNormCoeff n b (i.1 : ℤ)) 0) • Measure.dirac (gridPt s n (i.1 : ℤ))
    else 0

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α] [DecidableEq ι]
    (s : Finset ι) (μ : ι → Measure α) (S : Set α) :
    (∑ i ∈ s, μ i) S = ∑ i ∈ s, μ i S := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.add_apply, ih]

lemma posGridMeasure_apply (s : ℝ) (n : ℕ) (b : Fin n → ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    posGridMeasure s n b S =
      ∑ i : Fin (n + 1),
        if Even i.1 then
          if gridPt s n (i.1 : ℤ) ∈ S then ENNReal.ofReal (max (evenNormCoeff n b (i.1 : ℤ)) 0) else 0
        else 0 := by
  unfold posGridMeasure
  rw [measure_finset_sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hev hmem
  · simp [Measure.dirac_apply' _ hS, Set.indicator_of_mem hmem]
  · simp [Measure.dirac_apply' _ hS, Set.indicator_of_notMem hmem]
  · simp

lemma negGridMeasure_apply (s : ℝ) (n : ℕ) (b : Fin n → ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    negGridMeasure s n b S =
      ∑ i : Fin (n + 1),
        if Even i.1 then
          if gridPt s n (i.1 : ℤ) ∈ S then ENNReal.ofReal (max (-evenNormCoeff n b (i.1 : ℤ)) 0) else 0
        else 0 := by
  unfold negGridMeasure
  rw [measure_finset_sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hev hmem
  · simp [Measure.dirac_apply' _ hS, Set.indicator_of_mem hmem]
  · simp [Measure.dirac_apply' _ hS, Set.indicator_of_notMem hmem]
  · simp

lemma posGridMeasure_toReal_apply (s : ℝ) (n : ℕ) (b : Fin n → ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    (posGridMeasure s n b S).toReal =
      ∑ i : Fin (n + 1),
        if Even i.1 then
          if gridPt s n (i.1 : ℤ) ∈ S then max (evenNormCoeff n b (i.1 : ℤ)) 0 else 0
        else 0 := by
  rw [posGridMeasure_apply s n b hS, ENNReal.toReal_sum (fun i _ => by split_ifs <;> simp)]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : Even i.1
  · by_cases h2 : gridPt s n (i.1 : ℤ) ∈ S
    · simp only [h1, h2, ↓reduceIte]
      exact ENNReal.toReal_ofReal (le_max_right _ _)
    · simp [h1, h2]
  · simp [h1]

lemma negGridMeasure_toReal_apply (s : ℝ) (n : ℕ) (b : Fin n → ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    (negGridMeasure s n b S).toReal =
      ∑ i : Fin (n + 1),
        if Even i.1 then
          if gridPt s n (i.1 : ℤ) ∈ S then max (-evenNormCoeff n b (i.1 : ℤ)) 0 else 0
        else 0 := by
  rw [negGridMeasure_apply s n b hS, ENNReal.toReal_sum (fun i _ => by split_ifs <;> simp)]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : Even i.1
  · by_cases h2 : gridPt s n (i.1 : ℤ) ∈ S
    · simp only [h1, h2, ↓reduceIte]
      exact ENNReal.toReal_ofReal (le_max_right _ _)
    · simp [h1, h2]
  · simp [h1]

lemma isFiniteMeasure_posGridMeasure (s : ℝ) (n : ℕ) (b : Fin n → ℝ) :
    IsFiniteMeasure (posGridMeasure s n b) := by
  constructor
  rw [posGridMeasure_apply s n b MeasurableSet.univ]
  exact ENNReal.sum_lt_top.mpr fun i _ => by split_ifs <;> simp

lemma isFiniteMeasure_negGridMeasure (s : ℝ) (n : ℕ) (b : Fin n → ℝ) :
    IsFiniteMeasure (negGridMeasure s n b) := by
  constructor
  rw [negGridMeasure_apply s n b MeasurableSet.univ]
  exact ENNReal.sum_lt_top.mpr fun i _ => by split_ifs <;> simp

lemma gridMeasure_univ_sum {s : ℝ} {n : ℕ} (hn : 1 ≤ n) {b : Fin n → ℝ} (hb : ∀ j, 0 ≤ b j) :
    (posGridMeasure s n b Set.univ).toReal + (negGridMeasure s n b Set.univ).toReal = 1 := by
  rw [posGridMeasure_toReal_apply s n b MeasurableSet.univ, negGridMeasure_toReal_apply s n b MeasurableSet.univ,
    ← Finset.sum_add_distrib]
  calc _ = ∑ i : Fin (n + 1), (if Even i.1 then |evenNormCoeff n b (i.1 : ℤ)| else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hev : Even i.1
        · simp only [hev, Set.mem_univ, ↓reduceIte]
          have : ∀ x : ℝ, max x 0 + max (-x) 0 = |x| := fun x => by
            rcases le_total x 0 with hx | hx
            · rw [max_eq_right hx, max_eq_left (by linarith), abs_of_nonpos hx]; ring
            · rw [max_eq_left hx, max_eq_right (by linarith), abs_of_nonneg hx]; ring
          exact this _
        · simp [hev]
    _ = 1 := evenNormCoeff_sum_abs_eq_one hn hb

private lemma integrable_finset_sum_measure_aux {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (μ : ι → Measure α) (f : α → E)
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) := by
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add_measure (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_measure_aux {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (μ : ι → Measure α) (f : α → E)
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : Integrable f (μ a) := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable f (∑ i ∈ s, μ i) := by
      have h_int : ∀ t : Finset ι, (∀ i ∈ t, Integrable f (μ i)) → Integrable f (∑ i ∈ t, μ i) := by
        intro t ht
        induction t using Finset.induction_on with
        | empty => simp [integrable_zero_measure]
        | insert b t hb iht =>
          rw [Finset.sum_insert hb]
          exact (ht b (Finset.mem_insert_self b t)).add_measure (iht fun i hi => ht i (Finset.mem_insert_of_mem hi))
      exact h_int s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [integral_add_measure hfa hfs, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma restrict_finset_sum_measure_aux {α : Type*} [MeasurableSpace α]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (μ : ι → Measure α) (S : Set α) :
    (∑ i ∈ s, μ i).restrict S = ∑ i ∈ s, (μ i).restrict S := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.restrict_add, ih]

lemma gridMeasure_integral_diff (s : ℝ) (n : ℕ) (b : Fin n → ℝ) (f : ℝ → ℂ) :
    (∫ x, f x ∂(posGridMeasure s n b)) - (∫ x, f x ∂(negGridMeasure s n b)) =
      ∑ i : Fin (n + 1),
        if Even i.1 then (evenNormCoeff n b (i.1 : ℤ) : ℂ) * f (gridPt s n (i.1 : ℤ)) else 0 := by
  have hint_pos : ∫ x, f x ∂(posGridMeasure s n b) =
      ∑ i : Fin (n + 1),
        if Even i.1 then ((max (evenNormCoeff n b (i.1 : ℤ)) 0 : ℝ) : ℂ) * f (gridPt s n (i.1 : ℤ)) else 0 := by
    unfold posGridMeasure
    rw [integral_finset_sum_measure_aux _ _ _ (fun i _ => by
      split_ifs
      · exact (integrable_dirac (by simp)).smul_measure (by simp)
      · exact integrable_zero_measure)]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hev : Even i.1
    · simp only [hev, ↓reduceIte]
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (le_max_right _ _), Complex.real_smul]
    · simp [hev]
  have hint_neg : ∫ x, f x ∂(negGridMeasure s n b) =
      ∑ i : Fin (n + 1),
        if Even i.1 then ((max (-evenNormCoeff n b (i.1 : ℤ)) 0 : ℝ) : ℂ) * f (gridPt s n (i.1 : ℤ)) else 0 := by
    unfold negGridMeasure
    rw [integral_finset_sum_measure_aux _ _ _ (fun i _ => by
      split_ifs
      · exact (integrable_dirac (by simp)).smul_measure (by simp)
      · exact integrable_zero_measure)]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hev : Even i.1
    · simp only [hev, ↓reduceIte]
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (le_max_right _ _), Complex.real_smul]
    · simp [hev]
  rw [hint_pos, hint_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hev
  · rw [← sub_mul]
    congr 1
    have : ∀ x : ℝ, max x 0 - max (-x) 0 = x := fun x => by
      rcases le_total x 0 with hx | hx
      · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
      · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
    exact_mod_cast this (evenNormCoeff n b (i.1 : ℤ))
  · simp

/-- Geometric-series tail bound on the discrete even grid:
for any `u > 0`, `R : ℝ`, `n ≥ 1`, and `C ≥ 0`, if `|c_{n,i}| ≤ C n^{-1/3} e^{-u τ_{n,i}}` for all even `i`,
then `∑_{τ_{n,i} > R, i even} |c_{n,i}| e^{v τ_{n,i}} ≤ C_tail(u - v) * e^{-(u - v) R}` for `0 ≤ v < u`! -/
lemma grid_tail_exp_sum_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {n : ℕ} (hn : 1 ≤ n)
    {c : Fin (n + 1) → ℝ} {C u v : ℝ} (hC : 0 ≤ C) (hv : 0 ≤ v) (hvu : v < u)
    (hbd : ∀ i : Fin (n + 1), Even i.1 → |c i| ≤ C * (n : ℝ) ^ (-(1 / 3 : ℝ)) * Real.exp (-u * gridPt s n (i.1 : ℤ)))
    (R : ℝ) :
    ∑ i : Fin (n + 1), (if Even i.1 ∧ R < gridPt s n (i.1 : ℤ) then |c i| * Real.exp (v * gridPt s n (i.1 : ℤ)) else 0) ≤
      C * ((n : ℝ) ^ (-(1 / 3 : ℝ)) + 1 / (4 * airyScale s * (u - v))) * Real.exp (-(u - v) * R) := by
  have hα : 0 < airyScale s := airyScale_pos hs0 hs1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let Δ : ℝ := gridStep s n
  have hΔ_pos : 0 < Δ := by dsimp only [Δ, gridStep]; positivity
  let a : ℝ := u - v
  have ha_pos : 0 < a := sub_pos.mpr hvu
  -- Each even `i` with `gridPt s n i > R` falls into a unique bucket `k = ⌊(gridPt s n i - R) / Δ⌋ ∈ ℕ`,
  -- and since consecutive even grid points differ by `Δ`, AT MOST ONE even `i` falls in each bucket `k`!
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun i => Even i.1 ∧ R < gridPt s n (i.1 : ℤ)
  have hsum_S : ∑ i : Fin (n + 1), (if Even i.1 ∧ R < gridPt s n (i.1 : ℤ) then |c i| * Real.exp (v * gridPt s n (i.1 : ℤ)) else 0) =
      ∑ i ∈ S, |c i| * Real.exp (v * gridPt s n (i.1 : ℤ)) := by
    rw [Finset.sum_filter]
  rw [hsum_S]
  let bucket : Fin (n + 1) → ℕ := fun i => Nat.floor ((gridPt s n (i.1 : ℤ) - R) / Δ)
  have hinj : Set.InjOn bucket (S : Set (Fin (n + 1))) := by
    intro i hi j hj heq
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    by_contra hne
    have hne_val : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
    -- Since both `i.1` and `j.1` are even and distinct, `|(i.1 : ℝ) - (j.1 : ℝ)| ≥ 2`, so `|gridPt i - gridPt j| ≥ Δ`!
    obtain ⟨ki, hki⟩ := hi.1
    obtain ⟨kj, hkj⟩ := hj.1
    have hdiff : Δ ≤ |gridPt s n (i.1 : ℤ) - gridPt s n (j.1 : ℤ)| := by
      have h1 : gridPt s n (i.1 : ℤ) - gridPt s n (j.1 : ℤ) =
          (((kj : ℤ) - (ki : ℤ) : ℤ) : ℝ) * Δ := by
        unfold gridPt Δ gridStep; rw [hki, hkj]; push_cast; ring
      rw [h1, abs_mul, abs_of_pos hΔ_pos]
      have hne_k : (kj : ℤ) - (ki : ℤ) ≠ 0 := by omega
      have hge1 : (1 : ℝ) ≤ |(((kj : ℤ) - (ki : ℤ) : ℤ) : ℝ)| := by
        have : (1 : ℤ) ≤ |(kj : ℤ) - (ki : ℤ)| := Int.one_le_abs hne_k
        exact_mod_cast this
      nlinarith
    have hbi : (bucket i : ℝ) ≤ (gridPt s n (i.1 : ℤ) - R) / Δ ∧ (gridPt s n (i.1 : ℤ) - R) / Δ < (bucket i : ℝ) + 1 :=
      ⟨Nat.floor_le (div_nonneg (by linarith [hi.2]) hΔ_pos.le), Nat.lt_floor_add_one _⟩
    have hbj : (bucket j : ℝ) ≤ (gridPt s n (j.1 : ℤ) - R) / Δ ∧ (gridPt s n (j.1 : ℤ) - R) / Δ < (bucket j : ℝ) + 1 :=
      ⟨Nat.floor_le (div_nonneg (by linarith [hj.2]) hΔ_pos.le), Nat.lt_floor_add_one _⟩
    rw [heq] at hbi
    have hlt1 : |(gridPt s n (i.1 : ℤ) - R) / Δ - (gridPt s n (j.1 : ℤ) - R) / Δ| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    have hrew : (gridPt s n (i.1 : ℤ) - R) / Δ - (gridPt s n (j.1 : ℤ) - R) / Δ =
        (gridPt s n (i.1 : ℤ) - gridPt s n (j.1 : ℤ)) / Δ := by ring
    rw [hrew, abs_div, abs_of_pos hΔ_pos, div_lt_one hΔ_pos] at hlt1
    linarith
  let Kmax : ℕ := (S.image bucket).sup id + 1
  calc ∑ i ∈ S, |c i| * Real.exp (v * gridPt s n (i.1 : ℤ))
      ≤ ∑ i ∈ S, C * (n : ℝ) ^ (-(1 / 3 : ℝ)) * Real.exp (-a * R) * (Real.exp (-a * Δ)) ^ (bucket i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hb := hbd i hi.1
        have hfl : (bucket i : ℝ) * Δ ≤ gridPt s n (i.1 : ℤ) - R := by
          have hnn : 0 ≤ (gridPt s n (i.1 : ℤ) - R) / Δ := div_nonneg (sub_nonneg.mpr hi.2.le) hΔ_pos.le
          exact (le_div_iff₀ hΔ_pos).mp (Nat.floor_le hnn)
        calc |c i| * Real.exp (v * gridPt s n (i.1 : ℤ))
            ≤ (C * (n : ℝ) ^ (-(1 / 3 : ℝ)) * Real.exp (-u * gridPt s n (i.1 : ℤ))) * Real.exp (v * gridPt s n (i.1 : ℤ)) :=
              mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
          _ = C * (n : ℝ) ^ (-(1 / 3 : ℝ)) * Real.exp (-a * gridPt s n (i.1 : ℤ)) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp only [a]; ring
          _ ≤ C * (n : ℝ) ^ (-(1 / 3 : ℝ)) * Real.exp (-a * (R + (bucket i : ℝ) * Δ)) := by
              apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ha_pos, hfl])) (by positivity)
          _ = C * (n : ℝ) ^ (-(1 / 3 : ℝ)) * Real.exp (-a * R) * (Real.exp (-a * Δ)) ^ (bucket i) := by
              rw [← Real.exp_nat_mul, mul_assoc (C * (n : ℝ) ^ (-(1 / 3 : ℝ))), ← Real.exp_add]; congr 2; ring
    _ = C * (n : ℝ) ^ (-(1 / 3 : ℝ)) * Real.exp (-a * R) * ∑ i ∈ S, (Real.exp (-a * Δ)) ^ (bucket i) := by
        rw [← Finset.mul_sum]
    _ = C * (n : ℝ) ^ (-(1 / 3 : ℝ)) * Real.exp (-a * R) * ∑ k ∈ S.image bucket, (Real.exp (-a * Δ)) ^ k := by
        rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
    _ ≤ C * (n : ℝ) ^ (-(1 / 3 : ℝ)) * Real.exp (-a * R) * ∑ k ∈ Finset.range Kmax, (Real.exp (-a * Δ)) ^ k := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => by positivity)
        intro k hk
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
    _ ≤ C * (n : ℝ) ^ (-(1 / 3 : ℝ)) * Real.exp (-a * R) * (1 - Real.exp (-a * Δ))⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hr_lt : Real.exp (-a * Δ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
        rw [geom_sum_eq hr_lt.ne]
        have hpos : 0 < 1 - Real.exp (-a * Δ) := by linarith
        have : (Real.exp (-a * Δ) ^ Kmax - 1) / (Real.exp (-a * Δ) - 1) =
            (1 - Real.exp (-a * Δ) ^ Kmax) / (1 - Real.exp (-a * Δ)) := by
          have hne1 : Real.exp (-a * Δ) - 1 ≠ 0 := by linarith
          rw [div_eq_div_iff hne1 hpos.ne']; ring
        rw [this, div_eq_mul_inv]
        calc (1 - Real.exp (-a * Δ) ^ Kmax) * (1 - Real.exp (-a * Δ))⁻¹
            ≤ 1 * (1 - Real.exp (-a * Δ))⁻¹ :=
              mul_le_mul_of_nonneg_right (by linarith [pow_nonneg (Real.exp_pos (-a * Δ)).le Kmax]) (by positivity)
          _ = (1 - Real.exp (-a * Δ))⁻¹ := one_mul _
    _ ≤ C * (n : ℝ) ^ (-(1 / 3 : ℝ)) * Real.exp (-a * R) * (1 + 1 / (a * Δ)) := by
        -- Elementary bound: `(1 - e^{-x})⁻¹ ≤ 1 + 1 / x` for all `x > 0` (since `e^x ≥ 1 + x` → `1 - e^{-x} ≥ x / (1 + x)`!)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hx : 0 < a * Δ := mul_pos ha_pos hΔ_pos
        have hexp : 1 + a * Δ ≤ Real.exp (a * Δ) := by linarith [Real.add_one_le_exp (a * Δ)]
        have h1 : (a * Δ) / (1 + a * Δ) ≤ 1 - Real.exp (-a * Δ) := by
          rw [neg_mul, Real.exp_neg]
          have hinv : (Real.exp (a * Δ))⁻¹ ≤ (1 + a * Δ)⁻¹ := inv_anti₀ (by linarith) hexp
          have hsub : 1 - (1 + a * Δ)⁻¹ = (a * Δ) / (1 + a * Δ) := by field_simp [(by linarith : 1 + a * Δ ≠ 0)]; ring
          linarith
        have h2 : (1 - Real.exp (-a * Δ))⁻¹ ≤ ((a * Δ) / (1 + a * Δ))⁻¹ :=
          inv_anti₀ (by positivity) h1
        have h3 : ((a * Δ) / (1 + a * Δ))⁻¹ = 1 + 1 / (a * Δ) := by
          field_simp [hx.ne', (by linarith : 1 + a * Δ ≠ 0)]; ring
        linarith
    _ = C * ((n : ℝ) ^ (-(1 / 3 : ℝ)) + 1 / (4 * airyScale s * (u - v))) * Real.exp (-(u - v) * R) := by
        dsimp only [Δ, gridStep, a]
        have hne : (n : ℝ) ^ (-(1 / 3 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
        field_simp [hne, hα.ne', ha_pos.ne']

/-- Count of even integers `i` with `gridPt s n i ∈ (a, b]`: at most `(b - a) / Δ_n + 1`. -/
lemma card_even_gridPt_Ioc_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {n : ℕ} (hn : 1 ≤ n)
    {a b : ℝ} (hab : a ≤ b) :
    ((Finset.univ.filter fun i : Fin (n + 1) => Even i.1 ∧ a < gridPt s n (i.1 : ℤ) ∧ gridPt s n (i.1 : ℤ) ≤ b).card : ℝ) ≤
      (b - a) / gridStep s n + 1 := by
  have hα : 0 < airyScale s := airyScale_pos hs0 hs1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΔ : 0 < gridStep s n := by unfold gridStep; positivity
  let S := Finset.univ.filter fun i : Fin (n + 1) => Even i.1 ∧ a < gridPt s n (i.1 : ℤ) ∧ gridPt s n (i.1 : ℤ) ≤ b
  by_cases hne : S.Nonempty
  · obtain ⟨i_min, hi_min_mem, hi_min_le⟩ := S.exists_min_image (fun i => i.1) hne
    obtain ⟨i_max, hi_max_mem, hi_max_ge⟩ := S.exists_max_image (fun i => i.1) hne
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi_min_mem hi_max_mem
    -- Every `i ∈ S` is even and `i_min.1 ≤ i.1 ≤ i_max.1`, so `S.card ≤ (i_max.1 - i_min.1) / 2 + 1`!
    have hcard_le : S.card ≤ (i_max.1 - i_min.1) / 2 + 1 := by
      let f : Fin (n + 1) → ℕ := fun i => (i.1 - i_min.1) / 2
      have hinj : Set.InjOn f (S : Set (Fin (n + 1))) := by
        intro x hx y hy hxy
        simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        have hxmin : i_min.1 ≤ x.1 := hi_min_le x (by simp [S, hx])
        have hymin : i_min.1 ≤ y.1 := hi_min_le y (by simp [S, hy])
        obtain ⟨kx, hkx⟩ := hx.1; obtain ⟨ky, hky⟩ := hy.1; obtain ⟨km, hkm⟩ := hi_min_mem.1
        dsimp only [f] at hxy
        exact Fin.ext (by omega)
      have hsub : S.image f ⊆ Finset.range ((i_max.1 - i_min.1) / 2 + 1) := by
        intro k hk
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
        rw [Finset.mem_range]
        have hxmax : x.1 ≤ i_max.1 := hi_max_ge x hx
        dsimp only [f]; omega
      calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range ((i_max.1 - i_min.1) / 2 + 1)).card := Finset.card_le_card hsub
        _ = (i_max.1 - i_min.1) / 2 + 1 := Finset.card_range _
    have hgrid_diff : (((i_max.1 - i_min.1) / 2 : ℕ) : ℝ) * gridStep s n ≤ b - a := by
      obtain ⟨kmin, hkmin⟩ := hi_min_mem.1
      obtain ⟨kmax, hkmax⟩ := hi_max_mem.1
      have hle : i_min.1 ≤ i_max.1 := hi_min_le i_max (by simp [S, hi_max_mem])
      have hdiv : ((i_max.1 - i_min.1) / 2 : ℕ) = kmax - kmin := by omega
      rw [hdiv]
      have hpt : gridPt s n (i_min.1 : ℤ) - gridPt s n (i_max.1 : ℤ) =
          (((kmax - kmin : ℕ) : ℝ)) * gridStep s n := by
        unfold gridPt gridStep
        have hcast : ((kmax - kmin : ℕ) : ℝ) = (kmax : ℝ) - (kmin : ℝ) := Nat.cast_sub (by omega)
        rw [hcast, hkmin, hkmax]; push_cast; ring
      linarith [hi_min_mem.2.2, hi_max_mem.2.1]
    have h1 : (S.card : ℝ) ≤ (((i_max.1 - i_min.1) / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
    have h2 : (((i_max.1 - i_min.1) / 2 : ℕ) : ℝ) ≤ (b - a) / gridStep s n :=
      (le_div_iff₀ hΔ).mpr hgrid_diff
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    change (S.card : ℝ) ≤ (b - a) / gridStep s n + 1
    rw [hne, Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ (b - a) / gridStep s n := div_nonneg (by linarith) hΔ.le
    linarith

set_option maxHeartbeats 400000 in
/-- Helper: exponential tail decay `(ρ (Ioi R)).toReal ≤ K exp(-2 u R)` for a finite measure `ρ`
implies `Integrable (fun τ => exp(u * τ)) ρ`. -/
private lemma integrable_exp_of_Ioi_tail (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (htail : ∀ u > (0 : ℝ), ∃ K > 0, ∀ R : ℝ, (ρ (Set.Ioi R)).toReal ≤ K * Real.exp (-u * R))
    (u : ℝ) (hu : 0 < u) : Integrable (fun τ : ℝ => Real.exp (u * τ)) ρ := by
  obtain ⟨K, hK, hbd⟩ := htail (2 * u) (by positivity)
  refine ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun τ => (Real.exp_pos _).le)]
  have hcov : (Set.univ : Set ℝ) ⊆ Set.Iic 0 ∪ ⋃ m : ℕ, Set.Ioc (m : ℝ) ((m : ℝ) + 1) := by
    intro x _
    by_cases hx : x ≤ 0
    · exact Or.inl hx
    · push Not at hx
      refine Or.inr (Set.mem_iUnion.mpr ⟨Nat.ceil x - 1, ?_⟩)
      have hpos : 1 ≤ Nat.ceil x := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx).ne'
      have hsub : ((Nat.ceil x - 1 : ℕ) : ℝ) = (Nat.ceil x : ℝ) - 1 := Nat.cast_sub hpos
      rw [Set.mem_Ioc, hsub]
      exact ⟨by linarith [Nat.ceil_lt_add_one hx.le], by linarith [Nat.le_ceil x]⟩
  have hle1 : ∫⁻ τ, ENNReal.ofReal (Real.exp (u * τ)) ∂ρ ≤
      (∫⁻ τ in Set.Iic 0, ENNReal.ofReal (Real.exp (u * τ)) ∂ρ) +
      ∑' m : ℕ, ∫⁻ τ in Set.Ioc (m : ℝ) ((m : ℝ) + 1), ENNReal.ofReal (Real.exp (u * τ)) ∂ρ := by
    calc ∫⁻ τ, ENNReal.ofReal (Real.exp (u * τ)) ∂ρ
        = ∫⁻ τ in Set.univ, ENNReal.ofReal (Real.exp (u * τ)) ∂ρ := (setLIntegral_univ _).symm
      _ ≤ ∫⁻ τ in (Set.Iic 0 ∪ ⋃ m : ℕ, Set.Ioc (m : ℝ) ((m : ℝ) + 1)), ENNReal.ofReal (Real.exp (u * τ)) ∂ρ :=
          lintegral_mono_set hcov
      _ ≤ (∫⁻ τ in Set.Iic 0, ENNReal.ofReal (Real.exp (u * τ)) ∂ρ) +
          ∫⁻ τ in ⋃ m : ℕ, Set.Ioc (m : ℝ) ((m : ℝ) + 1), ENNReal.ofReal (Real.exp (u * τ)) ∂ρ :=
          lintegral_union_le _ _ _
      _ ≤ (∫⁻ τ in Set.Iic 0, ENNReal.ofReal (Real.exp (u * τ)) ∂ρ) +
          ∑' m : ℕ, ∫⁻ τ in Set.Ioc (m : ℝ) ((m : ℝ) + 1), ENNReal.ofReal (Real.exp (u * τ)) ∂ρ := by
          gcongr; exact lintegral_iUnion_le _ _
  have hlt_neg : ∫⁻ τ in Set.Iic 0, ENNReal.ofReal (Real.exp (u * τ)) ∂ρ < ⊤ := by
    calc ∫⁻ τ in Set.Iic 0, ENNReal.ofReal (Real.exp (u * τ)) ∂ρ
        ≤ ∫⁻ _τ in Set.Iic 0, (1 : ENNReal) ∂ρ :=
          setLIntegral_mono' measurableSet_Iic fun τ hτ => by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hu.le hτ))
      _ = ρ (Set.Iic 0) := by simp
      _ < ⊤ := measure_lt_top ρ _
  have hlt_pos : ∑' m : ℕ, ∫⁻ τ in Set.Ioc (m : ℝ) ((m : ℝ) + 1), ENNReal.ofReal (Real.exp (u * τ)) ∂ρ < ⊤ := by
    have hterm : ∀ m : ℕ, ∫⁻ τ in Set.Ioc (m : ℝ) ((m : ℝ) + 1), ENNReal.ofReal (Real.exp (u * τ)) ∂ρ ≤
        ENNReal.ofReal (K * Real.exp u * (Real.exp (-u)) ^ m) := by
      intro m
      calc ∫⁻ τ in Set.Ioc (m : ℝ) ((m : ℝ) + 1), ENNReal.ofReal (Real.exp (u * τ)) ∂ρ
          ≤ ∫⁻ _τ in Set.Ioc (m : ℝ) ((m : ℝ) + 1), ENNReal.ofReal (Real.exp (u * ((m : ℝ) + 1))) ∂ρ :=
            setLIntegral_mono' measurableSet_Ioc fun τ hτ =>
              ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2 hu.le))
        _ = ENNReal.ofReal (Real.exp (u * ((m : ℝ) + 1))) * ρ (Set.Ioc (m : ℝ) ((m : ℝ) + 1)) := by
            rw [setLIntegral_const]
        _ ≤ ENNReal.ofReal (Real.exp (u * ((m : ℝ) + 1))) * ENNReal.ofReal (K * Real.exp (-(2 * u) * (m : ℝ))) := by
            gcongr
            have hmono : ρ (Set.Ioc (m : ℝ) ((m : ℝ) + 1)) ≤ ρ (Set.Ioi (m : ℝ)) :=
              measure_mono Set.Ioc_subset_Ioi_self
            rw [← ENNReal.ofReal_toReal (measure_ne_top ρ (Set.Ioi (m : ℝ)))] at hmono
            exact hmono.trans (ENNReal.ofReal_le_ofReal (hbd (m : ℝ)))
        _ = ENNReal.ofReal (K * Real.exp u * (Real.exp (-u)) ^ m) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
            congr 1
            rw [← Real.exp_nat_mul]
            calc Real.exp (u * ((m : ℝ) + 1)) * (K * Real.exp (-(2 * u) * (m : ℝ)))
                = K * (Real.exp (u * ((m : ℝ) + 1)) * Real.exp (-(2 * u) * (m : ℝ))) := by ring
              _ = K * Real.exp (u * ((m : ℝ) + 1) + -(2 * u) * (m : ℝ)) := by rw [← Real.exp_add]
              _ = K * Real.exp (u + (m : ℝ) * -u) := by congr 2; ring
              _ = K * Real.exp u * Real.exp ((m : ℝ) * -u) := by rw [Real.exp_add]; ring
    calc ∑' m : ℕ, ∫⁻ τ in Set.Ioc (m : ℝ) ((m : ℝ) + 1), ENNReal.ofReal (Real.exp (u * τ)) ∂ρ
        ≤ ∑' m : ℕ, ENNReal.ofReal (K * Real.exp u * (Real.exp (-u)) ^ m) := ENNReal.tsum_le_tsum hterm
      _ = ENNReal.ofReal (∑' m : ℕ, K * Real.exp u * (Real.exp (-u)) ^ m) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)
            ((summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _)]
      _ < ⊤ := ENNReal.ofReal_lt_top
  exact lt_of_le_of_lt hle1 (ENNReal.add_lt_top.mpr ⟨hlt_neg, hlt_pos⟩)

private lemma continuousAt_cubicCurvature {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ContinuousAt cubicCurvature s := by
  let s_min : ℝ := s / 2
  let s_max : ℝ := (1 + s) / 2
  have hsmin0 : 0 < s_min := by dsimp only [s_min]; linarith
  have hsmax1 : s_max < 1 := by dsimp only [s_max]; linarith
  have hle_mm : s_min ≤ s_max := by dsimp only [s_min, s_max]; linarith
  obtain ⟨ρ₂, hρ₂, C_R, hCR, hFrem⟩ := Fs_uniform_cubic_remainder hsmin0 hsmax1 hle_mm
  rw [Metric.continuousAt_iff]
  intro εa hεa
  let ρ₃ : ℝ := min (ρ₂ / 2) (min (1 / 2) (salmonC s / 16) / 2)
  have hρ₃ : 0 < ρ₃ := lt_min (by positivity) (by have := salmonC_pos hs0 hs1; positivity)
  let x₀ : ℝ := min ρ₃ (Real.sqrt (εa / (4 * C_R)))
  have hx₀ : 0 < x₀ := lt_min hρ₃ (Real.sqrt_pos.mpr (by positivity))
  have hx₀_rem : C_R * x₀ ^ 2 ≤ εa / 4 := by
    have h1 : x₀ ≤ Real.sqrt (εa / (4 * C_R)) := min_le_right _ _
    have h2 : x₀ ^ 2 ≤ εa / (4 * C_R) := by
      calc x₀ ^ 2 ≤ (Real.sqrt (εa / (4 * C_R))) ^ 2 := sq_le_sq' (by linarith) h1
        _ = εa / (4 * C_R) := Real.sq_sqrt (by positivity)
    have := mul_le_mul_of_nonneg_left h2 hCR.le
    field_simp [hCR.ne'] at this ⊢; linarith
  have hx₀_norm : ‖(x₀ : ℂ)‖ < min (1 / 2) (salmonC s / 16) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx₀]
    exact lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _))
      (half_lt_self (lt_min (by norm_num) (by have := salmonC_pos hs0 hs1; positivity)))
  have hcont_g : ContinuousAt (fun s' : ℝ => ((Fs s' (x₀ : ℂ)).re - s' * x₀) / x₀ ^ 3) s :=
    (((Complex.continuous_re.continuousAt.comp (continuousAt_Fs_param hs0 hs1 hx₀_norm)).sub
      (continuousAt_id.mul continuousAt_const)).div_const _)
  obtain ⟨δ₁, hδ₁, hclose⟩ := Metric.continuousAt_iff.mp hcont_g (εa / 4) (by positivity)
  let δ : ℝ := min δ₁ (min (s / 2) ((1 - s) / 2))
  refine ⟨δ, lt_min hδ₁ (lt_min (by linarith) (by linarith)), fun s' hs' => ?_⟩
  rw [Real.dist_eq] at hs' ⊢
  have hs'_mem : s' ∈ Icc s_min s_max := by
    have := abs_lt.mp (lt_of_lt_of_le hs' (min_le_right _ _))
    dsimp only [s_min, s_max]
    constructor <;> linarith [min_le_left (s / 2) ((1 - s) / 2), min_le_right (s / 2) ((1 - s) / 2)]
  have hs_mem : s ∈ Icc s_min s_max := ⟨by dsimp only [s_min]; linarith, by dsimp only [s_max]; linarith⟩
  have hrem_eval : ∀ t ∈ Icc s_min s_max,
      |((Fs t (x₀ : ℂ)).re - t * x₀) / x₀ ^ 3 - cubicCurvature t| ≤ C_R * x₀ ^ 2 := by
    intro t ht
    have hr := (hFrem t ht).2 x₀ 0 hx₀.le (le_trans (min_le_left _ _) (min_le_left _ _)) (by rw [abs_zero]; positivity)
    simp only [Complex.ofReal_zero, zero_mul, add_zero, sq, mul_zero] at hr
    have hsub : (Fs t (x₀ : ℂ) - (t : ℂ) * (x₀ : ℂ) - (cubicCurvature t : ℂ) * (x₀ : ℂ) ^ 3).re =
        (Fs t (x₀ : ℂ)).re - t * x₀ - cubicCurvature t * x₀ ^ 3 := by
      have h3 : ((x₀ : ℂ) ^ 3).re = x₀ ^ 3 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
      simp [h3]
    rw [hsub] at hr
    have hx3pos : 0 < x₀ ^ 3 := pow_pos hx₀ 3
    have hdiv : |((Fs t (x₀ : ℂ)).re - t * x₀) / x₀ ^ 3 - cubicCurvature t| =
        |(Fs t (x₀ : ℂ)).re - t * x₀ - cubicCurvature t * x₀ ^ 3| / x₀ ^ 3 := by
      rw [← abs_of_pos hx3pos, ← abs_div, abs_of_pos hx3pos]
      congr 1; field_simp [hx3pos.ne']
    rw [hdiv, div_le_iff₀ hx3pos]
    calc |(Fs t (x₀ : ℂ)).re - t * x₀ - cubicCurvature t * x₀ ^ 3|
        ≤ C_R * x₀ * (x₀ * x₀ * (x₀ * x₀)) := hr
      _ = C_R * x₀ ^ 2 * x₀ ^ 3 := by ring
  have hg_close : |((Fs s' (x₀ : ℂ)).re - s' * x₀) / x₀ ^ 3 - ((Fs s (x₀ : ℂ)).re - s * x₀) / x₀ ^ 3| < εa / 4 := by
    simpa [Real.dist_eq] using hclose (lt_of_lt_of_le hs' (min_le_left _ _))
  have h1 := hrem_eval s' hs'_mem
  have h2 := hrem_eval s hs_mem
  have htri1 := abs_sub_le (cubicCurvature s') (((Fs s' (x₀ : ℂ)).re - s' * x₀) / x₀ ^ 3) (cubicCurvature s)
  have htri2 := abs_sub_le (((Fs s' (x₀ : ℂ)).re - s' * x₀) / x₀ ^ 3) (((Fs s (x₀ : ℂ)).re - s * x₀) / x₀ ^ 3) (cubicCurvature s)
  rw [abs_sub_comm (cubicCurvature s') (((Fs s' (x₀ : ℂ)).re - s' * x₀) / x₀ ^ 3)] at htri1
  linarith

set_option maxHeartbeats 2400000 in
/-- **Lemma 2 (Uniform Mass Leakage on the Airy Scale).**
Assume `SalmonLocalPotentialHyp`. For every `δ ∈ (0, 1/2)` with `s = 1 - 2δ` and every
`0 < h_0 < (12 a(s))^{1/3} |a_1|`, there exist `η > 0` and `n_0 ≥ 1` such that for all `n ≥ n_0`
and every dual vector `b : Fin n → ℝ` with `b ≥ 0` and
`dualPoly n b 0 < (1/2) exp(n r(s + h_0 n^{-2/3}))`,
`evenTailPos n ⌈δ n⌉ b ≥ η * evenTotalVar n b`. -/
theorem mass_leakage_lemma (hHyp : SalmonLocalPotentialHyp)
    {δ h₀ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hh₀_pos : 0 < h₀) (hh₀_lt : h₀ < (12 * cubicCurvature (1 - 2 * δ)) ^ (1 / 3 : ℝ) * (-airyZero 0)) :
    ∃ η > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ n : ℕ, n₀ ≤ n →
        ∀ b : Fin n → ℝ, (∀ j, 0 ≤ b j) →
          dualPoly n b 0 < (1 / 2 : ℝ) * Real.exp ((n : ℝ) * salmonRate ((1 - 2 * δ) + h₀ * (n : ℝ) ^ (-(2 / 3 : ℝ)))) →
          η * evenTotalVar n b ≤ evenTailPos n (Nat.ceil (δ * (n : ℝ))) b := by
  let s : ℝ := 1 - 2 * δ
  have hs0 : 0 < s := by dsimp only [s]; linarith
  have hs1 : s < 1 := by dsimp only [s]; linarith
  have hα : 0 < airyScale s := airyScale_pos hs0 hs1
  have ha : 0 < cubicCurvature s := cubicCurvature_pos hs0 hs1
  let h_tilde : ℝ := airyScale s * h₀
  have hh_tilde_lt : h_tilde < -airyZero 0 := by
    dsimp only [h_tilde, airyScale]
    have hpos : 0 < 12 * cubicCurvature s := mul_pos (by norm_num) ha
    have hmul : (12 * cubicCurvature s) ^ (-(1 / 3 : ℝ)) * (12 * cubicCurvature s) ^ (1 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero]
    calc (12 * cubicCurvature s) ^ (-(1 / 3 : ℝ)) * h₀
        < (12 * cubicCurvature s) ^ (-(1 / 3 : ℝ)) * ((12 * cubicCurvature s) ^ (1 / 3 : ℝ) * (-airyZero 0)) :=
          mul_lt_mul_of_pos_left hh₀_lt (Real.rpow_pos_of_pos hpos _)
      _ = -airyZero 0 := by rw [← mul_assoc, hmul, one_mul]
  -- Suppose for contradiction that Lemma 2 fails!
  by_contra hcontra
  push Not at hcontra
  -- Extract a sequence `(n_k, b_k)` with `n_k ≥ k + 1` and `evenTailPos < (1 / (k + 1)) * evenTotalVar`:
  have hex : ∀ k : ℕ, ∃ n : ℕ, k + 1 ≤ n ∧
      ∃ b : Fin n → ℝ, (∀ j, 0 ≤ b j) ∧
        dualPoly n b 0 < (1 / 2 : ℝ) * Real.exp ((n : ℝ) * salmonRate (s + h₀ * (n : ℝ) ^ (-(2 / 3 : ℝ)))) ∧
        evenTailPos n (Nat.ceil (δ * (n : ℝ))) b < (1 / ((k : ℝ) + 1)) * evenTotalVar n b := by
    intro k
    obtain ⟨n, hn, b, hb, hdual, hlt⟩ := hcontra (1 / ((k : ℝ) + 1)) (by positivity) (k + 1) (by omega)
    exact ⟨n, hn, b, hb, hdual, hlt⟩
  choose n_seq hn_ge b_seq hb_seq hdual_seq hleak_seq using hex
  -- Define the discrete positive/negative measures and their CDFs:
  let ν₁ : ℕ → Measure ℝ := fun k => posGridMeasure s (n_seq k) (b_seq k)
  let ν₂ : ℕ → Measure ℝ := fun k => negGridMeasure s (n_seq k) (b_seq k)
  haveI : ∀ k, IsFiniteMeasure (ν₁ k) := fun k => isFiniteMeasure_posGridMeasure s (n_seq k) (b_seq k)
  haveI : ∀ k, IsFiniteMeasure (ν₂ k) := fun k => isFiniteMeasure_negGridMeasure s (n_seq k) (b_seq k)
  have hν_sum : ∀ k, (ν₁ k Set.univ).toReal + (ν₂ k Set.univ).toReal = 1 :=
    fun k => gridMeasure_univ_sum (by have := hn_ge k; omega) (hb_seq k)
  have hν₁_le1 : ∀ k, (ν₁ k Set.univ).toReal ≤ 1 := fun k => by linarith [hν_sum k, ENNReal.toReal_nonneg (a := ν₂ k Set.univ)]
  have hν₂_le1 : ∀ k, (ν₂ k Set.univ).toReal ≤ 1 := fun k => by linarith [hν_sum k, ENNReal.toReal_nonneg (a := ν₁ k Set.univ)]
  let G₁_seq : ℕ → ℝ → ℝ := fun k x => (ν₁ k (Set.Iic x)).toReal
  let G₂_seq : ℕ → ℝ → ℝ := fun k x => (ν₂ k (Set.Iic x)).toReal
  have hG₁_mono : ∀ k, Monotone (G₁_seq k) := fun k x y hxy =>
    ENNReal.toReal_mono (measure_ne_top (ν₁ k) _) (measure_mono (Set.Iic_subset_Iic.mpr hxy))
  have hG₂_mono : ∀ k, Monotone (G₂_seq k) := fun k x y hxy =>
    ENNReal.toReal_mono (measure_ne_top (ν₂ k) _) (measure_mono (Set.Iic_subset_Iic.mpr hxy))
  -- Apply Helly selection simultaneously to `G₁_seq` and `G₂_seq` on `ℚ`!
  let eQ : ℕ ≃ ℚ := (Denumerable.eqv ℚ).symm
  let fam : ℕ → ℕ → ℝ := fun m k =>
    if m % 2 = 0 then G₁_seq k (eQ (m / 2) : ℝ) else G₂_seq k (eQ (m / 2) : ℝ)
  have hfam0 : ∀ m k, 0 ≤ fam m k := fun m k => by
    dsimp only [fam]; split_ifs <;> exact ENNReal.toReal_nonneg
  have hfam1 : ∀ m k, fam m k ≤ 1 := fun m k => by
    dsimp only [fam]; split_ifs
    · exact (ENNReal.toReal_mono (measure_ne_top (ν₁ k) _) (measure_mono (Set.subset_univ _))).trans (hν₁_le1 k)
    · exact (ENNReal.toReal_mono (measure_ne_top (ν₂ k) _) (measure_mono (Set.subset_univ _))).trans (hν₂_le1 k)
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := exists_subseq_tendsto_countable fam hfam0 hfam1
  have hL₁_ex : ∀ q : ℚ, ∃ L : ℝ, Tendsto (fun k => G₁_seq (φ k) (q : ℝ)) atTop (nhds L) := by
    intro q
    obtain ⟨L, hL⟩ := hφ_lim (2 * eQ.symm q)
    refine ⟨L, hL.congr fun k => ?_⟩
    dsimp only [fam]
    simp [Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  have hL₂_ex : ∀ q : ℚ, ∃ L : ℝ, Tendsto (fun k => G₂_seq (φ k) (q : ℝ)) atTop (nhds L) := by
    intro q
    obtain ⟨L, hL⟩ := hφ_lim (2 * eQ.symm q + 1)
    refine ⟨L, hL.congr fun k => ?_⟩
    dsimp only [fam]
    have hmod : (2 * eQ.symm q + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * eQ.symm q + 1) / 2 = eQ.symm q := by omega
    simp [hmod, hdiv]
  choose L₁ hL₁ using hL₁_ex
  choose L₂ hL₂ using hL₂_ex
  have hL₁_mono : Monotone L₁ := fun q₁ q₂ hq =>
    le_of_tendsto_of_tendsto (hL₁ q₁) (hL₁ q₂) (Filter.Eventually.of_forall fun k => hG₁_mono (φ k) (by exact_mod_cast hq))
  have hL₂_mono : Monotone L₂ := fun q₁ q₂ hq =>
    le_of_tendsto_of_tendsto (hL₂ q₁) (hL₂ q₂) (Filter.Eventually.of_forall fun k => hG₂_mono (φ k) (by exact_mod_cast hq))
  have hL₁_0 : ∀ q, 0 ≤ L₁ q := fun q => ge_of_tendsto (hL₁ q) (Filter.Eventually.of_forall fun k => ENNReal.toReal_nonneg)
  have hL₁_1 : ∀ q, L₁ q ≤ 1 := fun q => le_of_tendsto (hL₁ q) (Filter.Eventually.of_forall fun k =>
    (ENNReal.toReal_mono (measure_ne_top (ν₁ (φ k)) _) (measure_mono (Set.subset_univ _))).trans (hν₁_le1 (φ k)))
  have hL₂_0 : ∀ q, 0 ≤ L₂ q := fun q => ge_of_tendsto (hL₂ q) (Filter.Eventually.of_forall fun k => ENNReal.toReal_nonneg)
  have hL₂_1 : ∀ q, L₂ q ≤ 1 := fun q => le_of_tendsto (hL₂ q) (Filter.Eventually.of_forall fun k =>
    (ENNReal.toReal_mono (measure_ne_top (ν₂ (φ k)) _) (measure_mono (Set.subset_univ _))).trans (hν₂_le1 (φ k)))
  let G₁ := stieltjesOfRat L₁ hL₁_mono hL₁_0 hL₁_1
  let G₂ := stieltjesOfRat L₂ hL₂_mono hL₂_0 hL₂_1
  let μ₁ : Measure ℝ := G₁.measure
  let μ₂ : Measure ℝ := G₂.measure
  have hfin₁ := stieltjesOfRat_isFiniteMeasure L₁ hL₁_mono hL₁_0 hL₁_1
  have hfin₂ := stieltjesOfRat_isFiniteMeasure L₂ hL₂_mono hL₂_0 hL₂_1
  haveI : IsFiniteMeasure μ₁ := hfin₁.1
  haveI : IsFiniteMeasure μ₂ := hfin₂.1
  have hμ₁_le1 : (μ₁ Set.univ).toReal ≤ 1 := by
    simpa [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hfin₁.2
  have hμ₂_le1 : (μ₂ Set.univ).toReal ≤ 1 := by
    simpa [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hfin₂.2
  -- Convergence of `G₁_seq (φ k)` and `G₂_seq (φ k)` at every continuity point:
  have hG₁_conv : ∀ x, ContinuousAt G₁ x → Tendsto (fun k => G₁_seq (φ k) x) atTop (nhds (G₁ x)) :=
    fun x hx => stieltjesOfRat_tendsto_at_cont (fun k => hG₁_mono (φ k)) hL₁_mono hL₁_0 hL₁_1 hL₁ hx
  have hG₂_conv : ∀ x, ContinuousAt G₂ x → Tendsto (fun k => G₂_seq (φ k) x) atTop (nhds (G₂ x)) :=
    fun x hx => stieltjesOfRat_tendsto_at_cont (fun k => hG₂_mono (φ k)) hL₂_mono hL₂_0 hL₂_1 hL₂ hx
  have hIoc₁_conv : ∀ c d : ℝ, c ≤ d → ContinuousAt G₁ c → ContinuousAt G₁ d →
      Tendsto (fun k => (ν₁ (φ k) (Set.Ioc c d)).toReal) atTop (nhds ((μ₁ (Set.Ioc c d)).toReal)) := by
    intro c d hcd hc hd
    have hμ_eq : (μ₁ (Set.Ioc c d)).toReal = G₁ d - G₁ c := by
      dsimp only [μ₁]; rw [G₁.measure_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (G₁.mono hcd))]
    rw [hμ_eq]
    have hseq_eq : ∀ k, (ν₁ (φ k) (Set.Ioc c d)).toReal = G₁_seq (φ k) d - G₁_seq (φ k) c := by
      intro k
      dsimp only [G₁_seq]
      have hunion : Set.Iic d = Set.Iic c ∪ Set.Ioc c d := (Set.Iic_union_Ioc_eq_Iic hcd).symm
      rw [hunion, measure_union (Set.Iic_disjoint_Ioc (le_refl _)) measurableSet_Ioc,
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]; ring
    simp_rw [hseq_eq]
    exact (hG₁_conv d hd).sub (hG₁_conv c hc)
  have hIoc₂_conv : ∀ c d : ℝ, c ≤ d → ContinuousAt G₂ c → ContinuousAt G₂ d →
      Tendsto (fun k => (ν₂ (φ k) (Set.Ioc c d)).toReal) atTop (nhds ((μ₂ (Set.Ioc c d)).toReal)) := by
    intro c d hcd hc hd
    have hμ_eq : (μ₂ (Set.Ioc c d)).toReal = G₂ d - G₂ c := by
      dsimp only [μ₂]; rw [G₂.measure_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (G₂.mono hcd))]
    rw [hμ_eq]
    have hseq_eq : ∀ k, (ν₂ (φ k) (Set.Ioc c d)).toReal = G₂_seq (φ k) d - G₂_seq (φ k) c := by
      intro k
      dsimp only [G₂_seq]
      have hunion : Set.Iic d = Set.Iic c ∪ Set.Ioc c d := (Set.Iic_union_Ioc_eq_Iic hcd).symm
      rw [hunion, measure_union (Set.Iic_disjoint_Ioc (le_refl _)) measurableSet_Ioc,
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]; ring
    simp_rw [hseq_eq]
    exact (hG₂_conv d hd).sub (hG₂_conv c hc)
  -- Key leakage fact: `(ν₁ (φ k) (Set.Iic 0)).toReal < 1 / (φ k + 1)`!
  have hleak_Iic : ∀ k, (ν₁ (φ k) (Set.Iic 0)).toReal < 1 / ((φ k : ℝ) + 1) := by
    intro k
    have hn1 : 1 ≤ n_seq (φ k) := by have := hn_ge (φ k); omega
    have hT_pos : 0 < evenTotalVar (n_seq (φ k)) (b_seq (φ k)) :=
      lt_of_lt_of_le (by norm_num) (evenTotalVar_ge_half (hb_seq (φ k)))
    rw [posGridMeasure_toReal_apply s (n_seq (φ k)) (b_seq (φ k)) measurableSet_Iic]
    have heq : ∑ i : Fin (n_seq (φ k) + 1),
        (if Even i.1 then if gridPt s (n_seq (φ k)) (i.1 : ℤ) ∈ Set.Iic 0 then
          max (evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) (i.1 : ℤ)) 0 else 0 else 0) =
        evenTailPos (n_seq (φ k)) (Nat.ceil (δ * (n_seq (φ k) : ℝ))) (b_seq (φ k)) /
          evenTotalVar (n_seq (φ k)) (b_seq (φ k)) := by
      unfold evenTailPos
      rw [Finset.sum_div, Finset.sum_filter, Fin.sum_univ_eq_sum_range
        (fun i => if Even i then if gridPt s (n_seq (φ k)) (i : ℤ) ∈ Set.Iic 0 then
          max (evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) (i : ℤ)) 0 else 0 else 0)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hle_n : i ≤ n_seq (φ k) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hiff : gridPt s (n_seq (φ k)) (i : ℤ) ≤ 0 ↔ Nat.ceil (δ * (n_seq (φ k) : ℝ)) ≤ i := by
        have h := gridPt_pos_iff hδ0 hδ1 hn1 (i : ℤ)
        rw [← not_lt, h, not_lt]; exact Int.ofNat_le
      by_cases hev : Even i
      · by_cases hle : gridPt s (n_seq (φ k)) (i : ℤ) ≤ 0
        · have hge : Nat.ceil (δ * (n_seq (φ k) : ℝ)) ≤ i := hiff.mp hle
          simp only [hev, Set.mem_Iic, hle, hge, and_self, ↓reduceIte]
          unfold evenNormCoeff
          have hcond : 0 ≤ (i : ℤ) ∧ (i : ℤ) ≤ (n_seq (φ k) : ℤ) ∧ Even (i : ℤ) :=
            ⟨Int.natCast_nonneg _, by exact_mod_cast hle_n, by obtain ⟨m, hm⟩ := hev; exact ⟨m, by omega⟩⟩
          rw [dif_pos hcond, Int.toNat_natCast]
          have hmax_div : max (binomWeight (n_seq (φ k)) i * dualPoly (n_seq (φ k)) (b_seq (φ k)) i / evenTotalVar (n_seq (φ k)) (b_seq (φ k))) 0 =
              max (binomWeight (n_seq (φ k)) i * dualPoly (n_seq (φ k)) (b_seq (φ k)) i) 0 / evenTotalVar (n_seq (φ k)) (b_seq (φ k)) := by
            rcases le_total (binomWeight (n_seq (φ k)) i * dualPoly (n_seq (φ k)) (b_seq (φ k)) i) 0 with h | h
            · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg h hT_pos.le), max_eq_right h, zero_div]
            · rw [max_eq_left (div_nonneg h hT_pos.le), max_eq_left h]
          rw [hmax_div]
          congr 1
          rw [mul_max_of_nonneg _ _ (binomWeight_nonneg _ _), mul_zero]
        · have hnotge : ¬ (Nat.ceil (δ * (n_seq (φ k) : ℝ)) ≤ i) := fun h => hle (hiff.mpr h)
          simp [hev, Set.mem_Iic, hle, hnotge]
      · simp [hev]
    rw [heq, div_lt_iff₀ hT_pos]
    exact hleak_seq (φ k)
  -- `n_seq (φ k) → ∞` as `k → ∞`:
  have hn_tend : Tendsto (fun k => (n_seq (φ k) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun k => (by exact_mod_cast (le_trans (Nat.le_succ (φ k)) (hn_ge (φ k))) : (φ k : ℝ) ≤ (n_seq (φ k) : ℝ))) ?_
    exact tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
  -- Extract `coeff_bounds_of_dual` at `u = 1` (used for sign, total mass, and non-vanishing):
  obtain ⟨C1_1, hC1_1, C2_1, hC2_1, N1, hN1_ge, hbd1⟩ := coeff_bounds_of_dual hHyp hs0 hs1 hh₀_pos 1 zero_lt_one
  -- Tail bound on `(ν₁ + ν₂)(Ioi R)` for any `u > 0`:
  have htail_u : ∀ u > (0 : ℝ), ∃ K_u > 0, ∃ N_u : ℕ,
      ∀ k, N_u ≤ k → ∀ R : ℝ,
        (ν₁ (φ k) (Set.Ioi R)).toReal + (ν₂ (φ k) (Set.Ioi R)).toReal ≤ K_u * Real.exp (-u * R) := by
    intro u hu
    obtain ⟨C1u, hC1u, _, _, Nu, hNu_ge, hbdu⟩ := coeff_bounds_of_dual hHyp hs0 hs1 hh₀_pos u hu
    obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.mp ((tendsto_atTop.mp hn_tend) (Nu : ℝ))
    refine ⟨C1u * (1 + 1 / (4 * airyScale s * u)), by positivity, K0, fun k hk R => ?_⟩
    have hnk : Nu ≤ n_seq (φ k) := by exact_mod_cast hK0 k hk
    have hn1 : 1 ≤ n_seq (φ k) := le_trans hNu_ge hnk
    rw [posGridMeasure_toReal_apply s _ _ measurableSet_Ioi, negGridMeasure_toReal_apply s _ _ measurableSet_Ioi,
      ← Finset.sum_add_distrib]
    have hsum : ∑ i : Fin (n_seq (φ k) + 1),
        ((if Even i.1 then if gridPt s (n_seq (φ k)) (i.1 : ℤ) ∈ Set.Ioi R then
            max (evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) (i.1 : ℤ)) 0 else 0 else 0) +
         (if Even i.1 then if gridPt s (n_seq (φ k)) (i.1 : ℤ) ∈ Set.Ioi R then
            max (-evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) (i.1 : ℤ)) 0 else 0 else 0)) =
        ∑ i : Fin (n_seq (φ k) + 1),
          (if Even i.1 ∧ R < gridPt s (n_seq (φ k)) (i.1 : ℤ) then
            |evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) (i.1 : ℤ)| * Real.exp (0 * gridPt s (n_seq (φ k)) (i.1 : ℤ)) else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h1 : Even i.1
      · by_cases h2 : R < gridPt s (n_seq (φ k)) (i.1 : ℤ)
        · simp only [h1, h2, Set.mem_Ioi, and_self, ↓reduceIte, zero_mul, Real.exp_zero, mul_one]
          have : ∀ x : ℝ, max x 0 + max (-x) 0 = |x| := fun x => by
            rcases le_total x 0 with hx | hx
            · rw [max_eq_right hx, max_eq_left (by linarith), abs_of_nonpos hx]; ring
            · rw [max_eq_left hx, max_eq_right (by linarith), abs_of_nonneg hx]; ring
          exact this _
        · simp [h1, h2]
      · simp [h1]
    rw [hsum]
    have hgt := grid_tail_exp_sum_le hs0 hs1 hn1 hC1u.le (le_refl 0) hu
      (fun i hi => (hbdu (n_seq (φ k)) hnk (b_seq (φ k)) (hb_seq (φ k)) (hdual_seq (φ k)) (i.1 : ℤ)
        (by obtain ⟨m, hm⟩ := hi; exact ⟨m, by omega⟩)).1) R
    rw [sub_zero] at hgt
    have hn_rpow_le : (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 := by
      have hge1 : (1 : ℝ) ≤ (n_seq (φ k) : ℝ) := by exact_mod_cast hn1
      exact Real.rpow_le_one_of_one_le_of_nonpos hge1 (by norm_num)
    exact hgt.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC1u.le) (Real.exp_pos _).le)
  -- Verify ALL FOUR hypotheses of `airy_sign_uncertainty_converse` for `μ₁, μ₂`:
  -- (H1) `h_neg`: `μ₁ (Iic 0) = 0`, so `μ₁ s ≤ μ₂ s` for all measurable `s ⊆ Iic 0`!
  have hμ₁_Iic0 : μ₁ (Set.Iic 0) = 0 := by
    have hle_c : ∀ c : ℝ, 0 < c → ContinuousAt G₁ c → (μ₁ (Set.Iic 0)).toReal ≤ (C1_1 / (4 * airyScale s)) * c := by
      intro c hc hc_cont
      -- Pick a continuity point `a < 0` and note `μ₁ (Iic 0) ≤ μ₁ (Iic c) = G₁ c - inf G₁ ≤ G₁ c`!
      have h1 : (μ₁ (Set.Iic 0)).toReal ≤ G₁ c := by
        have hbdd_bot : BddBelow (Set.range G₁) := ⟨0, by rintro _ ⟨x, rfl⟩; exact (stieltjesOfRat_bounds L₁ hL₁_mono hL₁_0 hL₁_1 x).1⟩
        have hinf_ge : 0 ≤ (⨅ x : ℝ, G₁ x) := le_ciInf fun x => (stieltjesOfRat_bounds L₁ hL₁_mono hL₁_0 hL₁_1 x).1
        have hlim_bot : Tendsto G₁ atBot (nhds (⨅ x : ℝ, G₁ x)) := tendsto_atBot_ciInf G₁.mono hbdd_bot
        have hmono : μ₁ (Set.Iic 0) ≤ μ₁ (Set.Iic c) := measure_mono (Set.Iic_subset_Iic.mpr hc.le)
        have htr := ENNReal.toReal_mono (measure_ne_top μ₁ _) hmono
        dsimp only [μ₁] at htr
        rw [G₁.measure_Iic hlim_bot c, ENNReal.toReal_ofReal (sub_nonneg.mpr (ciInf_le hbdd_bot c))] at htr
        linarith
      -- Bound `G₁_seq (φ k) c = ν₁(Iic 0) + ν₁(Ioc 0 c)`:
      obtain ⟨K1, hK1⟩ := Filter.eventually_atTop.mp ((tendsto_atTop.mp hn_tend) (N1 : ℝ))
      have hG_le : G₁ c ≤ (C1_1 / (4 * airyScale s)) * c := by
        have hlim_rhs : Tendsto (fun k => 1 / ((φ k : ℝ) + 1) +
            C1_1 * ((c / (4 * airyScale s)) + (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ))))
            atTop (nhds ((C1_1 / (4 * airyScale s)) * c)) := by
          have h1 : Tendsto (fun k => (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (nhds 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
          have h2 : Tendsto (fun k => (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ))) atTop (nhds 0) :=
            (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hn_tend
          have h3 := h1.add ((tendsto_const_nhds (x := C1_1)).mul ((tendsto_const_nhds (x := c / (4 * airyScale s))).add h2))
          convert h3 using 1; ring
        refine le_of_tendsto_of_tendsto (hG₁_conv c hc_cont) hlim_rhs ?_
        filter_upwards [eventually_ge_atTop K1] with k hk
        have hnk : N1 ≤ n_seq (φ k) := by exact_mod_cast hK1 k hk
        have hn1 : 1 ≤ n_seq (φ k) := le_trans hN1_ge hnk
        have hunion : Set.Iic c = Set.Iic 0 ∪ Set.Ioc 0 c := (Set.Iic_union_Ioc_eq_Iic hc.le).symm
        dsimp only [G₁_seq]
        rw [hunion, measure_union (Set.Iic_disjoint_Ioc (le_refl _)) measurableSet_Ioc,
          ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
        have h0 := hleak_Iic k
        have hIoc_le : (ν₁ (φ k) (Set.Ioc 0 c)).toReal ≤
            C1_1 * ((c / (4 * airyScale s)) + (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ))) := by
          let S_c := Finset.univ.filter fun i : Fin (n_seq (φ k) + 1) =>
            Even i.1 ∧ 0 < gridPt s (n_seq (φ k)) (i.1 : ℤ) ∧ gridPt s (n_seq (φ k)) (i.1 : ℤ) ≤ c
          have hsum_eq : (ν₁ (φ k) (Set.Ioc 0 c)).toReal =
              ∑ i ∈ S_c, max (evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) (i.1 : ℤ)) 0 := by
            rw [posGridMeasure_toReal_apply s _ _ measurableSet_Ioc, Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases h1' : Even i.1 <;> by_cases h2' : 0 < gridPt s (n_seq (φ k)) (i.1 : ℤ) ∧ gridPt s (n_seq (φ k)) (i.1 : ℤ) ≤ c <;>
              simp [h1', h2', Set.mem_Ioc]
          rw [hsum_eq]
          calc ∑ i ∈ S_c, max (evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) (i.1 : ℤ)) 0
              ≤ ∑ _i ∈ S_c, C1_1 * (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ)) := by
                refine Finset.sum_le_sum fun i hi => ?_
                simp only [S_c, Finset.mem_filter, Finset.mem_univ, true_and] at hi
                have hb := (hbd1 (n_seq (φ k)) hnk (b_seq (φ k)) (hb_seq (φ k)) (hdual_seq (φ k)) (i.1 : ℤ)
                  (by obtain ⟨m, hm⟩ := hi.1; exact ⟨m, by omega⟩)).1
                have hexp : Real.exp (-1 * gridPt s (n_seq (φ k)) (i.1 : ℤ)) ≤ 1 :=
                  Real.exp_le_one_iff.mpr (by linarith [hi.2.1])
                have hle_abs : max (evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) (i.1 : ℤ)) 0 ≤
                    |evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) (i.1 : ℤ)| :=
                  max_le (le_abs_self _) (abs_nonneg _)
                have hpos_f : 0 ≤ C1_1 * (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ)) :=
                  mul_nonneg hC1_1.le (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega : 0 < n_seq (φ k))) _).le
                exact hle_abs.trans (hb.trans (by nlinarith))
            _ = (S_c.card : ℝ) * (C1_1 * (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (c / gridStep s (n_seq (φ k)) + 1) * (C1_1 * (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ))) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                simpa using card_even_gridPt_Ioc_le hs0 hs1 hn1 hc.le
            _ = C1_1 * ((c / (4 * airyScale s)) + (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ))) := by
                unfold gridStep
                have hne : (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ)) ≠ 0 :=
                  (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega : 0 < n_seq (φ k))) _).ne'
                field_simp [hne, hα.ne']
        linarith
      linarith
    have hzero : (μ₁ (Set.Iic 0)).toReal = 0 := by
      apply le_antisymm _ ENNReal.toReal_nonneg
      by_contra hpos; push Not at hpos
      let ε_c : ℝ := (μ₁ (Set.Iic 0)).toReal * (4 * airyScale s) / (2 * C1_1)
      have hε_c : 0 < ε_c := by dsimp only [ε_c]; positivity
      obtain ⟨c, hc_ioo, hc_cont, _⟩ := exists_joint_cont_btwn G₁.mono G₂.mono hε_c
      have hle := hle_c c hc_ioo.1 hc_cont
      have hlt : (C1_1 / (4 * airyScale s)) * c < (μ₁ (Set.Iic 0)).toReal := by
        have h1 : (C1_1 / (4 * airyScale s)) * ε_c = (μ₁ (Set.Iic 0)).toReal / 2 := by
          dsimp only [ε_c]; field_simp [hC1_1.ne', hα.ne']
        have h2 : (C1_1 / (4 * airyScale s)) * c < (C1_1 / (4 * airyScale s)) * ε_c :=
          mul_lt_mul_of_pos_left hc_ioo.2 (by positivity)
        linarith
      linarith
    exact (ENNReal.toReal_eq_zero_iff _).mp hzero |>.resolve_right (measure_ne_top μ₁ _)
  have h_neg : ∀ S : Set ℝ, MeasurableSet S → S ⊆ Set.Iic 0 → μ₁ S ≤ μ₂ S := by
    intro S _ hS
    calc μ₁ S ≤ μ₁ (Set.Iic 0) := measure_mono hS
      _ = 0 := hμ₁_Iic0
      _ ≤ μ₂ S := bot_le
  -- (H2) `h_tot`: `μ₂ Set.univ ≤ μ₁ Set.univ`!
  obtain ⟨K_tail1, hK_tail1, N_tail1, htail1⟩ := htail_u 1 zero_lt_one
  have h_tot : μ₂ Set.univ ≤ μ₁ Set.univ := by
    rw [← ENNReal.toReal_le_toReal (measure_ne_top μ₂ _) (measure_ne_top μ₁ _)]
    by_contra hlt; push Not at hlt
    let gap : ℝ := (μ₂ Set.univ).toReal - (μ₁ Set.univ).toReal
    have hgap : 0 < gap := sub_pos.mpr hlt
    -- Choose `b > 0` large enough that `K_tail1 * exp(-b) < gap / 4` and `μ₂(Ioi b) < gap / 4`,
    -- and `a < 0` negative enough that `μ₂(Iic a) < gap / 4`!
    have hlim_top2 : Tendsto (fun x : ℝ => (μ₂ (Set.Ioi x)).toReal) atTop (nhds 0) := by
      have hbdd : BddAbove (Set.range G₂) := ⟨1, by rintro _ ⟨x, rfl⟩; exact (stieltjesOfRat_bounds L₂ hL₂_mono hL₂_0 hL₂_1 x).2⟩
      have hlim := tendsto_atTop_ciSup G₂.mono hbdd
      have heq : ∀ x : ℝ, (μ₂ (Set.Ioi x)).toReal = (⨆ y : ℝ, G₂ y) - G₂ x := fun x => by
        dsimp only [μ₂]; rw [G₂.measure_Ioi hlim x, ENNReal.toReal_ofReal (sub_nonneg.mpr (le_ciSup hbdd x))]
      simp_rw [heq]; simpa [sub_self] using (tendsto_const_nhds (x := ⨆ y : ℝ, G₂ y)).sub hlim
    have hlim_bot2 : Tendsto (fun x : ℝ => (μ₂ (Set.Iic x)).toReal) atBot (nhds 0) := by
      have hbdd : BddBelow (Set.range G₂) := ⟨0, by rintro _ ⟨x, rfl⟩; exact (stieltjesOfRat_bounds L₂ hL₂_mono hL₂_0 hL₂_1 x).1⟩
      have hlim := tendsto_atBot_ciInf G₂.mono hbdd
      have heq : ∀ x : ℝ, (μ₂ (Set.Iic x)).toReal = G₂ x - (⨅ y : ℝ, G₂ y) := fun x => by
        dsimp only [μ₂]; rw [G₂.measure_Iic hlim x, ENNReal.toReal_ofReal (sub_nonneg.mpr (ciInf_le hbdd x))]
      simp_rw [heq]; simpa [sub_self] using hlim.sub (tendsto_const_nhds (x := ⨅ y : ℝ, G₂ y))
    obtain ⟨B1, hB1⟩ := (Metric.tendsto_atTop.mp hlim_top2) (gap / 4) (by positivity)
    obtain ⟨A1, hA1⟩ := Filter.eventually_atBot.mp ((Metric.tendsto_nhds.mp hlim_bot2) (gap / 4) (by positivity))
    let B0 : ℝ := max (max B1 1) (Real.log (4 * K_tail1 / gap) + 1)
    let A0 : ℝ := min A1 (-1)
    obtain ⟨b, hb_ioo, hb1, hb2⟩ := exists_joint_cont_btwn G₁.mono G₂.mono (show B0 < B0 + 1 by linarith)
    obtain ⟨a, ha_ioo, ha1, ha2⟩ := exists_joint_cont_btwn G₁.mono G₂.mono (show A0 - 1 < A0 by linarith)
    have hab : a < b := by
      have : A0 ≤ -1 := min_le_right _ _
      have : 1 ≤ B0 := (le_max_right _ _).trans (le_max_left _ _)
      linarith [ha_ioo.2, hb_ioo.1]
    have hμ₂_Ioc_ge : (μ₂ Set.univ).toReal - gap / 2 < (μ₂ (Set.Ioc a b)).toReal := by
      have hsplit1 : (Set.univ : Set ℝ) = Set.Iic a ∪ Set.Ioi a := (Set.Iic_union_Ioi (a := a)).symm
      have hsplit2 : Set.Ioi a = Set.Ioc a b ∪ Set.Ioi b := (Set.Ioc_union_Ioi_eq_Ioi hab.le).symm
      have huniv2 : (μ₂ Set.univ).toReal = (μ₂ (Set.Iic a)).toReal + (μ₂ (Set.Ioc a b)).toReal + (μ₂ (Set.Ioi b)).toReal := by
        rw [hsplit1, measure_union (Set.Iic_disjoint_Ioi (le_refl _)) measurableSet_Ioi,
          hsplit2, measure_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi,
          ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩),
          ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]; ring
      have hA : (μ₂ (Set.Iic a)).toReal < gap / 4 := by
        have := hA1 a (le_trans ha_ioo.2.le (min_le_left _ _))
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at this; exact this
      have hB : (μ₂ (Set.Ioi b)).toReal < gap / 4 := by
        have := hB1 b (le_trans ((le_max_left _ _).trans (le_max_left _ _)) hb_ioo.1.le)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at this; exact this
      linarith
    have hdiff_le : (μ₂ (Set.Ioc a b)).toReal - (μ₁ (Set.Ioc a b)).toReal ≤ K_tail1 * Real.exp (-b) := by
      have hlim_lhs := (hIoc₂_conv a b hab.le ha2 hb2).sub (hIoc₁_conv a b hab.le ha1 hb1)
      have hlim_rhs : Tendsto (fun k => 1 / ((φ k : ℝ) + 1) + K_tail1 * Real.exp (-b))
          atTop (nhds (K_tail1 * Real.exp (-b))) := by
        simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop).add
          (tendsto_const_nhds (x := K_tail1 * Real.exp (-b)))
      refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
      filter_upwards [eventually_ge_atTop N_tail1] with k hk
      -- Since `∑ c_{n,i} > 0`, `(ν₂ Set.univ).toReal < (ν₁ Set.univ).toReal`:
      have htot_k : (ν₂ (φ k) Set.univ).toReal < (ν₁ (φ k) Set.univ).toReal := by
        have hpos := evenNormCoeff_sum_pos (hb_seq (φ k))
        have hsub : (ν₁ (φ k) Set.univ).toReal - (ν₂ (φ k) Set.univ).toReal =
            ∑ i : Fin (n_seq (φ k) + 1), if Even i.1 then evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) (i.1 : ℤ) else 0 := by
          rw [posGridMeasure_toReal_apply s _ _ MeasurableSet.univ, negGridMeasure_toReal_apply s _ _ MeasurableSet.univ,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hev : Even i.1
          · simp only [hev, Set.mem_univ, ↓reduceIte]
            have : ∀ x : ℝ, max x 0 - max (-x) 0 = x := fun x => by
              rcases le_total x 0 with hx | hx
              · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
              · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
            exact this _
          · simp [hev]
        linarith
      have hsplit1 : (Set.univ : Set ℝ) = Set.Iic a ∪ Set.Ioi a := (Set.Iic_union_Ioi (a := a)).symm
      have hsplit2 : Set.Ioi a = Set.Ioc a b ∪ Set.Ioi b := (Set.Ioc_union_Ioi_eq_Ioi hab.le).symm
      have huniv1 : (ν₁ (φ k) Set.univ).toReal =
          (ν₁ (φ k) (Set.Iic a)).toReal + (ν₁ (φ k) (Set.Ioc a b)).toReal + (ν₁ (φ k) (Set.Ioi b)).toReal := by
        rw [hsplit1, measure_union (Set.Iic_disjoint_Ioi (le_refl _)) measurableSet_Ioi,
          hsplit2, measure_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi,
          ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩),
          ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]; ring
      have hIoc2_le : (ν₂ (φ k) (Set.Ioc a b)).toReal ≤ (ν₂ (φ k) Set.univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
      have hIic1_le : (ν₁ (φ k) (Set.Iic a)).toReal ≤ (ν₁ (φ k) (Set.Iic 0)).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Iic_subset_Iic.mpr (by linarith [ha_ioo.2, min_le_right A1 (-1)])))
      have hIoi1_le : (ν₁ (φ k) (Set.Ioi b)).toReal ≤ K_tail1 * Real.exp (-b) := by
        have ht := htail1 k hk b
        rw [neg_one_mul] at ht
        linarith [ENNReal.toReal_nonneg (a := ν₂ (φ k) (Set.Ioi b))]
      linarith [hleak_Iic k]
    have hKexp_lt : K_tail1 * Real.exp (-b) < gap / 4 := by
      have hb_gt : Real.log (4 * K_tail1 / gap) < b :=
        lt_of_lt_of_le (by linarith : Real.log (4 * K_tail1 / gap) < Real.log (4 * K_tail1 / gap) + 1)
          ((le_max_right _ _).trans hb_ioo.1.le)
      have h1 : 4 * K_tail1 / gap < Real.exp b := (Real.log_lt_iff_lt_exp (by positivity)).mp hb_gt
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos b)]
      have h2 := (div_lt_iff₀ hgap).mp h1
      linarith
    have hμ₁_le : (μ₁ (Set.Ioc a b)).toReal ≤ (μ₁ Set.univ).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
    linarith
  -- (H3) `h_exp1, h_exp2`: Exponential integrability for all `u > 0`!
  have hμ_tail_u : ∀ u > (0 : ℝ), ∃ K_u > 0, ∀ R : ℝ,
      (μ₁ (Set.Ioi R)).toReal + (μ₂ (Set.Ioi R)).toReal ≤ K_u * Real.exp (-u * R) := by
    intro u hu
    obtain ⟨Ku, hKu, Nu, htu⟩ := htail_u u hu
    refine ⟨Ku * Real.exp u, by positivity, fun R => ?_⟩
    obtain ⟨c, hc_ioo, hc1, hc2⟩ := exists_joint_cont_btwn G₁.mono G₂.mono (show R - 1 < R by linarith)
    -- For every continuity point `S > c`, `(μ₁ + μ₂)(Ioc c S) ≤ Ku * exp(-u * c)`:
    have hIoc_le : ∀ S : ℝ, c < S → ContinuousAt G₁ S → ContinuousAt G₂ S →
        (μ₁ (Set.Ioc c S)).toReal + (μ₂ (Set.Ioc c S)).toReal ≤ Ku * Real.exp (-u * c) := by
      intro S hS hS1 hS2
      refine le_of_tendsto ((hIoc₁_conv c S hS.le hc1 hS1).add (hIoc₂_conv c S hS.le hc2 hS2)) ?_
      filter_upwards [eventually_ge_atTop Nu] with k hk
      have h1 : (ν₁ (φ k) (Set.Ioc c S)).toReal ≤ (ν₁ (φ k) (Set.Ioi c)).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.Ioc_subset_Ioi_self)
      have h2 : (ν₂ (φ k) (Set.Ioc c S)).toReal ≤ (ν₂ (φ k) (Set.Ioi c)).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.Ioc_subset_Ioi_self)
      linarith [htu k hk c]
    -- Let `S → ∞` along continuity points `S_m ∈ (c + m, c + m + 1)`:
    have hex_S : ∀ m : ℕ, ∃ S ∈ Set.Ioo (c + (m : ℝ) + 1) (c + (m : ℝ) + 2), ContinuousAt G₁ S ∧ ContinuousAt G₂ S :=
      fun m => exists_joint_cont_btwn G₁.mono G₂.mono (by linarith)
    choose S_seq hS_ioo hS1 hS2 using hex_S
    have hS_tend : Tendsto S_seq atTop atTop := by
      refine tendsto_atTop_mono (fun m => (hS_ioo m).1.le) ?_
      exact (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
    have hlim1 : Tendsto (fun m => (μ₁ (Set.Ioc c (S_seq m))).toReal) atTop (nhds ((μ₁ (Set.Ioi c)).toReal)) := by
      have hbdd : BddAbove (Set.range G₁) := ⟨1, by rintro _ ⟨x, rfl⟩; exact (stieltjesOfRat_bounds L₁ hL₁_mono hL₁_0 hL₁_1 x).2⟩
      have hlim := (tendsto_atTop_ciSup G₁.mono hbdd).comp hS_tend
      have heq_m : ∀ m, (μ₁ (Set.Ioc c (S_seq m))).toReal = G₁ (S_seq m) - G₁ c := fun m => by
        dsimp only [μ₁]; rw [G₁.measure_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (G₁.mono (by linarith [(hS_ioo m).1])))]
      have heq_lim : (μ₁ (Set.Ioi c)).toReal = (⨆ x : ℝ, G₁ x) - G₁ c := by
        dsimp only [μ₁]; rw [G₁.measure_Ioi (tendsto_atTop_ciSup G₁.mono hbdd) c, ENNReal.toReal_ofReal (sub_nonneg.mpr (le_ciSup hbdd c))]
      simp_rw [heq_m, heq_lim]; exact hlim.sub tendsto_const_nhds
    have hlim2 : Tendsto (fun m => (μ₂ (Set.Ioc c (S_seq m))).toReal) atTop (nhds ((μ₂ (Set.Ioi c)).toReal)) := by
      have hbdd : BddAbove (Set.range G₂) := ⟨1, by rintro _ ⟨x, rfl⟩; exact (stieltjesOfRat_bounds L₂ hL₂_mono hL₂_0 hL₂_1 x).2⟩
      have hlim := (tendsto_atTop_ciSup G₂.mono hbdd).comp hS_tend
      have heq_m : ∀ m, (μ₂ (Set.Ioc c (S_seq m))).toReal = G₂ (S_seq m) - G₂ c := fun m => by
        dsimp only [μ₂]; rw [G₂.measure_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (G₂.mono (by linarith [(hS_ioo m).1])))]
      have heq_lim : (μ₂ (Set.Ioi c)).toReal = (⨆ x : ℝ, G₂ x) - G₂ c := by
        dsimp only [μ₂]; rw [G₂.measure_Ioi (tendsto_atTop_ciSup G₂.mono hbdd) c, ENNReal.toReal_ofReal (sub_nonneg.mpr (le_ciSup hbdd c))]
      simp_rw [heq_m, heq_lim]; exact hlim.sub tendsto_const_nhds
    have hIoi_c : (μ₁ (Set.Ioi c)).toReal + (μ₂ (Set.Ioi c)).toReal ≤ Ku * Real.exp (-u * c) :=
      le_of_tendsto (hlim1.add hlim2) (Filter.Eventually.of_forall fun m =>
        hIoc_le (S_seq m) (by linarith [(hS_ioo m).1]) (hS1 m) (hS2 m))
    have h1 : (μ₁ (Set.Ioi R)).toReal ≤ (μ₁ (Set.Ioi c)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Ioi_subset_Ioi hc_ioo.2.le))
    have h2 : (μ₂ (Set.Ioi R)).toReal ≤ (μ₂ (Set.Ioi c)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Ioi_subset_Ioi hc_ioo.2.le))
    have hexp : Real.exp (-u * c) ≤ Real.exp u * Real.exp (-u * R) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [hc_ioo.1])
    calc (μ₁ (Set.Ioi R)).toReal + (μ₂ (Set.Ioi R)).toReal
        ≤ Ku * Real.exp (-u * c) := by linarith
      _ ≤ Ku * (Real.exp u * Real.exp (-u * R)) := mul_le_mul_of_nonneg_left hexp hKu.le
      _ = Ku * Real.exp u * Real.exp (-u * R) := by ring
  have h_exp1 : ∀ u > (0 : ℝ), Integrable (fun τ : ℝ => Real.exp (u * τ)) μ₁ :=
    integrable_exp_of_Ioi_tail μ₁ fun u hu => by
      obtain ⟨K, hK, hbd⟩ := hμ_tail_u u hu
      exact ⟨K, hK, fun R => by linarith [hbd R, ENNReal.toReal_nonneg (a := μ₂ (Set.Ioi R))]⟩
  have h_exp2 : ∀ u > (0 : ℝ), Integrable (fun τ : ℝ => Real.exp (u * τ)) μ₂ :=
    integrable_exp_of_Ioi_tail μ₂ fun u hu => by
      obtain ⟨K, hK, hbd⟩ := hμ_tail_u u hu
      exact ⟨K, hK, fun R => by linarith [hbd R, ENNReal.toReal_nonneg (a := μ₁ (Set.Ioi R))]⟩
  -- (H4) `h_bound`: `‖(∫ exp(w τ) dμ₁) - (∫ exp(w τ) dμ₂)‖ ≤ exp(h_tilde * w.re + (w^3).re / 12)` on `Re w > 0`!
  obtain ⟨δ_s, hδ_s, ε_loc, hε_loc, _, C_R, hCR_pos, hlocal⟩ := perronEnvelope_local_cubic_bound hHyp hs0 hs1
  have h_bound : ∀ w : ℂ, 0 < w.re →
      ‖(∫ τ : ℝ, Complex.exp (w * (τ : ℂ)) ∂μ₁) - ∫ τ : ℝ, Complex.exp (w * (τ : ℂ)) ∂μ₂‖ ≤
        1 * Real.exp (h_tilde * w.re + (w ^ 3).re / 12) := by
    intro w hw
    rw [one_mul]
    let u : ℝ := w.re
    have hu : 0 < u := hw
    -- Step A: `limsup_k ‖F_k(w)‖ ≤ exp(h_tilde * w.re + (w^3).re / 12)`!
    let Fk : ℕ → ℂ := fun k =>
      (∫ τ : ℝ, Complex.exp (w * (τ : ℂ)) ∂(ν₁ (φ k))) - ∫ τ : ℝ, Complex.exp (w * (τ : ℂ)) ∂(ν₂ (φ k))
    have hFk_bound : ∀ᶠ k in atTop,
        ‖Fk k‖ ≤ Real.exp ((n_seq (φ k) : ℝ) *
          (perronEnvelope (salmonRate (s + h₀ * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ))))
            (((airyScale s * (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) * w) -
          s * (airyScale s * (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ)) * w.re))) := by
      refine Filter.Eventually.of_forall fun k => ?_
      have hn1 : 1 ≤ n_seq (φ k) := by have := hn_ge (φ k); omega
      let z_k : ℂ := ((airyScale s * (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) * w
      have hFk_eq : Fk k = Complex.exp (-((n_seq (φ k) : ℂ) * (s : ℂ) * z_k)) *
          evenExpPoly (n_seq (φ k)) (b_seq (φ k)) z_k := by
        dsimp only [Fk]
        rw [gridMeasure_integral_diff,
          Fin.sum_univ_eq_sum_range (fun i => if Even i then
            (evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) (i : ℤ) : ℂ) * Complex.exp (w * (gridPt s (n_seq (φ k)) (i : ℤ) : ℂ)) else 0)]
        unfold evenExpPoly
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hle_n : i ≤ n_seq (φ k) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        by_cases hev : Even i
        · simp only [hev, ↓reduceIte]
          unfold evenNormCoeff
          have hcond : 0 ≤ (i : ℤ) ∧ (i : ℤ) ≤ (n_seq (φ k) : ℤ) ∧ Even (i : ℤ) :=
            ⟨Int.natCast_nonneg _, by exact_mod_cast hle_n, by obtain ⟨m, hm⟩ := hev; exact ⟨m, by omega⟩⟩
          rw [dif_pos hcond, Int.toNat_natCast, ← mul_assoc, mul_comm (Complex.exp _) _, mul_assoc, ← Complex.exp_add]
          congr 2
          unfold gridPt; dsimp only [z_k]; push_cast; ring
        · simp [hev]
      rw [hFk_eq, norm_mul, Complex.norm_exp]
      have hre : (-((n_seq (φ k) : ℂ) * (s : ℂ) * z_k)).re =
          -(n_seq (φ k) : ℝ) * (s * (airyScale s * (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ)) * w.re)) := by
        dsimp only [z_k]; simp [Complex.mul_re]; ring
      rw [hre]
      calc Real.exp (-(n_seq (φ k) : ℝ) * (s * (airyScale s * (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ)) * w.re))) *
            ‖evenExpPoly (n_seq (φ k)) (b_seq (φ k)) z_k‖
          ≤ Real.exp (-(n_seq (φ k) : ℝ) * (s * (airyScale s * (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ)) * w.re))) *
            Real.exp ((n_seq (φ k) : ℝ) * perronEnvelope (salmonRate (s + h₀ * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ)))) z_k) :=
            mul_le_mul_of_nonneg_left (norm_evenExpPoly_le_exp_perronEnvelope hn1 (hb_seq (φ k)) (hdual_seq (φ k)) z_k) (Real.exp_pos _).le
        _ = Real.exp ((n_seq (φ k) : ℝ) *
              (perronEnvelope (salmonRate (s + h₀ * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ)))) z_k -
                s * (airyScale s * (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ)) * w.re))) := by
            rw [← Real.exp_add]; congr 1; ring
    have hV_lim : Tendsto (fun k =>
        (n_seq (φ k) : ℝ) *
          (perronEnvelope (salmonRate (s + h₀ * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ))))
            (((airyScale s * (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) * w) -
          s * (airyScale s * (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ)) * w.re)))
        atTop (nhds (h_tilde * w.re + (w ^ 3).re / 12)) := by
      have hsn_lim : Tendsto (fun k => s + h₀ * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ))) atTop (nhds s) := by
        simpa using tendsto_const_nhds.add
          (tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hn_tend))
      have ha_lim : Tendsto (fun k => cubicCurvature (s + h₀ * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ)))) atTop (nhds (cubicCurvature s)) :=
        (continuousAt_cubicCurvature hs0 hs1).tendsto.comp hsn_lim
      have hmain_lim : Tendsto (fun k => h_tilde * w.re +
          cubicCurvature (s + h₀ * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ))) * airyScale s ^ 3 * (w ^ 3).re)
          atTop (nhds (h_tilde * w.re + (w ^ 3).re / 12)) := by
        have h1 := (tendsto_const_nhds (x := h_tilde * w.re)).add ((ha_lim.mul_const (airyScale s ^ 3)).mul_const (w ^ 3).re)
        have hval : cubicCurvature s * airyScale s ^ 3 * (w ^ 3).re = (w ^ 3).re / 12 := by
          have := airyScale_cube hs0 hs1
          have : cubicCurvature s * airyScale s ^ 3 = 1 / 12 := by linarith
          rw [this]; ring
        rwa [hval] at h1
      have hrem_lim : Tendsto (fun k => C_R * (airyScale s) ^ 5 * w.re * (w.re ^ 2 + w.im ^ 2) ^ 2 *
          (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ))) atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hn_tend)
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K1, hK1⟩ := Metric.tendsto_atTop.mp hmain_lim (ε / 2) (by positivity)
      obtain ⟨K2, hK2⟩ := Metric.tendsto_atTop.mp hrem_lim (ε / 2) (by positivity)
      have hev_small : ∀ᶠ k in atTop,
          |s + h₀ * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ)) - s| ≤ δ_s ∧
          airyScale s * (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ)) * w.re ≤ ε_loc ∧
          |airyScale s * (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ)) * w.im| ≤ ε_loc := by
        have h1 : ∀ᶠ k in atTop, |s + h₀ * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ)) - s| < δ_s :=
          (hsn_lim.eventually (Metric.ball_mem_nhds s hδ_s)).mono fun k hk => by
            simpa [Metric.mem_ball, Real.dist_eq] using hk
        have h2 : ∀ᶠ k in atTop, airyScale s * (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ)) * w.re < ε_loc := by
          have ht : Tendsto (fun k => airyScale s * (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ)) * w.re) atTop (nhds 0) := by
            simpa using (tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hn_tend)).mul_const w.re
          exact (ht.eventually (Iio_mem_nhds hε_loc))
        have h3 : ∀ᶠ k in atTop, |airyScale s * (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ)) * w.im| < ε_loc := by
          have ht : Tendsto (fun k => |airyScale s * (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ)) * w.im|) atTop (nhds 0) := by
            simpa using ((tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hn_tend)).mul_const w.im).abs
          exact (ht.eventually (Iio_mem_nhds hε_loc))
        filter_upwards [h1, h2, h3] with k hk1 hk2 hk3
        exact ⟨hk1.le, hk2.le, hk3.le⟩
      obtain ⟨K3, hK3⟩ := Filter.eventually_atTop.mp hev_small
      refine ⟨max (max K1 K2) K3, fun k hk => ?_⟩
      have hk1 : K1 ≤ k := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hk
      have hk2 : K2 ≤ k := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hk
      have hk3 : K3 ≤ k := le_trans (le_max_right _ _) hk
      obtain ⟨hsn_c, hx_le, hy_le⟩ := hK3 k hk3
      have hn_pos : (0 : ℝ) < (n_seq (φ k) : ℝ) := Nat.cast_pos.mpr (by have := hn_ge (φ k); omega)
      let x := airyScale s * (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ)) * w.re
      let y := airyScale s * (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ)) * w.im
      have hx_pos : 0 < x := by dsimp only [x]; positivity
      have hloc_k := (hlocal _ hsn_c).1 x y hx_pos hx_le hy_le
      have hz_eq : (((airyScale s * (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) * w) = (x : ℂ) + (y : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [x, y]
      rw [hz_eq, hloc_k.1]
      have hcb : (w ^ 3).re = w.re ^ 3 - 3 * w.re * w.im ^ 2 := by
        have : w ^ 3 = w * w * w := by ring
        rw [this]; simp [Complex.mul_re, Complex.mul_im]; ring
      have hexpand : (n_seq (φ k) : ℝ) * ((s + h₀ * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ))) * x +
            cubicCurvature (s + h₀ * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ))) * (x ^ 3 - 3 * x * y ^ 2) - s * x) =
          h_tilde * w.re + cubicCurvature (s + h₀ * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ))) * airyScale s ^ 3 * (w ^ 3).re := by
        dsimp only [x, y, h_tilde]
        have h1 : (n_seq (φ k) : ℝ) * ((n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ)) * (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ))) = 1 := by
          calc (n_seq (φ k) : ℝ) * ((n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ)) * (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ)))
              = (n_seq (φ k) : ℝ) ^ (1 : ℝ) * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ) + -(1 / 3 : ℝ)) := by
                rw [Real.rpow_one, ← Real.rpow_add hn_pos]
            _ = (n_seq (φ k) : ℝ) ^ ((1 : ℝ) + (-(2 / 3 : ℝ) + -(1 / 3 : ℝ))) := (Real.rpow_add hn_pos _ _).symm
            _ = 1 := by norm_num
        have h2 : (n_seq (φ k) : ℝ) * ((n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ))) ^ 3 = 1 := by
          calc (n_seq (φ k) : ℝ) * ((n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ))) ^ 3
              = (n_seq (φ k) : ℝ) ^ (1 : ℝ) * (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ) * (3 : ℕ)) := by
                rw [Real.rpow_one, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
            _ = (n_seq (φ k) : ℝ) ^ ((1 : ℝ) + -(1 / 3 : ℝ) * (3 : ℕ)) := (Real.rpow_add hn_pos _ _).symm
            _ = 1 := by norm_num
        rw [hcb]; linear_combination h₀ * airyScale s * w.re * h1 +
          cubicCurvature (s + h₀ * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ))) * airyScale s ^ 3 * (w.re ^ 3 - 3 * w.re * w.im ^ 2) * h2
      have hrem_bd : |(n_seq (φ k) : ℝ) * (Fs (s + h₀ * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ))) ((x : ℂ) + (y : ℂ) * Complex.I) -
            ((s + h₀ * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) -
            (cubicCurvature (s + h₀ * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ 3).re| ≤
          C_R * airyScale s ^ 5 * w.re * (w.re ^ 2 + w.im ^ 2) ^ 2 * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ)) := by
        rw [abs_mul, abs_of_pos hn_pos]
        calc (n_seq (φ k) : ℝ) * |_| ≤ (n_seq (φ k) : ℝ) * (C_R * x * (x ^ 2 + y ^ 2) ^ 2) :=
              mul_le_mul_of_nonneg_left hloc_k.2 hn_pos.le
          _ = C_R * airyScale s ^ 5 * w.re * (w.re ^ 2 + w.im ^ 2) ^ 2 * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ)) := by
              dsimp only [x, y]
              have h5 : (n_seq (φ k) : ℝ) * ((n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ))) ^ 5 = (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ)) := by
                calc (n_seq (φ k) : ℝ) * ((n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ))) ^ 5
                    = (n_seq (φ k) : ℝ) ^ (1 : ℝ) * (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ) * (5 : ℕ)) := by
                      rw [Real.rpow_one, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
                  _ = (n_seq (φ k) : ℝ) ^ ((1 : ℝ) + -(1 / 3 : ℝ) * (5 : ℕ)) := (Real.rpow_add hn_pos _ _).symm
                  _ = (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ)) := by congr 1; norm_num
              linear_combination C_R * airyScale s ^ 5 * w.re * (w.re ^ 2 + w.im ^ 2) ^ 2 * h5
      have hm_err := hK1 k hk1
      have hr_err := hK2 k hk2
      rw [Real.dist_eq] at hm_err hr_err ⊢
      rw [sub_zero, abs_of_nonneg (by positivity)] at hr_err
      have hsplit_eq : (n_seq (φ k) : ℝ) * ((s + h₀ * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ))) * x +
            cubicCurvature (s + h₀ * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ))) * (x ^ 3 - 3 * x * y ^ 2) +
            (Fs (s + h₀ * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ))) ((x : ℂ) + (y : ℂ) * Complex.I) -
              ((s + h₀ * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) -
              (cubicCurvature (s + h₀ * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ 3).re - s * x) -
          (h_tilde * w.re + (w ^ 3).re / 12) =
          ((h_tilde * w.re + cubicCurvature (s + h₀ * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ))) * airyScale s ^ 3 * (w ^ 3).re) -
            (h_tilde * w.re + (w ^ 3).re / 12)) +
          (n_seq (φ k) : ℝ) * (Fs (s + h₀ * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ))) ((x : ℂ) + (y : ℂ) * Complex.I) -
            ((s + h₀ * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) -
            (cubicCurvature (s + h₀ * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ 3).re := by
        linear_combination hexpand
      rw [hsplit_eq]
      exact (abs_add_le _ _).trans_lt (by linarith)
    -- Step B: Show `Fk k → (∫ exp(w τ) dμ₁) - (∫ exp(w τ) dμ₂)` by truncating to `Ioc a b`!
    have hFk_tend : Tendsto Fk atTop
        (nhds ((∫ τ : ℝ, Complex.exp (w * (τ : ℂ)) ∂μ₁) - ∫ τ : ℝ, Complex.exp (w * (τ : ℂ)) ∂μ₂)) := by
      -- Uniform tail bound at `u' = 2 u` for BOTH `ν_k` and `μ`:
      obtain ⟨C1_2u, hC1_2u, _, _, N2u, hN2u_ge, hbd2u⟩ := coeff_bounds_of_dual hHyp hs0 hs1 hh₀_pos (2 * u) (by positivity)
      obtain ⟨K2u, hK2u⟩ := Filter.eventually_atTop.mp ((tendsto_atTop.mp hn_tend) (N2u : ℝ))
      let C_tail_nu : ℝ := C1_2u * (1 + 1 / (4 * airyScale s * u))
      have htail_nu_exp : ∀ k, K2u ≤ k → ∀ R : ℝ,
          (∫ τ in Set.Ioi R, Real.exp (u * τ) ∂(ν₁ (φ k))) + (∫ τ in Set.Ioi R, Real.exp (u * τ) ∂(ν₂ (φ k))) ≤
            C_tail_nu * Real.exp (-u * R) := by
        intro k hk R
        have hnk : N2u ≤ n_seq (φ k) := by exact_mod_cast hK2u k hk
        have hn1 : 1 ≤ n_seq (φ k) := le_trans hN2u_ge hnk
        have hint_sum1 : ∫ τ in Set.Ioi R, Real.exp (u * τ) ∂(ν₁ (φ k)) =
            ∑ i : Fin (n_seq (φ k) + 1),
              if Even i.1 ∧ R < gridPt s (n_seq (φ k)) (i.1 : ℤ) then
                max (evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) (i.1 : ℤ)) 0 *
                  Real.exp (u * gridPt s (n_seq (φ k)) (i.1 : ℤ))
              else 0 := by
          change ∫ τ, Real.exp (u * τ) ∂((∑ i : Fin (n_seq (φ k) + 1),
            if Even i.1 then ENNReal.ofReal (max (evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) (i.1 : ℤ)) 0) •
              Measure.dirac (gridPt s (n_seq (φ k)) (i.1 : ℤ)) else 0).restrict (Set.Ioi R)) = _
          rw [restrict_finset_sum_measure_aux, integral_finset_sum_measure_aux _ _ _ (fun i _ => by
            split_ifs
            · exact ((integrable_dirac (by simp)).smul_measure (by simp)).integrableOn
            · rw [Measure.restrict_zero]; exact integrable_zero_measure)]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hev : Even i.1
          · rw [if_pos hev, Measure.restrict_smul, integral_smul_measure,
              ← integral_indicator measurableSet_Ioi, integral_dirac,
              ENNReal.toReal_ofReal (le_max_right _ _), smul_eq_mul]
            by_cases hR : R < gridPt s (n_seq (φ k)) (i.1 : ℤ)
            · simp [hev, hR, Set.indicator_of_mem (show gridPt s (n_seq (φ k)) (i.1 : ℤ) ∈ Set.Ioi R from hR)]
            · simp [hev, hR, Set.indicator_of_notMem (show gridPt s (n_seq (φ k)) (i.1 : ℤ) ∉ Set.Ioi R from hR)]
          · simp [hev]
        have hint_sum2 : ∫ τ in Set.Ioi R, Real.exp (u * τ) ∂(ν₂ (φ k)) =
            ∑ i : Fin (n_seq (φ k) + 1),
              if Even i.1 ∧ R < gridPt s (n_seq (φ k)) (i.1 : ℤ) then
                max (-evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) (i.1 : ℤ)) 0 *
                  Real.exp (u * gridPt s (n_seq (φ k)) (i.1 : ℤ))
              else 0 := by
          change ∫ τ, Real.exp (u * τ) ∂((∑ i : Fin (n_seq (φ k) + 1),
            if Even i.1 then ENNReal.ofReal (max (-evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) (i.1 : ℤ)) 0) •
              Measure.dirac (gridPt s (n_seq (φ k)) (i.1 : ℤ)) else 0).restrict (Set.Ioi R)) = _
          rw [restrict_finset_sum_measure_aux, integral_finset_sum_measure_aux _ _ _ (fun i _ => by
            split_ifs
            · exact ((integrable_dirac (by simp)).smul_measure (by simp)).integrableOn
            · rw [Measure.restrict_zero]; exact integrable_zero_measure)]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hev : Even i.1
          · rw [if_pos hev, Measure.restrict_smul, integral_smul_measure,
              ← integral_indicator measurableSet_Ioi, integral_dirac,
              ENNReal.toReal_ofReal (le_max_right _ _), smul_eq_mul]
            by_cases hR : R < gridPt s (n_seq (φ k)) (i.1 : ℤ)
            · simp [hev, hR, Set.indicator_of_mem (show gridPt s (n_seq (φ k)) (i.1 : ℤ) ∈ Set.Ioi R from hR)]
            · simp [hev, hR, Set.indicator_of_notMem (show gridPt s (n_seq (φ k)) (i.1 : ℤ) ∉ Set.Ioi R from hR)]
          · simp [hev]
        rw [hint_sum1, hint_sum2, ← Finset.sum_add_distrib]
        have hcomb : ∑ i : Fin (n_seq (φ k) + 1),
            ((if Even i.1 ∧ R < gridPt s (n_seq (φ k)) (i.1 : ℤ) then
                max (evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) (i.1 : ℤ)) 0 * Real.exp (u * gridPt s (n_seq (φ k)) (i.1 : ℤ)) else 0) +
             (if Even i.1 ∧ R < gridPt s (n_seq (φ k)) (i.1 : ℤ) then
                max (-evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) (i.1 : ℤ)) 0 * Real.exp (u * gridPt s (n_seq (φ k)) (i.1 : ℤ)) else 0)) =
            ∑ i : Fin (n_seq (φ k) + 1),
              if Even i.1 ∧ R < gridPt s (n_seq (φ k)) (i.1 : ℤ) then
                |evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) (i.1 : ℤ)| * Real.exp (u * gridPt s (n_seq (φ k)) (i.1 : ℤ)) else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs with h
          · rw [← add_mul]
            congr 1
            have : ∀ x : ℝ, max x 0 + max (-x) 0 = |x| := fun x => by
              rcases le_total x 0 with hx | hx
              · rw [max_eq_right hx, max_eq_left (by linarith), abs_of_nonpos hx]; ring
              · rw [max_eq_left hx, max_eq_right (by linarith), abs_of_nonneg hx]; ring
            exact this _
          · simp
        rw [hcomb]
        have hgt := grid_tail_exp_sum_le hs0 hs1 hn1 hC1_2u.le hu.le (by linarith : u < 2 * u)
          (fun i hi => (hbd2u (n_seq (φ k)) hnk (b_seq (φ k)) (hb_seq (φ k)) (hdual_seq (φ k)) (i.1 : ℤ)
            (by obtain ⟨m, hm⟩ := hi; exact ⟨m, by omega⟩)).1) R
        have hsub : 2 * u - u = u := by ring
        rw [hsub] at hgt
        have hn_rpow_le : (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by norm_num)
        exact hgt.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC1_2u.le) (Real.exp_pos _).le)
      -- Also `∫_{Ioi R} exp(u τ) dμ₁ + ∫_{Ioi R} exp(u τ) dμ₂ → 0` as `R → ∞` (by DCT from `h_exp1, h_exp2`)!
      have htail_mu : Tendsto (fun R : ℝ => (∫ τ in Set.Ioi R, Real.exp (u * τ) ∂μ₁) +
          (∫ τ in Set.Ioi R, Real.exp (u * τ) ∂μ₂)) atTop (nhds 0) := by
        have h1 : Tendsto (fun R : ℝ => ∫ τ in Set.Ioi R, Real.exp (u * τ) ∂μ₁) atTop (nhds 0) := by
          have h := tendsto_integral_filter_of_dominated_convergence (μ := μ₁)
            (F := fun R τ => Set.indicator (Set.Ioi R) (fun τ => Real.exp (u * τ)) τ)
            (f := fun _ => (0 : ℝ)) (bound := fun τ => Real.exp (u * τ))
            (Filter.Eventually.of_forall fun R => ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.indicator measurableSet_Ioi))
            (Filter.Eventually.of_forall fun R => Filter.Eventually.of_forall fun τ => by
              rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _)]
              exact Set.indicator_le_self' (fun _ _ => (Real.exp_pos _).le) τ)
            (h_exp1 u hu)
            (Filter.Eventually.of_forall fun τ => tendsto_const_nhds.congr' (by
              filter_upwards [eventually_ge_atTop τ] with R hR
              simp [Set.indicator_of_notMem (show τ ∉ Set.Ioi R by simp [not_lt.mpr hR])]))
          simpa [integral_indicator measurableSet_Ioi] using h
        have h2 : Tendsto (fun R : ℝ => ∫ τ in Set.Ioi R, Real.exp (u * τ) ∂μ₂) atTop (nhds 0) := by
          have h := tendsto_integral_filter_of_dominated_convergence (μ := μ₂)
            (F := fun R τ => Set.indicator (Set.Ioi R) (fun τ => Real.exp (u * τ)) τ)
            (f := fun _ => (0 : ℝ)) (bound := fun τ => Real.exp (u * τ))
            (Filter.Eventually.of_forall fun R => ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.indicator measurableSet_Ioi))
            (Filter.Eventually.of_forall fun R => Filter.Eventually.of_forall fun τ => by
              rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _)]
              exact Set.indicator_le_self' (fun _ _ => (Real.exp_pos _).le) τ)
            (h_exp2 u hu)
            (Filter.Eventually.of_forall fun τ => tendsto_const_nhds.congr' (by
              filter_upwards [eventually_ge_atTop τ] with R hR
              simp [Set.indicator_of_notMem (show τ ∉ Set.Ioi R by simp [not_lt.mpr hR])]))
          simpa [integral_indicator measurableSet_Ioi] using h
        simpa using h1.add h2
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨R1, hR1⟩ := Metric.tendsto_atTop.mp htail_mu (ε / 8) (by positivity)
      let R0 : ℝ := max (max R1 1) (max (Real.log (8 * (C_tail_nu + 1) / ε) / u + 1) (Real.log (16 / ε) / u + 1))
      obtain ⟨b, hb_ioo, hb1, hb2⟩ := exists_joint_cont_btwn G₁.mono G₂.mono (show R0 < R0 + 1 by linarith)
      obtain ⟨a, ha_ioo, ha1, ha2⟩ := exists_joint_cont_btwn G₁.mono G₂.mono (show -R0 - 1 < -R0 by linarith)
      have hR0_ge1 : 1 ≤ R0 := (le_max_right _ _).trans (le_max_left _ _)
      have hab : a < b := by linarith [ha_ioo.2, hb_ioo.1]
      have h_cexp_cont : Continuous (fun τ : ℝ => Complex.exp (w * (τ : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      have hlim_Ioc1 := tendsto_setIntegral_Ioc_of_cdf (fun k => hν₁_le1 (φ k)) hμ₁_le1 G₁.mono G₂.mono
        (fun c d hcd hc1 _ hd1 _ => hIoc₁_conv c d hcd hc1 hd1) hab ha1 ha2 hb1 hb2 h_cexp_cont
      have hlim_Ioc2 := tendsto_setIntegral_Ioc_of_cdf (fun k => hν₂_le1 (φ k)) hμ₂_le1 G₁.mono G₂.mono
        (fun c d hcd _ hc2 _ hd2 => hIoc₂_conv c d hcd hc2 hd2) hab ha1 ha2 hb1 hb2 h_cexp_cont
      obtain ⟨K_mid, hK_mid⟩ := Metric.tendsto_atTop.mp (hlim_Ioc1.sub hlim_Ioc2) (ε / 4) (by positivity)
      refine ⟨max K_mid K2u, fun k hk => ?_⟩
      have hk_mid : K_mid ≤ k := le_trans (le_max_left _ _) hk
      have hk_2u : K2u ≤ k := le_trans (le_max_right _ _) hk
      -- Split each integral over `ℝ` into `Iic a ∪ Ioc a b ∪ Ioi b`:
      have hsplit_all : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ],
          Integrable (fun τ : ℝ => Real.exp (u * τ)) ρ →
          (∫ τ : ℝ, Complex.exp (w * (τ : ℂ)) ∂ρ) - (∫ τ in Set.Ioc a b, Complex.exp (w * (τ : ℂ)) ∂ρ) =
            (∫ τ in Set.Iic a, Complex.exp (w * (τ : ℂ)) ∂ρ) + (∫ τ in Set.Ioi b, Complex.exp (w * (τ : ℂ)) ∂ρ) := by
        intro ρ _ hint_r
        have hint_c : Integrable (fun τ : ℝ => Complex.exp (w * (τ : ℂ))) ρ :=
          hint_r.mono' h_cexp_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun τ => by
            rw [Complex.norm_exp]; simp [u])
        have h1 : (Set.univ : Set ℝ) = Set.Iic a ∪ Set.Ioi a := (Set.Iic_union_Ioi (a := a)).symm
        have h2 : Set.Ioi a = Set.Ioc a b ∪ Set.Ioi b := (Set.Ioc_union_Ioi_eq_Ioi hab.le).symm
        rw [← setIntegral_univ, h1, setIntegral_union (Set.Iic_disjoint_Ioi (le_refl _)) measurableSet_Ioi hint_c.integrableOn hint_c.integrableOn,
          h2, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_c.integrableOn hint_c.integrableOn]
        ring
      have hint_nu1 : Integrable (fun τ : ℝ => Real.exp (u * τ)) (ν₁ (φ k)) := by
        unfold ν₁ posGridMeasure
        exact integrable_finset_sum_measure_aux _ _ _ fun i _ => by
          split_ifs
          · exact Integrable.smul_measure (integrable_dirac (by simp)) (by simp)
          · exact integrable_zero_measure
      have hint_nu2 : Integrable (fun τ : ℝ => Real.exp (u * τ)) (ν₂ (φ k)) := by
        unfold ν₂ negGridMeasure
        exact integrable_finset_sum_measure_aux _ _ _ fun i _ => by
          split_ifs
          · exact Integrable.smul_measure (integrable_dirac (by simp)) (by simp)
          · exact integrable_zero_measure
      have hIic_bd : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ], (ρ Set.univ).toReal ≤ 1 →
          ‖∫ τ in Set.Iic a, Complex.exp (w * (τ : ℂ)) ∂ρ‖ ≤ Real.exp (u * a) := by
        intro ρ _ hρ1
        calc ‖∫ τ in Set.Iic a, Complex.exp (w * (τ : ℂ)) ∂ρ‖
            ≤ ∫ τ in Set.Iic a, ‖Complex.exp (w * (τ : ℂ))‖ ∂ρ := norm_integral_le_integral_norm _
          _ ≤ ∫ _τ in Set.Iic a, Real.exp (u * a) ∂ρ := by
              refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_ne_top _ _)) measurableSet_Iic fun τ hτ => ?_
              · refine (integrableOn_const (hs := measure_ne_top ρ (Set.Iic a)) (C := Real.exp (u * a))).mono'
                  h_cexp_cont.norm.aestronglyMeasurable ?_
                filter_upwards [ae_restrict_mem measurableSet_Iic] with τ hτ
                rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Complex.norm_exp]
                have : (w * (τ : ℂ)).re = u * τ := by simp [u]
                rw [this]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ hu.le)
              · rw [Complex.norm_exp]
                have : (w * (τ : ℂ)).re = u * τ := by simp [u]
                rw [this]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ hu.le)
          _ = (ρ (Set.Iic a)).toReal * Real.exp (u * a) := by rw [setIntegral_const, Measure.real_def, smul_eq_mul]
          _ ≤ 1 * Real.exp (u * a) := mul_le_mul_of_nonneg_right
              ((ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))).trans hρ1) (Real.exp_pos _).le
          _ = Real.exp (u * a) := one_mul _
      have hIoi_bd : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ],
          ‖∫ τ in Set.Ioi b, Complex.exp (w * (τ : ℂ)) ∂ρ‖ ≤ ∫ τ in Set.Ioi b, Real.exp (u * τ) ∂ρ := by
        intro ρ _
        calc ‖∫ τ in Set.Ioi b, Complex.exp (w * (τ : ℂ)) ∂ρ‖
            ≤ ∫ τ in Set.Ioi b, ‖Complex.exp (w * (τ : ℂ))‖ ∂ρ := norm_integral_le_integral_norm _
          _ = ∫ τ in Set.Ioi b, Real.exp (u * τ) ∂ρ := by
              refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
              rw [Complex.norm_exp]; simp [u]
      have hexp_a : Real.exp (u * a) < ε / 16 := by
        have ha_lt : -a > Real.log (16 / ε) / u := by
          have : Real.log (16 / ε) / u + 1 ≤ R0 := (le_max_right _ _).trans (le_max_right _ _)
          linarith [ha_ioo.2]
        have h1 : Real.log (16 / ε) < u * (-a) := (div_lt_iff₀ hu).mp ha_lt |>.trans_eq (mul_comm _ _)
        have h2 : 16 / ε < Real.exp (u * (-a)) := (Real.log_lt_iff_lt_exp (by positivity)).mp h1
        have h3 : Real.exp (u * a) = (Real.exp (u * (-a)))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
        rw [h3, inv_lt_comm₀ (Real.exp_pos _) (by positivity)]
        calc (ε / 16)⁻¹ = 16 / ε := by field_simp [hε.ne']
          _ < Real.exp (u * (-a)) := h2
      have htail_nu_lt : C_tail_nu * Real.exp (-u * b) < ε / 8 := by
        have hb_gt : Real.log (8 * (C_tail_nu + 1) / ε) / u < b := by
          have : Real.log (8 * (C_tail_nu + 1) / ε) / u + 1 ≤ R0 := (le_max_left _ _).trans (le_max_right _ _)
          linarith [hb_ioo.1]
        have h1 : Real.log (8 * (C_tail_nu + 1) / ε) < u * b := (div_lt_iff₀ hu).mp hb_gt |>.trans_eq (mul_comm _ _)
        have h2 : 8 * (C_tail_nu + 1) / ε < Real.exp (u * b) := (Real.log_lt_iff_lt_exp (by positivity)).mp h1
        rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos (u * b))]
        have h3 := (div_lt_iff₀ hε).mp h2
        have : C_tail_nu < C_tail_nu + 1 := by linarith
        nlinarith [Real.exp_pos (u * b)]
      have htail_mu_lt : (∫ τ in Set.Ioi b, Real.exp (u * τ) ∂μ₁) + (∫ τ in Set.Ioi b, Real.exp (u * τ) ∂μ₂) < ε / 8 := by
        have hb_ge : R1 ≤ b := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hb_ioo.1.le
        have h := hR1 b hb_ge
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ => (Real.exp_pos _).le)
          (setIntegral_nonneg measurableSet_Ioi fun _ _ => (Real.exp_pos _).le))] at h
        exact h
      rw [dist_eq_norm]
      have hmid := hK_mid k hk_mid
      rw [dist_eq_norm] at hmid
      have hdecomp : Fk k - ((∫ τ : ℝ, Complex.exp (w * (τ : ℂ)) ∂μ₁) - ∫ τ : ℝ, Complex.exp (w * (τ : ℂ)) ∂μ₂) =
          (((∫ τ in Set.Ioc a b, Complex.exp (w * (τ : ℂ)) ∂(ν₁ (φ k))) - ∫ τ in Set.Ioc a b, Complex.exp (w * (τ : ℂ)) ∂(ν₂ (φ k))) -
            ((∫ τ in Set.Ioc a b, Complex.exp (w * (τ : ℂ)) ∂μ₁) - ∫ τ in Set.Ioc a b, Complex.exp (w * (τ : ℂ)) ∂μ₂)) +
          (((∫ τ in Set.Iic a, Complex.exp (w * (τ : ℂ)) ∂(ν₁ (φ k))) + ∫ τ in Set.Ioi b, Complex.exp (w * (τ : ℂ)) ∂(ν₁ (φ k))) -
            ((∫ τ in Set.Iic a, Complex.exp (w * (τ : ℂ)) ∂(ν₂ (φ k))) + ∫ τ in Set.Ioi b, Complex.exp (w * (τ : ℂ)) ∂(ν₂ (φ k)))) -
          (((∫ τ in Set.Iic a, Complex.exp (w * (τ : ℂ)) ∂μ₁) + ∫ τ in Set.Ioi b, Complex.exp (w * (τ : ℂ)) ∂μ₁) -
            ((∫ τ in Set.Iic a, Complex.exp (w * (τ : ℂ)) ∂μ₂) + ∫ τ in Set.Ioi b, Complex.exp (w * (τ : ℂ)) ∂μ₂)) := by
        dsimp only [Fk]
        linear_combination hsplit_all (ν₁ (φ k)) hint_nu1 - hsplit_all (ν₂ (φ k)) hint_nu2 -
          hsplit_all μ₁ (h_exp1 u hu) + hsplit_all μ₂ (h_exp2 u hu)
      rw [hdecomp]
      have hnu_err : ‖((∫ τ in Set.Iic a, Complex.exp (w * (τ : ℂ)) ∂(ν₁ (φ k))) + ∫ τ in Set.Ioi b, Complex.exp (w * (τ : ℂ)) ∂(ν₁ (φ k))) -
          ((∫ τ in Set.Iic a, Complex.exp (w * (τ : ℂ)) ∂(ν₂ (φ k))) + ∫ τ in Set.Ioi b, Complex.exp (w * (τ : ℂ)) ∂(ν₂ (φ k)))‖ ≤
          2 * Real.exp (u * a) + C_tail_nu * Real.exp (-u * b) := by
        have t1 := norm_sub_le ((∫ τ in Set.Iic a, Complex.exp (w * (τ : ℂ)) ∂(ν₁ (φ k))) + ∫ τ in Set.Ioi b, Complex.exp (w * (τ : ℂ)) ∂(ν₁ (φ k)))
          ((∫ τ in Set.Iic a, Complex.exp (w * (τ : ℂ)) ∂(ν₂ (φ k))) + ∫ τ in Set.Ioi b, Complex.exp (w * (τ : ℂ)) ∂(ν₂ (φ k)))
        have t2 := norm_add_le (∫ τ in Set.Iic a, Complex.exp (w * (τ : ℂ)) ∂(ν₁ (φ k))) (∫ τ in Set.Ioi b, Complex.exp (w * (τ : ℂ)) ∂(ν₁ (φ k)))
        have t3 := norm_add_le (∫ τ in Set.Iic a, Complex.exp (w * (τ : ℂ)) ∂(ν₂ (φ k))) (∫ τ in Set.Ioi b, Complex.exp (w * (τ : ℂ)) ∂(ν₂ (φ k)))
        linarith [hIic_bd (ν₁ (φ k)) (hν₁_le1 (φ k)), hIic_bd (ν₂ (φ k)) (hν₂_le1 (φ k)),
          hIoi_bd (ν₁ (φ k)), hIoi_bd (ν₂ (φ k)), htail_nu_exp k hk_2u b]
      have hmu_err : ‖((∫ τ in Set.Iic a, Complex.exp (w * (τ : ℂ)) ∂μ₁) + ∫ τ in Set.Ioi b, Complex.exp (w * (τ : ℂ)) ∂μ₁) -
          ((∫ τ in Set.Iic a, Complex.exp (w * (τ : ℂ)) ∂μ₂) + ∫ τ in Set.Ioi b, Complex.exp (w * (τ : ℂ)) ∂μ₂)‖ ≤
          2 * Real.exp (u * a) + ((∫ τ in Set.Ioi b, Real.exp (u * τ) ∂μ₁) + ∫ τ in Set.Ioi b, Real.exp (u * τ) ∂μ₂) := by
        have t1 := norm_sub_le ((∫ τ in Set.Iic a, Complex.exp (w * (τ : ℂ)) ∂μ₁) + ∫ τ in Set.Ioi b, Complex.exp (w * (τ : ℂ)) ∂μ₁)
          ((∫ τ in Set.Iic a, Complex.exp (w * (τ : ℂ)) ∂μ₂) + ∫ τ in Set.Ioi b, Complex.exp (w * (τ : ℂ)) ∂μ₂)
        have t2 := norm_add_le (∫ τ in Set.Iic a, Complex.exp (w * (τ : ℂ)) ∂μ₁) (∫ τ in Set.Ioi b, Complex.exp (w * (τ : ℂ)) ∂μ₁)
        have t3 := norm_add_le (∫ τ in Set.Iic a, Complex.exp (w * (τ : ℂ)) ∂μ₂) (∫ τ in Set.Ioi b, Complex.exp (w * (τ : ℂ)) ∂μ₂)
        linarith [hIic_bd μ₁ hμ₁_le1, hIic_bd μ₂ hμ₂_le1, hIoi_bd μ₁, hIoi_bd μ₂]
      have t_all := norm_sub_le
        ((((∫ τ in Set.Ioc a b, Complex.exp (w * (τ : ℂ)) ∂(ν₁ (φ k))) - ∫ τ in Set.Ioc a b, Complex.exp (w * (τ : ℂ)) ∂(ν₂ (φ k))) -
          ((∫ τ in Set.Ioc a b, Complex.exp (w * (τ : ℂ)) ∂μ₁) - ∫ τ in Set.Ioc a b, Complex.exp (w * (τ : ℂ)) ∂μ₂)) +
          (((∫ τ in Set.Iic a, Complex.exp (w * (τ : ℂ)) ∂(ν₁ (φ k))) + ∫ τ in Set.Ioi b, Complex.exp (w * (τ : ℂ)) ∂(ν₁ (φ k))) -
            ((∫ τ in Set.Iic a, Complex.exp (w * (τ : ℂ)) ∂(ν₂ (φ k))) + ∫ τ in Set.Ioi b, Complex.exp (w * (τ : ℂ)) ∂(ν₂ (φ k)))))
        (((∫ τ in Set.Iic a, Complex.exp (w * (τ : ℂ)) ∂μ₁) + ∫ τ in Set.Ioi b, Complex.exp (w * (τ : ℂ)) ∂μ₁) -
          ((∫ τ in Set.Iic a, Complex.exp (w * (τ : ℂ)) ∂μ₂) + ∫ τ in Set.Ioi b, Complex.exp (w * (τ : ℂ)) ∂μ₂))
      have t_add := norm_add_le
        (((∫ τ in Set.Ioc a b, Complex.exp (w * (τ : ℂ)) ∂(ν₁ (φ k))) - ∫ τ in Set.Ioc a b, Complex.exp (w * (τ : ℂ)) ∂(ν₂ (φ k))) -
          ((∫ τ in Set.Ioc a b, Complex.exp (w * (τ : ℂ)) ∂μ₁) - ∫ τ in Set.Ioc a b, Complex.exp (w * (τ : ℂ)) ∂μ₂))
        (((∫ τ in Set.Iic a, Complex.exp (w * (τ : ℂ)) ∂(ν₁ (φ k))) + ∫ τ in Set.Ioi b, Complex.exp (w * (τ : ℂ)) ∂(ν₁ (φ k))) -
          ((∫ τ in Set.Iic a, Complex.exp (w * (τ : ℂ)) ∂(ν₂ (φ k))) + ∫ τ in Set.Ioi b, Complex.exp (w * (τ : ℂ)) ∂(ν₂ (φ k))))
      linarith
    exact le_of_tendsto_of_tendsto hFk_tend.norm (Real.continuous_exp.tendsto _ |>.comp hV_lim) hFk_bound
  -- APPLY THEOREM 1 PART I (`airy_sign_uncertainty_converse`): forces `μ₁ = μ₂`!!
  have hμ_eq : μ₁ = μ₂ :=
    airy_sign_uncertainty_converse μ₁ μ₂ h_neg h_tot h_exp1 h_exp2 zero_le_one hh_tilde_lt h_bound
  -- NOW DERIVE CONTRADICTION FROM `μ₁ = μ₂` VIA THE FINITE PARTITION ARGUMENT!
  -- Choose `ρ > 0` small and `R > 1` large so that `(ν₁ (φ k) (Ioc ρ R)).toReal ≥ 1/4` for all large `k`:
  let ρ0 : ℝ := min (1 / 2) (airyScale s / (4 * C1_1))
  have hρ0_pos : 0 < ρ0 := lt_min (by norm_num) (by positivity)
  let R0 : ℝ := max 2 (Real.log (16 * K_tail1) + 1)
  obtain ⟨ρ, hρ_ioo, hρ1, hρ2⟩ := exists_joint_cont_btwn G₁.mono G₂.mono (show ρ0 / 2 < ρ0 by linarith)
  obtain ⟨R, hR_ioo, hR1, hR2⟩ := exists_joint_cont_btwn G₁.mono G₂.mono (show R0 < R0 + 1 by linarith)
  have hρ_pos : 0 < ρ := lt_trans (by positivity) hρ_ioo.1
  have hρR : ρ < R := by
    have : ρ0 ≤ 1 / 2 := min_le_left _ _
    have : 2 ≤ R0 := le_max_left _ _
    linarith [hρ_ioo.2, hR_ioo.1]
  -- Partition `(ρ, R]` into `M` subintervals `(p j, p (j+1)]` of length `< h_max` so `∑ (len)^2 * C2_1 / (16 α^2) < 1 / 16`!
  let h_max : ℝ := min 1 ((airyScale s) ^ 2 / (2 * (R - ρ) * C2_1 + 1))
  have hh_max_pos : 0 < h_max := lt_min zero_lt_one (by positivity)
  let M : ℕ := Nat.ceil ((R - ρ) / (h_max / 2)) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  let h_step : ℝ := (R - ρ) / (M : ℝ)
  have hh_step_pos : 0 < h_step := div_pos (by linarith) (Nat.cast_pos.mpr hM_pos)
  have hh_step_lt : h_step < h_max / 2 := by
    dsimp only [h_step]
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)]
    have h1 : (R - ρ) / (h_max / 2) < (M : ℝ) := by
      dsimp only [M]; push_cast; linarith [Nat.le_ceil ((R - ρ) / (h_max / 2))]
    linarith [(div_lt_iff₀ (by positivity : 0 < h_max / 2)).mp h1]
  have hex_p : ∀ j : Fin (M + 1), ∃ x : ℝ,
      (j.1 = 0 → x = ρ) ∧ (j.1 = M → x = R) ∧
      (0 < j.1 → j.1 < M → x ∈ Set.Ioo (ρ + ((j.1 : ℝ) - 1 / 4) * h_step) (ρ + ((j.1 : ℝ) + 1 / 4) * h_step)) ∧
      ContinuousAt G₁ x ∧ ContinuousAt G₂ x := by
    intro j
    by_cases h0 : j.1 = 0
    · exact ⟨ρ, fun _ => rfl, fun hM => by omega, fun hlt => by omega, hρ1, hρ2⟩
    · by_cases hM : j.1 = M
      · exact ⟨R, fun h0' => by omega, fun _ => rfl, fun _ hlt => by omega, hR1, hR2⟩
      · obtain ⟨x, hx, h1, h2⟩ := exists_joint_cont_btwn G₁.mono G₂.mono
          (show ρ + ((j.1 : ℝ) - 1 / 4) * h_step < ρ + ((j.1 : ℝ) + 1 / 4) * h_step by nlinarith)
        exact ⟨x, fun h0' => absurd h0' h0, fun hM' => absurd hM' hM, fun _ _ => hx, h1, h2⟩
  choose p hp0 hpM hpmid hp1 hp2 using hex_p
  have hp_lt : ∀ j : Fin M, p j.castSucc < p j.succ := by
    intro j
    have hjlt := j.isLt
    have hcs : j.castSucc.1 = j.1 := rfl
    have hsc : j.succ.1 = j.1 + 1 := rfl
    have hM_eq : ρ + (M : ℝ) * h_step = R := by
      dsimp only [h_step]; field_simp [(Nat.cast_pos.mpr hM_pos).ne']; ring
    by_cases h0 : j.1 = 0
    · rw [hp0 j.castSucc h0]
      by_cases h1 : j.1 + 1 = M
      · rw [hpM j.succ h1]; exact hρR
      · have hm := hpmid j.succ (by omega) (by omega)
        have : (j.succ.1 : ℝ) = 1 := by simp [h0]
        rw [this] at hm; nlinarith [hm.1]
    · by_cases h1 : j.1 + 1 = M
      · rw [hpM j.succ h1]
        have hm := hpmid j.castSucc (by omega) (by omega)
        have hj_le : (j.castSucc.1 : ℝ) + 1 = (M : ℝ) := by exact_mod_cast h1
        nlinarith [hm.2]
      · have hm1 := hpmid j.castSucc (by omega) (by omega)
        have hm2 := hpmid j.succ (by omega) (by omega)
        have hsucc : (j.succ.1 : ℝ) = (j.castSucc.1 : ℝ) + 1 := by simp
        rw [hsucc] at hm2; nlinarith [hm1.2, hm2.1]
  have hp_diff : ∀ j : Fin M, p j.succ - p j.castSucc < h_max := by
    intro j
    have hjlt := j.isLt
    have hcs : j.castSucc.1 = j.1 := rfl
    have hsc : j.succ.1 = j.1 + 1 := rfl
    have hM_eq : ρ + (M : ℝ) * h_step = R := by
      dsimp only [h_step]; field_simp [(Nat.cast_pos.mpr hM_pos).ne']; ring
    by_cases h0 : j.1 = 0
    · rw [hp0 j.castSucc h0]
      by_cases h1 : j.1 + 1 = M
      · rw [hpM j.succ h1]
        have hM1 : (M : ℝ) = 1 := by exact_mod_cast (show M = 1 by omega)
        nlinarith
      · have hm := hpmid j.succ (by omega) (by omega)
        have : (j.succ.1 : ℝ) = 1 := by simp [h0]
        rw [this] at hm; nlinarith [hm.2]
    · by_cases h1 : j.1 + 1 = M
      · rw [hpM j.succ h1]
        have hm := hpmid j.castSucc (by omega) (by omega)
        have hj_le : (j.castSucc.1 : ℝ) + 1 = (M : ℝ) := by exact_mod_cast h1
        nlinarith [hm.1]
      · have hm1 := hpmid j.castSucc (by omega) (by omega)
        have hm2 := hpmid j.succ (by omega) (by omega)
        have hsucc : (j.succ.1 : ℝ) = (j.castSucc.1 : ℝ) + 1 := by simp
        rw [hsucc] at hm2; nlinarith [hm1.1, hm2.2]
  have hp_pos : ∀ j : Fin (M + 1), 0 < p j := by
    intro j
    by_cases h0 : j.1 = 0
    · rw [hp0 j h0]; exact hρ_pos
    · by_cases hM : j.1 = M
      · rw [hpM j hM]; linarith
      · have hm := hpmid j (by omega) (by omega)
        have hj1 : (1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast (show 1 ≤ j.1 by omega)
        nlinarith [hm.1]
  -- Since `μ₁ = μ₂`, on EVERY subinterval `I_j = Ioc (p j) (p (j+1))`, `(ν₁ (φ k) I_j - ν₂ (φ k) I_j) → 0`!
  have hsub_zero : ∀ j : Fin M,
      Tendsto (fun k => |(ν₁ (φ k) (Set.Ioc (p j.castSucc) (p j.succ))).toReal -
        (ν₂ (φ k) (Set.Ioc (p j.castSucc) (p j.succ))).toReal|) atTop (nhds 0) := by
    intro j
    have h1 := hIoc₁_conv (p j.castSucc) (p j.succ) (hp_lt j).le (hp1 j.castSucc) (hp1 j.succ)
    have h2 := hIoc₂_conv (p j.castSucc) (p j.succ) (hp_lt j).le (hp2 j.castSucc) (hp2 j.succ)
    have hdiff := (h1.sub h2).abs
    rw [hμ_eq, sub_self, abs_zero] at hdiff
    exact hdiff
  -- On each subinterval `I_j`, bound `ν₁(I_j)` by `|(ν₁ - ν₂)(I_j)| + ((len_j / Δ_n + 1)^2) * C2_1 * n^{-2/3}`!
  obtain ⟨K1, hK1⟩ := Filter.eventually_atTop.mp ((tendsto_atTop.mp hn_tend) (N1 : ℝ))
  have hsub_bound : ∀ k, K1 ≤ k → ∀ j : Fin M,
      (ν₁ (φ k) (Set.Ioc (p j.castSucc) (p j.succ))).toReal ≤
        |(ν₁ (φ k) (Set.Ioc (p j.castSucc) (p j.succ))).toReal -
          (ν₂ (φ k) (Set.Ioc (p j.castSucc) (p j.succ))).toReal| +
        ((p j.succ - p j.castSucc) / gridStep s (n_seq (φ k)) + 1) ^ 2 * C2_1 * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ)) := by
    intro k hk j
    have hnk : N1 ≤ n_seq (φ k) := by exact_mod_cast hK1 k hk
    have hn1 : 1 ≤ n_seq (φ k) := le_trans hN1_ge hnk
    let Ij := Set.Ioc (p j.castSucc) (p j.succ)
    let Sj := Finset.univ.filter fun i : Fin (n_seq (φ k) + 1) =>
      Even i.1 ∧ p j.castSucc < gridPt s (n_seq (φ k)) (i.1 : ℤ) ∧ gridPt s (n_seq (φ k)) (i.1 : ℤ) ≤ p j.succ
    have hν₁_eq : (ν₁ (φ k) Ij).toReal = ∑ i ∈ Sj, max (evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) (i.1 : ℤ)) 0 := by
      rw [posGridMeasure_toReal_apply s _ _ measurableSet_Ioc, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h1 : Even i.1 <;> by_cases h2 : p j.castSucc < gridPt s (n_seq (φ k)) (i.1 : ℤ) ∧ gridPt s (n_seq (φ k)) (i.1 : ℤ) ≤ p j.succ <;>
        simp [h1, h2, Set.mem_Ioc]
    have hν₂_eq : (ν₂ (φ k) Ij).toReal = ∑ i ∈ Sj, max (-evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) (i.1 : ℤ)) 0 := by
      rw [negGridMeasure_toReal_apply s _ _ measurableSet_Ioc, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h1 : Even i.1 <;> by_cases h2 : p j.castSucc < gridPt s (n_seq (φ k)) (i.1 : ℤ) ∧ gridPt s (n_seq (φ k)) (i.1 : ℤ) ≤ p j.succ <;>
        simp [h1, h2, Set.mem_Ioc]
    by_cases hneg : ∃ i₀ ∈ Sj, evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) (i₀.1 : ℤ) < 0
    · -- Case C: some `c_{n, i₀} < 0` in `Sj`! Then for every `i ∈ Sj`, `max (c_{n, i}) 0 ≤ |c_{n, i} - c_{n, i₀}|`!
      obtain ⟨i₀, hi₀_mem, hi₀_neg⟩ := hneg
      have hcard_le : (Sj.card : ℝ) ≤ (p j.succ - p j.castSucc) / gridStep s (n_seq (φ k)) + 1 :=
        card_even_gridPt_Ioc_le hs0 hs1 hn1 (hp_lt j).le
      -- For any `i ∈ Sj`, `|c_{n, i} - c_{n, i₀}| ≤ (Sj.card) * C2_1 * n^{-2/3}` by telescoping along even steps!
      have htele : ∀ i ∈ Sj, max (evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) (i.1 : ℤ)) 0 ≤
          ((p j.succ - p j.castSucc) / gridStep s (n_seq (φ k)) + 1) * C2_1 * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ)) := by
        intro i hi_mem
        have hi_f := (Finset.mem_filter.mp hi_mem).2
        have hi₀_f := (Finset.mem_filter.mp hi₀_mem).2
        have hstep_bd : ∀ l : ℤ, Even l → 0 ≤ gridPt s (n_seq (φ k)) l →
            |evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) l - evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) (l + 2)| ≤
              C2_1 * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ)) := by
          intro l hl hgl
          have hb := (hbd1 (n_seq (φ k)) hnk (b_seq (φ k)) (hb_seq (φ k)) (hdual_seq (φ k)) l hl).2
          have hexp : Real.exp (-1 * gridPt s (n_seq (φ k)) l) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          have hpos_f : 0 ≤ C2_1 * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ)) :=
            mul_nonneg hC2_1.le (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega : 0 < n_seq (φ k))) _).le
          exact hb.trans (by nlinarith)
        -- Telescope between `min i.1 i₀.1` and `max i.1 i₀.1` in steps of `2`:
        obtain ⟨ki, hki⟩ := hi_f.1
        obtain ⟨k₀, hk₀⟩ := hi₀_f.1
        let a_min : ℕ := min ki k₀
        let a_max : ℕ := max ki k₀
        let d_steps : ℕ := a_max - a_min
        have htele_aux : ∀ m : ℕ, (∀ r < m, 0 ≤ gridPt s (n_seq (φ k)) ((2 * (a_min + r) : ℕ) : ℤ)) →
            |evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) ((2 * a_min : ℕ) : ℤ) -
              evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) ((2 * (a_min + m) : ℕ) : ℤ)| ≤
              (m : ℝ) * (C2_1 * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ))) := by
          intro m hm
          induction m with
          | zero => simp
          | succ m ih =>
            have h1 := ih fun r hr => hm r (Nat.lt_succ_of_lt hr)
            have h2 := hstep_bd ((2 * (a_min + m) : ℕ) : ℤ) ⟨(a_min + m : ℤ), by omega⟩ (hm m (Nat.lt_succ_self m))
            have hrew : ((2 * (a_min + m) : ℕ) : ℤ) + 2 = ((2 * (a_min + (m + 1)) : ℕ) : ℤ) := by omega
            rw [hrew] at h2
            have htri := abs_sub_le
              (evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) ((2 * a_min : ℕ) : ℤ))
              (evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) ((2 * (a_min + m) : ℕ) : ℤ))
              (evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) ((2 * (a_min + (m + 1)) : ℕ) : ℤ))
            have hmul_eq : (((m + 1 : ℕ) : ℝ)) * (C2_1 * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ))) =
                (m : ℝ) * (C2_1 * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ))) + C2_1 * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ)) := by
              push_cast; ring
            linarith
        have hpos_all : ∀ r < d_steps, 0 ≤ gridPt s (n_seq (φ k)) ((2 * (a_min + r) : ℕ) : ℤ) := by
          intro r hr
          have hle_max : (2 * (a_min + r) : ℕ) ≤ 2 * a_max := by omega
          have hgrid_ge : gridPt s (n_seq (φ k)) ((2 * a_max : ℕ) : ℤ) ≤
              gridPt s (n_seq (φ k)) ((2 * (a_min + r) : ℕ) : ℤ) := by
            unfold gridPt
            have hfac : 0 ≤ airyScale s * (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ)) := by
              have : (0 : ℝ) < (n_seq (φ k) : ℝ) := Nat.cast_pos.mpr (by omega)
              positivity
            apply mul_le_mul_of_nonneg_left _ hfac
            have : ((2 * (a_min + r) : ℕ) : ℝ) ≤ ((2 * a_max : ℕ) : ℝ) := by exact_mod_cast hle_max
            push_cast at this ⊢; linarith
          have hmax_pos : 0 < gridPt s (n_seq (φ k)) ((2 * a_max : ℕ) : ℤ) := by
            rcases le_total ki k₀ with hle | hle
            · have : 2 * a_max = i₀.1 := by dsimp only [a_max]; rw [max_eq_right hle]; omega
              rw [this]; exact lt_trans (hp_pos j.castSucc) hi₀_f.2.1
            · have : 2 * a_max = i.1 := by dsimp only [a_max]; rw [max_eq_left hle]; omega
              rw [this]; exact lt_trans (hp_pos j.castSucc) hi_f.2.1
          linarith
        have hdiff_c : |evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) (i.1 : ℤ) -
            evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) (i₀.1 : ℤ)| ≤
            (d_steps : ℝ) * (C2_1 * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ))) := by
          have h := htele_aux d_steps hpos_all
          have hsum_d : a_min + d_steps = a_max := Nat.add_sub_of_le (min_le_max (a := ki) (b := k₀))
          rw [hsum_d] at h
          rcases le_total ki k₀ with hle | hle
          · have h1 : 2 * a_min = i.1 := by dsimp only [a_min]; rw [min_eq_left hle]; omega
            have h2 : 2 * a_max = i₀.1 := by dsimp only [a_max]; rw [max_eq_right hle]; omega
            rwa [h1, h2] at h
          · have h1 : 2 * a_min = i₀.1 := by dsimp only [a_min]; rw [min_eq_right hle]; omega
            have h2 : 2 * a_max = i.1 := by dsimp only [a_max]; rw [max_eq_left hle]; omega
            rw [h1, h2, abs_sub_comm] at h; exact h
        have hd_le : (d_steps : ℝ) ≤ (p j.succ - p j.castSucc) / gridStep s (n_seq (φ k)) := by
          have hΔ_pos : 0 < gridStep s (n_seq (φ k)) := by
            unfold gridStep; have : (0 : ℝ) < (n_seq (φ k) : ℝ) := Nat.cast_pos.mpr (by omega); positivity
          rw [le_div_iff₀ hΔ_pos]
          have hpt : gridPt s (n_seq (φ k)) ((2 * a_min : ℕ) : ℤ) - gridPt s (n_seq (φ k)) ((2 * a_max : ℕ) : ℤ) =
              (d_steps : ℝ) * gridStep s (n_seq (φ k)) := by
            unfold gridPt gridStep
            have hsub : (d_steps : ℝ) = (a_max : ℝ) - (a_min : ℝ) := Nat.cast_sub (min_le_max (a := ki) (b := k₀))
            rw [hsub]; push_cast; ring
          rcases le_total ki k₀ with hle | hle
          · have h1 : 2 * a_min = i.1 := by dsimp only [a_min]; rw [min_eq_left hle]; omega
            have h2 : 2 * a_max = i₀.1 := by dsimp only [a_max]; rw [max_eq_right hle]; omega
            rw [h1, h2] at hpt; linarith [hi_f.2.2, hi₀_f.2.1]
          · have h1 : 2 * a_min = i₀.1 := by dsimp only [a_min]; rw [min_eq_right hle]; omega
            have h2 : 2 * a_max = i.1 := by dsimp only [a_max]; rw [max_eq_left hle]; omega
            rw [h1, h2] at hpt; linarith [hi₀_f.2.2, hi_f.2.1]
        have hmax_le : max (evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) (i.1 : ℤ)) 0 ≤
            |evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) (i.1 : ℤ) - evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) (i₀.1 : ℤ)| := by
          apply max_le _ (abs_nonneg _)
          have := le_abs_self (evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) (i.1 : ℤ) -
            evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) (i₀.1 : ℤ))
          linarith
        have hnn : 0 ≤ C2_1 * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ)) := by
          have : (0 : ℝ) < (n_seq (φ k) : ℝ) := Nat.cast_pos.mpr (by omega); positivity
        calc max (evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) (i.1 : ℤ)) 0
            ≤ (d_steps : ℝ) * (C2_1 * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ))) := hmax_le.trans hdiff_c
          _ ≤ ((p j.succ - p j.castSucc) / gridStep s (n_seq (φ k)) + 1) * C2_1 * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ)) := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) hnn
      calc (ν₁ (φ k) Ij).toReal
          = ∑ i ∈ Sj, max (evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) (i.1 : ℤ)) 0 := hν₁_eq
        _ ≤ ∑ _i ∈ Sj, ((p j.succ - p j.castSucc) / gridStep s (n_seq (φ k)) + 1) * C2_1 * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ)) :=
            Finset.sum_le_sum htele
        _ = (Sj.card : ℝ) * (((p j.succ - p j.castSucc) / gridStep s (n_seq (φ k)) + 1) * C2_1 * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((p j.succ - p j.castSucc) / gridStep s (n_seq (φ k)) + 1) *
              (((p j.succ - p j.castSucc) / gridStep s (n_seq (φ k)) + 1) * C2_1 * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_le (by
              have : (0 : ℝ) < (n_seq (φ k) : ℝ) := Nat.cast_pos.mpr (by omega)
              have : 0 < gridStep s (n_seq (φ k)) := by unfold gridStep; positivity
              have : 0 ≤ (p j.succ - p j.castSucc) / gridStep s (n_seq (φ k)) := div_nonneg (by linarith [hp_lt j]) this.le
              positivity)
        _ ≤ |(ν₁ (φ k) Ij).toReal - (ν₂ (φ k) Ij).toReal| +
              ((p j.succ - p j.castSucc) / gridStep s (n_seq (φ k)) + 1) ^ 2 * C2_1 * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ)) := by
            have := abs_nonneg ((ν₁ (φ k) Ij).toReal - (ν₂ (φ k) Ij).toReal)
            nlinarith
    · -- Case A/B: `c_{n, i} ≥ 0` for ALL `i ∈ Sj`! Then `ν₂(Ij) = 0`, so `ν₁(Ij) = |ν₁(Ij) - ν₂(Ij)|`!
      push Not at hneg
      have hν₂_zero : (ν₂ (φ k) Ij).toReal = 0 := by
        rw [hν₂_eq]
        exact Finset.sum_eq_zero fun i hi => max_eq_right (by linarith [hneg i hi])
      rw [hν₂_zero, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
      have : 0 ≤ ((p j.succ - p j.castSucc) / gridStep s (n_seq (φ k)) + 1) ^ 2 * C2_1 * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ)) := by
        have : (0 : ℝ) < (n_seq (φ k) : ℝ) := Nat.cast_pos.mpr (by omega); positivity
      linarith
  -- Sum `hsub_bound` over `j : Fin M` and compare with the lower bound `ν₁(Ioc ρ R) ≥ 1/4` as `k → ∞`!
  have hsum_Ioc : ∀ k, (ν₁ (φ k) (Set.Ioc ρ R)).toReal =
      ∑ j : Fin M, (ν₁ (φ k) (Set.Ioc (p j.castSucc) (p j.succ))).toReal := by
    intro k
    have haux : ∀ (m : ℕ) (hm : m ≤ M),
        (ν₁ (φ k) (Set.Ioc ρ (p ⟨m, Nat.lt_succ_of_le hm⟩))).toReal =
          ∑ j : Fin m, (ν₁ (φ k) (Set.Ioc (p ⟨j.1, by omega⟩) (p ⟨j.1 + 1, by omega⟩))).toReal := by
      intro m hm
      induction m with
      | zero => rw [hp0 ⟨0, Nat.lt_succ_of_le hm⟩ rfl, Set.Ioc_self, measure_empty, ENNReal.toReal_zero, Fin.sum_univ_zero]
      | succ m ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [← ih (by omega)]
        have hle1 : ρ ≤ p ⟨m, by omega⟩ := by
          by_cases h0 : m = 0
          · subst h0; rw [hp0 ⟨0, by omega⟩ rfl]
          · have hm' := hpmid ⟨m, by omega⟩ (show 0 < m by omega) (show m < M by omega)
            have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
            nlinarith [hm'.1]
        have hlt2 : p ⟨m, by omega⟩ < p ⟨m + 1, Nat.lt_succ_of_le hm⟩ := hp_lt ⟨m, by omega⟩
        have hunion : Set.Ioc ρ (p ⟨m + 1, Nat.lt_succ_of_le hm⟩) =
            Set.Ioc ρ (p ⟨m, by omega⟩) ∪ Set.Ioc (p ⟨m, by omega⟩) (p ⟨m + 1, Nat.lt_succ_of_le hm⟩) :=
          (Set.Ioc_union_Ioc_eq_Ioc hle1 hlt2.le).symm
        rw [hunion, measure_union (Set.Ioc_disjoint_Ioc_of_le (le_refl _)) measurableSet_Ioc,
          ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    have h := haux M (le_refl M)
    rwa [hpM ⟨M, Nat.lt_succ_self M⟩ rfl] at h
  -- Upper limit of `∑ j : Fin M, RHS(k, j)` as `k → ∞`:
  have hlim_rhs_sum : Tendsto (fun k =>
      ∑ j : Fin M, (|(ν₁ (φ k) (Set.Ioc (p j.castSucc) (p j.succ))).toReal -
          (ν₂ (φ k) (Set.Ioc (p j.castSucc) (p j.succ))).toReal| +
        ((p j.succ - p j.castSucc) / gridStep s (n_seq (φ k)) + 1) ^ 2 * C2_1 * (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ))))
      atTop (nhds (∑ j : Fin M, (p j.succ - p j.castSucc) ^ 2 * C2_1 / (16 * airyScale s ^ 2))) := by
    refine tendsto_finset_sum_aux Finset.univ fun j _ => ?_
    have h1 := hsub_zero j
    have h2 : Tendsto (fun k => ((p j.succ - p j.castSucc) / gridStep s (n_seq (φ k)) + 1) ^ 2 * C2_1 *
        (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ)))
        atTop (nhds ((p j.succ - p j.castSucc) ^ 2 * C2_1 / (16 * airyScale s ^ 2))) := by
      have heq : ∀ k, ((p j.succ - p j.castSucc) / gridStep s (n_seq (φ k)) + 1) ^ 2 * C2_1 *
          (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ)) =
          ((p j.succ - p j.castSucc) / (4 * airyScale s) + (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 * C2_1 := by
        intro k
        have hn_pos : (0 : ℝ) < (n_seq (φ k) : ℝ) := Nat.cast_pos.mpr (by have := hn_ge (φ k); omega)
        have hsq : ((n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 = (n_seq (φ k) : ℝ) ^ (-(2 / 3 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; norm_num
        unfold gridStep
        have hne : (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
        rw [← hsq]; field_simp [hne, hα.ne']
      simp_rw [heq]
      have h0 : Tendsto (fun k => (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ))) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hn_tend
      have hlim := (((tendsto_const_nhds (x := (p j.succ - p j.castSucc) / (4 * airyScale s))).add h0).pow 2).mul_const C2_1
      convert hlim using 1; field_simp [hα.ne']; ring
    simpa using h1.add h2
  have hsum_lt_16 : ∑ j : Fin M, (p j.succ - p j.castSucc) ^ 2 * C2_1 / (16 * airyScale s ^ 2) < 1 / 16 := by
    have hsum_len : ∑ j : Fin M, (p j.succ - p j.castSucc) = R - ρ := by
      have htele : ∀ (m : ℕ) (hm : m ≤ M),
          ∑ j : Fin m, (p ⟨j.1 + 1, by omega⟩ - p ⟨j.1, by omega⟩) = p ⟨m, Nat.lt_succ_of_le hm⟩ - ρ := by
        intro m hm
        induction m with
        | zero => rw [Fin.sum_univ_zero, hp0 ⟨0, Nat.lt_succ_of_le hm⟩ rfl, sub_self]
        | succ m ih =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ih (by omega)]; ring
      have h := htele M (le_refl M)
      rwa [hpM ⟨M, Nat.lt_succ_self M⟩ rfl] at h
    calc ∑ j : Fin M, (p j.succ - p j.castSucc) ^ 2 * C2_1 / (16 * airyScale s ^ 2)
        ≤ ∑ j : Fin M, ((p j.succ - p j.castSucc) * h_max) * C2_1 / (16 * airyScale s ^ 2) := by
          refine Finset.sum_le_sum fun j _ => ?_
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ hC2_1.le
          have hpos_d : 0 < p j.succ - p j.castSucc := sub_pos.mpr (hp_lt j)
          nlinarith [hp_diff j]
      _ = (∑ j : Fin M, (p j.succ - p j.castSucc)) * (h_max * C2_1 / (16 * airyScale s ^ 2)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = (R - ρ) * (h_max * C2_1 / (16 * airyScale s ^ 2)) := by rw [hsum_len]
      _ < 1 / 16 := by
          have hh_le : h_max ≤ (airyScale s) ^ 2 / (2 * (R - ρ) * C2_1 + 1) := min_le_right _ _
          have h1 : (R - ρ) * C2_1 * h_max ≤ (R - ρ) * C2_1 * ((airyScale s) ^ 2 / (2 * (R - ρ) * C2_1 + 1)) :=
            mul_le_mul_of_nonneg_left hh_le (by positivity)
          have h2 : (R - ρ) * C2_1 / (2 * (R - ρ) * C2_1 + 1) < 1 := by
            rw [div_lt_one (by positivity)]; nlinarith [show 0 < (R - ρ) * C2_1 by positivity]
          have h3 : (R - ρ) * (h_max * C2_1 / (16 * airyScale s ^ 2)) =
              ((R - ρ) * C2_1 * h_max) / (16 * airyScale s ^ 2) := by ring
          rw [h3, div_lt_div_iff₀ (by positivity) (by norm_num)]
          calc (R - ρ) * C2_1 * h_max * 16
              ≤ (R - ρ) * C2_1 * ((airyScale s) ^ 2 / (2 * (R - ρ) * C2_1 + 1)) * 16 := by linarith
            _ = ((R - ρ) * C2_1 / (2 * (R - ρ) * C2_1 + 1)) * (16 * airyScale s ^ 2) := by ring
            _ < 1 * (16 * airyScale s ^ 2) := mul_lt_mul_of_pos_right h2 (by positivity)
  -- On the other hand, `(ν₁ (φ k) (Ioc ρ R)).toReal ≥ 1/4` for all large `k`!
  have hlower_ev : ∀ᶠ k in atTop, (1 / 4 : ℝ) ≤ (ν₁ (φ k) (Set.Ioc ρ R)).toReal := by
    have h1 : ∀ᶠ k in atTop, 1 / ((φ k : ℝ) + 1) < 1 / 16 :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop).eventually (Iio_mem_nhds (by norm_num))
    have h2 : ∀ᶠ k in atTop, C1_1 * (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ)) < 1 / 16 := by
      have ht : Tendsto (fun k => C1_1 * (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ))) atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hn_tend)
      exact ht.eventually (Iio_mem_nhds (by norm_num))
    filter_upwards [eventually_ge_atTop K1, eventually_ge_atTop N_tail1, h1, h2] with k hk1 hk_tail hεk hnk_small
    have hnk : N1 ≤ n_seq (φ k) := by exact_mod_cast hK1 k hk1
    have hn1 : 1 ≤ n_seq (φ k) := le_trans hN1_ge hnk
    -- `ν₁(univ) > 1/2`:
    have hν₁_half : 1 / 2 < (ν₁ (φ k) Set.univ).toReal := by
      have htot := hν_sum (φ k)
      have hpos := evenNormCoeff_sum_pos (hb_seq (φ k))
      have hsub : (ν₁ (φ k) Set.univ).toReal - (ν₂ (φ k) Set.univ).toReal =
          ∑ i : Fin (n_seq (φ k) + 1), if Even i.1 then evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) (i.1 : ℤ) else 0 := by
        rw [posGridMeasure_toReal_apply s _ _ MeasurableSet.univ, negGridMeasure_toReal_apply s _ _ MeasurableSet.univ,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hev : Even i.1
        · simp only [hev, Set.mem_univ, ↓reduceIte]
          have : ∀ x : ℝ, max x 0 - max (-x) 0 = x := fun x => by
            rcases le_total x 0 with hx | hx
            · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
            · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
          exact this _
        · simp [hev]
      linarith
    have hsplit1 : (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 := (Set.Iic_union_Ioi (a := (0 : ℝ))).symm
    have hsplit2 : Set.Ioi (0 : ℝ) = Set.Ioc 0 ρ ∪ Set.Ioi ρ := (Set.Ioc_union_Ioi_eq_Ioi hρ_pos.le).symm
    have hsplit3 : Set.Ioi ρ = Set.Ioc ρ R ∪ Set.Ioi R := (Set.Ioc_union_Ioi_eq_Ioi hρR.le).symm
    have huniv : (ν₁ (φ k) Set.univ).toReal =
        (ν₁ (φ k) (Set.Iic 0)).toReal + (ν₁ (φ k) (Set.Ioc 0 ρ)).toReal +
        (ν₁ (φ k) (Set.Ioc ρ R)).toReal + (ν₁ (φ k) (Set.Ioi R)).toReal := by
      rw [hsplit1, measure_union (Set.Iic_disjoint_Ioi (le_refl _)) measurableSet_Ioi,
        hsplit2, measure_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi,
        hsplit3, measure_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi,
        ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩⟩),
        ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩),
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]; ring
    have hIic0_lt : (ν₁ (φ k) (Set.Iic 0)).toReal < 1 / 16 := (hleak_Iic k).trans hεk
    have hIoc0ρ_le : (ν₁ (φ k) (Set.Ioc 0 ρ)).toReal < 1 / 8 := by
      let Sρ := Finset.univ.filter fun i : Fin (n_seq (φ k) + 1) =>
        Even i.1 ∧ 0 < gridPt s (n_seq (φ k)) (i.1 : ℤ) ∧ gridPt s (n_seq (φ k)) (i.1 : ℤ) ≤ ρ
      have hsum_eq : (ν₁ (φ k) (Set.Ioc 0 ρ)).toReal =
          ∑ i ∈ Sρ, max (evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) (i.1 : ℤ)) 0 := by
        rw [posGridMeasure_toReal_apply s _ _ measurableSet_Ioc, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h1' : Even i.1 <;> by_cases h2' : 0 < gridPt s (n_seq (φ k)) (i.1 : ℤ) ∧ gridPt s (n_seq (φ k)) (i.1 : ℤ) ≤ ρ <;>
          simp [h1', h2', Set.mem_Ioc]
      rw [hsum_eq]
      have hle : ∑ i ∈ Sρ, max (evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) (i.1 : ℤ)) 0 ≤
          C1_1 * ((ρ / (4 * airyScale s)) + (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ))) := by
        calc ∑ i ∈ Sρ, max (evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) (i.1 : ℤ)) 0
            ≤ ∑ _i ∈ Sρ, C1_1 * (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ)) := by
              refine Finset.sum_le_sum fun i hi => ?_
              simp only [Sρ, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              have hb := (hbd1 (n_seq (φ k)) hnk (b_seq (φ k)) (hb_seq (φ k)) (hdual_seq (φ k)) (i.1 : ℤ)
                (by obtain ⟨m, hm⟩ := hi.1; exact ⟨m, by omega⟩)).1
              have hexp : Real.exp (-1 * gridPt s (n_seq (φ k)) (i.1 : ℤ)) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by linarith [hi.2.1])
              have hle_abs : max (evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) (i.1 : ℤ)) 0 ≤
                  |evenNormCoeff (n_seq (φ k)) (b_seq (φ k)) (i.1 : ℤ)| :=
                max_le (le_abs_self _) (abs_nonneg _)
              have hpos_f : 0 ≤ C1_1 * (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ)) :=
                mul_nonneg hC1_1.le (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega : 0 < n_seq (φ k))) _).le
              exact hle_abs.trans (hb.trans (by nlinarith))
          _ = (Sρ.card : ℝ) * (C1_1 * (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (ρ / gridStep s (n_seq (φ k)) + 1) * (C1_1 * (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ))) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              simpa using card_even_gridPt_Ioc_le hs0 hs1 hn1 hρ_pos.le
          _ = C1_1 * ((ρ / (4 * airyScale s)) + (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ))) := by
              unfold gridStep
              have hne : (n_seq (φ k) : ℝ) ^ (-(1 / 3 : ℝ)) ≠ 0 :=
                (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega : 0 < n_seq (φ k))) _).ne'
              field_simp [hne, hα.ne']
      have hρ_small : C1_1 * (ρ / (4 * airyScale s)) < 1 / 16 := by
        have h1 : ρ < airyScale s / (4 * C1_1) := lt_of_lt_of_le hρ_ioo.2 (min_le_right _ _)
        have h2 : C1_1 * (ρ / (4 * airyScale s)) < C1_1 * ((airyScale s / (4 * C1_1)) / (4 * airyScale s)) :=
          mul_lt_mul_of_pos_left (div_lt_div_of_pos_right h1 (by positivity)) hC1_1
        have h3 : C1_1 * ((airyScale s / (4 * C1_1)) / (4 * airyScale s)) = 1 / 16 := by
          field_simp [hC1_1.ne', hα.ne']; ring
        linarith
      linarith
    have hIoiR_lt : (ν₁ (φ k) (Set.Ioi R)).toReal < 1 / 16 := by
      have ht := htail1 k hk_tail R
      rw [neg_one_mul] at ht
      have h1 : (ν₁ (φ k) (Set.Ioi R)).toReal ≤ K_tail1 * Real.exp (-R) := by
        linarith [ENNReal.toReal_nonneg (a := ν₂ (φ k) (Set.Ioi R))]
      have hR_gt : Real.log (16 * K_tail1) < R :=
        lt_of_lt_of_le (by linarith : Real.log (16 * K_tail1) < Real.log (16 * K_tail1) + 1)
          ((le_max_right _ _).trans hR_ioo.1.le)
      have h2 : 16 * K_tail1 < Real.exp R := (Real.log_lt_iff_lt_exp (by positivity)).mp hR_gt
      have h3 : K_tail1 * Real.exp (-R) < 1 / 16 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos R)]; linarith
      linarith
    linarith
  -- Combine `hlower_ev`, `hsub_bound`, `hsum_Ioc`, and `hlim_rhs_sum`: `1/4 ≤ ∑ < 1/16`, contradiction!
  have hge_lim : (1 / 4 : ℝ) ≤ ∑ j : Fin M, (p j.succ - p j.castSucc) ^ 2 * C2_1 / (16 * airyScale s ^ 2) := by
    refine ge_of_tendsto hlim_rhs_sum ?_
    filter_upwards [eventually_ge_atTop K1, hlower_ev] with k hk1 hlo
    rw [hsum_Ioc k] at hlo
    exact hlo.trans (Finset.sum_le_sum fun j _ => hsub_bound k hk1 j)
  linarith

/-! ### 4. Main Theorem 3: Sharp Airy-Zero Second-Order Lower Bound & Capped Feasibility -/

private lemma tendsto_salmonRate_second_order {s h₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hh₀ : 0 < h₀) :
    Tendsto (fun n : ℕ =>
      ((n : ℝ) * (salmonRate (s + h₀ * (n : ℝ) ^ (-(2 / 3 : ℝ))) - salmonRate s) - Real.log 2) /
        ((n : ℝ) ^ (1 / 3 : ℝ)))
      atTop (nhds (h₀ * salmonRateDeriv s)) := by
  have hderiv := salmonRate_hasDerivAt hs0 hs1
  have hslope : Tendsto (fun t : ℝ => (salmonRate (s + t) - salmonRate s) / t) (nhdsWithin 0 {0}ᶜ) (nhds (salmonRateDeriv s)) := by
    simpa [smul_eq_mul, inv_mul_eq_div] using hasDerivAt_iff_tendsto_slope_zero.mp hderiv
  have ht_lim : Tendsto (fun n : ℕ => h₀ * (n : ℝ) ^ (-(2 / 3 : ℝ))) atTop (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp tendsto_natCast_atTop_atTop)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      exact (mul_pos hh₀ (Real.rpow_pos_of_pos hn_pos _)).ne'
  have h1 : Tendsto (fun n : ℕ => h₀ * ((salmonRate (s + h₀ * (n : ℝ) ^ (-(2 / 3 : ℝ))) - salmonRate s) /
      (h₀ * (n : ℝ) ^ (-(2 / 3 : ℝ))))) atTop (nhds (h₀ * salmonRateDeriv s)) :=
    tendsto_const_nhds.mul (hslope.comp ht_lim)
  have h2 : Tendsto (fun n : ℕ => Real.log 2 / ((n : ℝ) ^ (1 / 3 : ℝ))) atTop (nhds 0) := by
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop)
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv
  have hsub := h1.sub h2
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow : (n : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ) = ((n : ℝ) ^ (-(2 / 3 : ℝ)))⁻¹ := by
    rw [Real.rpow_neg hn_pos.le, inv_inv, div_eq_iff (Real.rpow_pos_of_pos hn_pos _).ne',
      ← Real.rpow_add hn_pos]
    norm_num
  have hne1 : (n : ℝ) ^ (-(2 / 3 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  rw [sub_div ((n : ℝ) * (salmonRate (s + h₀ * (n : ℝ) ^ (-(2 / 3 : ℝ))) - salmonRate s))]
  congr 1
  calc h₀ * ((salmonRate (s + h₀ * (n : ℝ) ^ (-(2 / 3 : ℝ))) - salmonRate s) / (h₀ * (n : ℝ) ^ (-(2 / 3 : ℝ))))
      = ((n : ℝ) ^ (-(2 / 3 : ℝ)))⁻¹ * (salmonRate (s + h₀ * (n : ℝ) ^ (-(2 / 3 : ℝ))) - salmonRate s) := by
        field_simp [hh₀.ne', hne1]
    _ = ((n : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ)) * (salmonRate (s + h₀ * (n : ℝ) ^ (-(2 / 3 : ℝ))) - salmonRate s) := by
        rw [hpow]
    _ = (n : ℝ) * (salmonRate (s + h₀ * (n : ℝ) ^ (-(2 / 3 : ℝ))) - salmonRate s) / (n : ℝ) ^ (1 / 3 : ℝ) := by
        ring

/-- **Theorem 3, Part I (Sharp Airy-Zero Second-Order Lower Bound).**
Assume `SalmonLocalPotentialHyp`. For every `δ ∈ (0, 1/2)` with `s = 1 - 2δ` and
`d_n = ⌈δ n⌉`,
`∀ κ < r'(s) (12 a(s))^{1/3} |a_1|`, eventually
`(log (delsarteLP n d_n) - n r(s)) / n^{1/3} ≥ κ` (hence `liminf ≥ r'(s) (12 a(s))^{1/3} |a_1|`). -/
theorem delsarte_lp_airy_second_order_lower_bound (hHyp : SalmonLocalPotentialHyp)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∀ κ : ℝ, κ < salmonRateDeriv (1 - 2 * δ) * (12 * cubicCurvature (1 - 2 * δ)) ^ (1 / 3 : ℝ) * (-airyZero 0) →
      ∃ n₁ : ℕ, 1 ≤ n₁ ∧ ∀ n : ℕ, n₁ ≤ n →
        κ ≤ (Real.log (delsarteLP n (Nat.ceil (δ * (n : ℝ)))) - (n : ℝ) * salmonRate (1 - 2 * δ)) /
          ((n : ℝ) ^ (1 / 3 : ℝ)) := by
  let s : ℝ := 1 - 2 * δ
  have hs0 : 0 < s := by dsimp only [s]; linarith
  have hs1 : s < 1 := by dsimp only [s]; linarith
  have ha : 0 < cubicCurvature s := cubicCurvature_pos hs0 hs1
  have hr'_pos : 0 < salmonRateDeriv s := salmonRateDeriv_pos hs0 hs1
  have ha1_pos : 0 < -airyZero 0 := by linarith [airyZero_neg 0]
  intro κ hκ
  let h_max : ℝ := (12 * cubicCurvature s) ^ (1 / 3 : ℝ) * (-airyZero 0)
  let h₀ : ℝ := max (h_max / 2) ((κ / salmonRateDeriv s + h_max) / 2)
  have hh₀_pos : 0 < h₀ := lt_of_lt_of_le (by dsimp only [h_max]; positivity) (le_max_left _ _)
  have hh₀_lt : h₀ < h_max := by
    dsimp only [h₀]
    apply max_lt (by dsimp only [h_max]; linarith [show 0 < h_max by dsimp only [h_max]; positivity])
    have hκ_div : κ / salmonRateDeriv s < h_max := by
      rw [div_lt_iff₀ hr'_pos]; dsimp only [h_max]; linarith
    linarith
  have hh₀_r' : κ < h₀ * salmonRateDeriv s := by
    have h1 : (κ / salmonRateDeriv s + h_max) / 2 ≤ h₀ := le_max_right _ _
    have hκ_div : κ / salmonRateDeriv s < h_max := by
      rw [div_lt_iff₀ hr'_pos]; dsimp only [h_max]; linarith
    have h2 : κ / salmonRateDeriv s < h₀ := by linarith
    exact (div_lt_iff₀ hr'_pos).mp h2
  obtain ⟨η, hη, n₀, hn₀_ge, hleak⟩ := mass_leakage_lemma hHyp hδ0 hδ1 hh₀_pos hh₀_lt
  have hlim_rate := tendsto_salmonRate_second_order hs0 hs1 hh₀_pos
  obtain ⟨n₂, hn₂⟩ := Filter.eventually_atTop.mp (hlim_rate.eventually (Ioi_mem_nhds hh₀_r'))
  refine ⟨max n₀ n₂, le_trans hn₀_ge (le_max_left _ _), fun n hn => ?_⟩
  have hn_n0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn_n2 : n₂ ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := le_trans hn₀_ge hn_n0
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ge1 : 1 ≤ Nat.ceil (δ * (n : ℝ)) := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hδ0 hn_pos)).ne'
  let s_n : ℝ := s + h₀ * (n : ℝ) ^ (-(2 / 3 : ℝ))
  let M_n : ℝ := (1 / 2 : ℝ) * Real.exp ((n : ℝ) * salmonRate s_n)
  have hMn_pos : 0 < M_n := by dsimp only [M_n]; positivity
  have hbox : M_n ≤ boxEvenLP n (Nat.ceil (δ * (n : ℝ))) ((2 / η) * M_n) :=
    boxEvenLP_ge_of_leakage hd_ge1 hMn_pos.le hη (hleak n hn_n0)
  have hlp : M_n ≤ delsarteLP n (Nat.ceil (δ * (n : ℝ))) :=
    hbox.trans (boxEvenLP_le_delsarteLP (by positivity))
  have hlog_ge : Real.log M_n ≤ Real.log (delsarteLP n (Nat.ceil (δ * (n : ℝ)))) :=
    Real.log_le_log hMn_pos hlp
  have hlog_Mn : Real.log M_n = (n : ℝ) * salmonRate s_n - Real.log 2 := by
    dsimp only [M_n]
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, one_div, Real.log_inv]
    ring
  have hrate := hn₂ n hn_n2
  calc κ ≤ ((n : ℝ) * (salmonRate s_n - salmonRate s) - Real.log 2) / ((n : ℝ) ^ (1 / 3 : ℝ)) := hrate.le
    _ = (Real.log M_n - (n : ℝ) * salmonRate s) / ((n : ℝ) ^ (1 / 3 : ℝ)) := by rw [hlog_Mn]; ring
    _ ≤ (Real.log (delsarteLP n (Nat.ceil (δ * (n : ℝ)))) - (n : ℝ) * salmonRate s) / ((n : ℝ) ^ (1 / 3 : ℝ)) :=
        div_le_div_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hn_pos _).le

/-- **Theorem 3, Part II (Simultaneous Binomial-Capped Even-Support Primal Feasibility).**
Assume `SalmonLocalPotentialHyp`. For every `δ ∈ (0, 1/2)` with `s = 1 - 2δ` and every
`0 < κ < r'(s) (12 a(s))^{1/3} |a_1|`, there exist `C > 0` and `n₁ ≥ 1` such that for all `n ≥ n₁`
and every `1 ≤ M ≤ exp(n r(s) + κ n^{1/3})`, there exists a primal-feasible distribution `A` for
Delsarte's LP at `(n, ⌈δ n⌉)` supported on `{0} ∪ {i ≥ ⌈δ n⌉ : i even}` with total mass `∑ A_i = M`
and simultaneous binomial caps `A_i ≤ C * M * ν_i` for all `1 ≤ i ≤ n`. -/
theorem delsarte_lp_capped_even_primal (hHyp : SalmonLocalPotentialHyp)
    {δ κ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hκ_pos : 0 < κ)
    (hκ_lt : κ < salmonRateDeriv (1 - 2 * δ) * (12 * cubicCurvature (1 - 2 * δ)) ^ (1 / 3 : ℝ) * (-airyZero 0)) :
    ∃ C > 0, ∃ n₁ : ℕ, 1 ≤ n₁ ∧
      ∀ n : ℕ, n₁ ≤ n →
        ∀ M : ℝ, 1 ≤ M → M ≤ Real.exp ((n : ℝ) * salmonRate (1 - 2 * δ) + κ * (n : ℝ) ^ (1 / 3 : ℝ)) →
          ∃ A : Fin (n + 1) → ℝ,
            IsPrimalFeasible n (Nat.ceil (δ * (n : ℝ))) A ∧
            (∀ i : Fin (n + 1), 1 ≤ i.1 → (i.1 < Nat.ceil (δ * (n : ℝ)) ∨ Odd i.1) → A i = 0) ∧
            ∑ i : Fin (n + 1), A i = M ∧
            (∀ i : Fin (n + 1), 1 ≤ i.1 → A i ≤ C * M * binomWeight n i.1) := by
  let s : ℝ := 1 - 2 * δ
  have hs0 : 0 < s := by dsimp only [s]; linarith
  have hs1 : s < 1 := by dsimp only [s]; linarith
  have ha : 0 < cubicCurvature s := cubicCurvature_pos hs0 hs1
  have hr'_pos : 0 < salmonRateDeriv s := salmonRateDeriv_pos hs0 hs1
  let h_max : ℝ := (12 * cubicCurvature s) ^ (1 / 3 : ℝ) * (-airyZero 0)
  let h₀ : ℝ := (κ / salmonRateDeriv s + h_max) / 2
  have hκ_div : κ / salmonRateDeriv s < h_max := by
    rw [div_lt_iff₀ hr'_pos]; dsimp only [h_max]; linarith
  have hh₀_pos : 0 < h₀ := by dsimp only [h₀]; linarith [div_pos hκ_pos hr'_pos]
  have hh₀_lt : h₀ < h_max := by dsimp only [h₀]; linarith
  have hh₀_r' : κ < h₀ * salmonRateDeriv s := by
    have : κ / salmonRateDeriv s < h₀ := by dsimp only [h₀]; linarith
    exact (div_lt_iff₀ hr'_pos).mp this
  obtain ⟨η, hη, n₀, hn₀_ge, hleak⟩ := mass_leakage_lemma hHyp hδ0 hδ1 hh₀_pos hh₀_lt
  have hlim_rate := tendsto_salmonRate_second_order hs0 hs1 hh₀_pos
  obtain ⟨n₂, hn₂⟩ := Filter.eventually_atTop.mp (hlim_rate.eventually (Ioi_mem_nhds hh₀_r'))
  refine ⟨2 / η, by positivity, max n₀ n₂, le_trans hn₀_ge (le_max_left _ _), fun n hn M hM1 hM_le => ?_⟩
  have hn_n0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn_n2 : n₂ ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := le_trans hn₀_ge hn_n0
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ge1 : 1 ≤ Nat.ceil (δ * (n : ℝ)) := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hδ0 hn_pos)).ne'
  let s_n : ℝ := s + h₀ * (n : ℝ) ^ (-(2 / 3 : ℝ))
  let M_n : ℝ := (1 / 2 : ℝ) * Real.exp ((n : ℝ) * salmonRate s_n)
  have hMn_pos : 0 < M_n := by dsimp only [M_n]; positivity
  have hbox : M_n ≤ boxEvenLP n (Nat.ceil (δ * (n : ℝ))) ((2 / η) * M_n) :=
    boxEvenLP_ge_of_leakage hd_ge1 hMn_pos.le hη (hleak n hn_n0)
  have hM_le_Mn : M ≤ M_n := by
    have hrate := hn₂ n hn_n2
    have hlog_Mn : Real.log M_n = (n : ℝ) * salmonRate s_n - Real.log 2 := by
      dsimp only [M_n]
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, one_div, Real.log_inv]; ring
    have h1 : (n : ℝ) * salmonRate s + κ * (n : ℝ) ^ (1 / 3 : ℝ) ≤ Real.log M_n := by
      have hmul := (lt_div_iff₀ (Real.rpow_pos_of_pos hn_pos (1 / 3 : ℝ))).mp hrate
      linarith
    calc M ≤ Real.exp ((n : ℝ) * salmonRate s + κ * (n : ℝ) ^ (1 / 3 : ℝ)) := hM_le
      _ ≤ Real.exp (Real.log M_n) := Real.exp_le_exp.mpr h1
      _ = M_n := Real.exp_log hMn_pos
  exact capped_even_primal_of_boxEvenLP (by positivity) hM1 hM_le_Mn hbox

end InfoTheory.PaperProofs.DelsarteLpAirySecondOrder
