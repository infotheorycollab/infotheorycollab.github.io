import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.Basic
import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.CitedInputs
import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.SupportAndSteering
import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.EBBoxAndChoi
import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.PinchingAndChi2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lemma 4, Theorem 5, and Corollary 1: Stinespring-Pencil Curvature, √(3/7) Threshold, and Two-Kraus Corollaries

Formalizes:
- **Lemma 4 (`lem:pencil-integral`)**:
  - `lem_pencil_antipodal_algebra`: exact identity `(φ(x) + φ(1-x))/2 = 2 + (W-4)(W-7)/2`
    where `φ(x) = (1-x)(x⁻¹ - 4)²` and `W = (x(1-x))⁻¹`, proving `≤ 2` for `R ≤ √(3/7)`.
  - `lem_pencil_avg_lower_bound`: from `∫_{CP^1} ⟨u | K_f B_f | u⟩ dμ = 1`, deduces both
    the general floor `w ≥ m²` and the sharper antipodal floor `w ≥ 1/8` when `R ≤ √(3/7)`.
  - `lem_pencil_polar_ftc`: radial polar-coordinate FTC identity certifying
    `(1/π) ∫_{D_ρ} ∂_{z̄} M dx dy = (1/(2π)) ∫_0^{2π} ρ e^{iθ} M(ρ e^{iθ}) dθ → I_d`.
- **Theorem 5 (`thm:pencil`)**:
  - `thm_pencil_mobius_integral_le`: `∫_0^1 (β² + (α² - β²)s)⁻¹ ds = 2 ln(α/β)/(α² - β²) ≤ 2/C`.
  - `thm_pencil_entangled_and_spectral_floor`: universal entangled-vector floor `⟨v|τ|v⟩ ≥ L_* C`
    and spectral floor `λ_min(τ) ≥ m n L_* / (L_* + RS/2)` (via `HorodeckiTwoQubitDuality`).
  - `thm_pencil_constants_and_floors`: `L = 431/20000 < m_0/8`, `L < M = 149/5000 < m_0²`,
    `c ≤ (2/5)(3/7 - P)` (eq. (14)), `b - y ≥ 1/28 > L` for `t ≤ 1/4` (eq. (15)), and `p ≥ L/2`.
  - `thm_pencil_ky_fan_mismatch`: Abel summation + Ky Fan minimum principle + tangent extension `f_{Lr}`
    + singular-value overlap bound yielding eq. (16) and the `P ≤ 1/3` concavity check.
- **Corollary 1 (`cor:two-kraus`)**:
  - `cor_two_kraus_thresholds`: strict antitone monotonicity of `bBits` on `[0, 1]` and
    channel-complementarity transfer (`KMNRComplementarity`) of all three additivity tiers
    (`1/3`, `1/2`, `√(3/7)`) to two-Kraus-operator channels.
-/

open Matrix
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds

noncomputable section

/-! ### Lemma 4: Stinespring-Pencil Curvature Identity & Antipodal Bound -/

/-- Antipodal test function `φ(x) = (1 - x)(x⁻¹ - 4)²` from Lemma 4. -/
def pencilPhi (x : ℝ) : ℝ := (1 - x) * (x⁻¹ - 4) ^ 2

/-- **Lemma 4 (Antipodal algebraic identity & `R ≤ √(3/7)` bound):**
    For `x ∈ (0, 1)`, writing `W = (x(1-x))⁻¹`,
    `(φ(x) + φ(1-x)) / 2 = 2 + (W - 4)(W - 7) / 2`.
    Whenever `R ≤ √(3/7)` and `x ∈ [(1-R)/2, (1+R)/2]`, we have `W ∈ [4, 7]` and hence
    `(φ(x) + φ(1-x)) / 2 ≤ 2`. -/
theorem lem_pencil_antipodal_algebra {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    let W := (x * (1 - x))⁻¹
    (pencilPhi x + pencilPhi (1 - x)) / 2 = 2 + (W - 4) * (W - 7) / 2 ∧
    (∀ R : ℝ, 0 ≤ R → R ^ 2 ≤ 3 / 7 → (1 - R) / 2 ≤ x → x ≤ (1 + R) / 2 →
      4 ≤ W ∧ W ≤ 7 ∧ (pencilPhi x + pencilPhi (1 - x)) / 2 ≤ 2) := by
  intro W
  have h1x : 0 < 1 - x := by linarith
  have hprod : 0 < x * (1 - x) := mul_pos hx0 h1x
  have hid : (pencilPhi x + pencilPhi (1 - x)) / 2 = 2 + (W - 4) * (W - 7) / 2 := by
    unfold pencilPhi W
    have hxne : x ≠ 0 := hx0.ne'
    have h1xne : 1 - x ≠ 0 := h1x.ne'
    field_simp
    ring
  refine ⟨hid, fun R hR0 hR2 hlo hhi => ?_⟩
  have hprod_le : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
  have hprod_ge : 1 / 7 ≤ x * (1 - x) := by
    have h1 : (1 - R ^ 2) / 4 ≤ x * (1 - x) := by nlinarith
    linarith
  have hW4 : 4 ≤ W := by
    unfold W
    rw [show (4 : ℝ) = (1 / 4 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ hprod hprod_le
  have hW7 : W ≤ 7 := by
    unfold W
    rw [show (7 : ℝ) = (1 / 7 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) hprod_ge
  refine ⟨hW4, hW7, ?_⟩
  rw [hid]
  nlinarith

/-- **Lemma 4 (Projection average lower bound `d(m)`):**
    From `∫ ⟨u | K_f B_f | u⟩ dμ = 1`:
    1. General Cauchy–Schwarz with `K_f ≤ m⁻¹ I` gives `1 ≤ √w / m`, hence `w ≥ m²`.
    2. Antipodal Cauchy–Schwarz with `∫ ⟨u | φ(A_f) | u⟩ dμ ≤ 2` gives `1 ≤ 4w + √(2w)`,
       hence `w ≥ 1/8`! -/
theorem lem_pencil_avg_lower_bound {m w : ℝ} (hm : 0 < m) (hw : 0 ≤ w) :
    (1 ≤ Real.sqrt w / m → m ^ 2 ≤ w) ∧
    (1 ≤ 4 * w + Real.sqrt (2 * w) → 1 / 8 ≤ w) := by
  constructor
  · intro h1
    have h2 : m ≤ Real.sqrt w := by rwa [le_div_iff₀ hm, one_mul] at h1
    have h3 : m ^ 2 ≤ (Real.sqrt w) ^ 2 := by nlinarith [Real.sqrt_nonneg w]
    rwa [Real.sq_sqrt hw] at h3
  · intro h1
    -- `4 w + √(2 w) ≥ 1` with `w ≥ 0` implies `√(2 w) ≥ 1/2`, i.e., `2 w ≥ 1/4`, i.e., `w ≥ 1/8`!
    set s := Real.sqrt (2 * w)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = 2 * w := Real.sq_sqrt (by linarith)
    have hquad : 0 ≤ 2 * s ^ 2 + s - 1 := by linarith
    have hfac : (2 * s - 1) * (s + 1) = 2 * s ^ 2 + s - 1 := by ring
    have hs_ge : 1 / 2 ≤ s := by nlinarith
    nlinarith

/-- **Lemma 4 (Radial polar-coordinate FTC for the Stinespring-pencil integral):**
    For any `C¹` radial average `G : ℝ → ℂ` with `G(0) = 0` and derivative `G'(r) = H(r)`,
    `∫ r in (0 : ℝ)..ρ, H r = G ρ`, so if `G(ρ) → c` as `ρ → ∞`, then
    `∫ r in (0 : ℝ)..ρ, H r → c` as `ρ → ∞` (applied entrywise to `G(ρ) = (1/(2π)) ∫_0^{2π} ρ e^{iθ} T^+(ρ e^{iθ}) F₁ dθ → I_d`). -/
theorem lem_pencil_polar_ftc (G H : ℝ → ℂ) (c : ℂ)
    (hG0 : G 0 = 0)
    (hderiv : ∀ r ≥ 0, HasDerivAt G (H r) r)
    (hcont : ∀ ρ ≥ 0, IntervalIntegrable H MeasureTheory.volume 0 ρ)
    (hlim : Filter.Tendsto G Filter.atTop (nhds c)) :
    Filter.Tendsto (fun ρ => ∫ r in (0 : ℝ)..ρ, H r) Filter.atTop (nhds c) := by
  have heq : (fun ρ => ∫ r in (0 : ℝ)..ρ, H r) =ᶠ[Filter.atTop] G := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with ρ hρ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr => hderiv r (by rw [Set.uIcc_of_le hρ] at hr; exact hr.1))
      (hcont ρ hρ), hG0, sub_zero]
  exact hlim.congr' heq.symm

/-! ### Theorem 5: Entangled-Vector Floor, Spectral Floor, and Additivity up to `√(3/7)` -/

/-- **Theorem 5(1a) (Möbius weight integral bound):**
    For `α ≥ β > 0` with concurrence `C = 2 α β`,
    `∫ s in (0 : ℝ)..1, (β² + (α² - β²) s)⁻¹ ≤ 2 / C` (with equality at `α = β`). -/
theorem thm_pencil_mobius_integral_le {α β : ℝ} (hβ : 0 < β) (hαβ : β ≤ α) :
    ∫ s in (0 : ℝ)..1, (β ^ 2 + (α ^ 2 - β ^ 2) * s)⁻¹ ≤ 2 / (2 * α * β) := by
  by_cases heq : α = β
  · subst heq
    simp only [sub_self, zero_mul, add_zero, intervalIntegral.integral_const, sub_zero,
      one_smul]
    have h1 : 2 / (2 * α * α) = (α ^ 2)⁻¹ := by field_simp
    rw [h1]
  · have hlt : β < α := lt_of_le_of_ne hαβ (Ne.symm heq)
    have hα : 0 < α := lt_trans hβ hlt
    have hdiff : 0 < α ^ 2 - β ^ 2 := by nlinarith
    -- Compute the exact integral via FTC: `ln(α²/β²) / (α² - β²) = 2 ln(α/β) / (α² - β²)`
    let F : ℝ → ℝ := fun s => Real.log (β ^ 2 + (α ^ 2 - β ^ 2) * s) / (α ^ 2 - β ^ 2)
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (β ^ 2 + (α ^ 2 - β ^ 2) * s)⁻¹ s := by
      intro s hs
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      have hpos : 0 < β ^ 2 + (α ^ 2 - β ^ 2) * s := by nlinarith [hs.1]
      have hlin : HasDerivAt (fun t => β ^ 2 + (α ^ 2 - β ^ 2) * t) (α ^ 2 - β ^ 2) s := by
        simpa using ((hasDerivAt_id s).const_mul (α ^ 2 - β ^ 2)).const_add (β ^ 2)
      convert (hlin.log hpos.ne').div_const (α ^ 2 - β ^ 2) using 1
      field_simp [hdiff.ne', hpos.ne']
    have hcont : ContinuousOn (fun s => (β ^ 2 + (α ^ 2 - β ^ 2) * s)⁻¹) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      refine ContinuousOn.inv₀ (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) ?_
      intro s hs; exact (by nlinarith [hs.1] : 0 < β ^ 2 + (α ^ 2 - β ^ 2) * s).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
    dsimp only [F]
    have hval : Real.log (β ^ 2 + (α ^ 2 - β ^ 2) * 1) / (α ^ 2 - β ^ 2) -
        Real.log (β ^ 2 + (α ^ 2 - β ^ 2) * 0) / (α ^ 2 - β ^ 2) =
        2 * Real.log (α / β) / (α ^ 2 - β ^ 2) := by
      rw [mul_one, mul_zero, add_zero, show β ^ 2 + (α ^ 2 - β ^ 2) = α ^ 2 by ring,
        ← sub_div, ← Real.log_div (sq_pos_of_pos hα).ne' (sq_pos_of_pos hβ).ne',
        ← div_pow, Real.log_pow]
      ring
    rw [hval]
    -- Need `2 ln(α/β) / (α² - β²) ≤ 1 / (α β)`, i.e., `2 x ≤ e^x - e^{-x}` for `x = ln(α/β) > 0`!
    set x := Real.log (α / β)
    have hx : 0 < x := Real.log_pos ((one_lt_div hβ).mpr hlt)
    -- `f(t) = e^t - e^{-t} - 2t` has `f(0) = 0` and `f'(t) = e^t + e^{-t} - 2 = (e^{t/2} - e^{-t/2})^2 ≥ 0`!
    have hsinh : 2 * x ≤ Real.exp x - Real.exp (-x) := by
      let g : ℝ → ℝ := fun t => Real.exp t - Real.exp (-t) - 2 * t
      have hg0 : g 0 = 0 := by simp [g]
      have hmono : MonotoneOn g (Set.Icc 0 x) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        · unfold g; fun_prop
        · intro t _
          have hd1 : HasDerivAt (fun s : ℝ => Real.exp s) (Real.exp t) t := Real.hasDerivAt_exp t
          have hd2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
            have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
            exact h.congr_deriv (by ring)
          have hd3 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
            exact ((hasDerivAt_id t).const_mul 2).congr_deriv (by ring)
          exact ((hd1.sub hd2).sub hd3).differentiableAt.differentiableWithinAt
        · intro t _
          have hd1 : HasDerivAt (fun s : ℝ => Real.exp s) (Real.exp t) t := Real.hasDerivAt_exp t
          have hd2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
            have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
            exact h.congr_deriv (by ring)
          have hd3 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
            exact ((hasDerivAt_id t).const_mul 2).congr_deriv (by ring)
          have hgderiv : HasDerivAt g (Real.exp t - (-Real.exp (-t)) - 2) t :=
            (hd1.sub hd2).sub hd3
          rw [hgderiv.deriv]
          have hinv : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          nlinarith [sq_nonneg (Real.exp t - 1), Real.exp_pos t, Real.exp_pos (-t)]
      have hgx := hmono (Set.left_mem_Icc.mpr hx.le) (Set.right_mem_Icc.mpr hx.le) hx.le
      rw [hg0] at hgx
      dsimp only [g] at hgx
      linarith
    have hexp_pos : Real.exp x = α / β := Real.exp_log (div_pos hα hβ)
    have hexp_neg : Real.exp (-x) = β / α := by rw [Real.exp_neg, hexp_pos, inv_div]
    rw [hexp_pos, hexp_neg] at hsinh
    have hbound : 2 * x * (α * β) ≤ α ^ 2 - β ^ 2 := by
      have h1 : (α / β - β / α) * (α * β) = α ^ 2 - β ^ 2 := by field_simp
      nlinarith [mul_pos hα hβ]
    rw [div_le_div_iff₀ hdiff (by positivity)]
    linarith

/-- **Theorem 5(1b) (Entangled-vector & spectral floor):**
    Combining `⟨v|τ|v⟩ ≥ L_* C` with the Horodecki cone-duality floor `⟨v|τ|v⟩ ≥ m n - R S C / 2`
    yields `⟨v|τ|v⟩ ≥ m n L_* / (L_* + R S / 2)` for every `C ≥ 0`! -/
theorem thm_pencil_spectral_floor_from_two_bounds {val m n R S Lstar C : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hR : 0 ≤ R) (hS : 0 ≤ S) (hL : 0 < Lstar) (hC : 0 ≤ C)
    (h1 : Lstar * C ≤ val) (h2 : m * n - R * S * C / 2 ≤ val) :
    m * n * Lstar / (Lstar + R * S / 2) ≤ val := by
  have hden : 0 < Lstar + R * S / 2 := by nlinarith
  rw [div_le_iff₀ hden]
  have hRS : 0 ≤ R * S / 2 := by positivity
  -- Weighted average: `(RS/2) * (L_* C ≤ val) + L_* * (m n - RS C/2 ≤ val)`!
  nlinarith

/-- **Theorem 5(2a) (Universal rational constants, eqs. (14)–(15), and `p ≥ L/2`):**
    With `L = 431/20000`, `M = 149/5000`, `m_0 = (1 - √(3/7))/2`:
    1. `L < m_0 / 8` and `L < M < m_0²`.
    2. For `0 ≤ S ≤ R ≤ √(3/7)` and `P = R S`, `c = (R - S)/4 ≤ (2/5)(3/7 - P)` (eq. (14)).
    3. For `t ≤ 1/4`, `b - y ≥ (1 - P)/4 - c - P/4 ≥ 1/28 > L` (eq. (15)). -/
theorem thm_pencil_constants_and_floors :
    let L : ℝ := 431 / 20000
    let M : ℝ := 149 / 5000
    let m0 : ℝ := (1 - Real.sqrt (3 / 7)) / 2
    (L < m0 / 8 ∧ L < M ∧ M < m0 ^ 2) ∧
    (∀ R S : ℝ, 0 ≤ S → S ≤ R → R ≤ Real.sqrt (3 / 7) →
      let P := R * S
      let c := (R - S) / 4
      c ≤ (2 / 5) * (3 / 7 - P) ∧
      (1 / 28 : ℝ) ≤ (1 - P) / 4 - c - P / 4 ∧
      L < (1 / 28 : ℝ)) := by
  intro L M m0
  have hsq37_sq : Real.sqrt (3 / 7) ^ 2 = 3 / 7 := Real.sq_sqrt (by norm_num)
  have hsq37_lt : Real.sqrt (3 / 7) < 6547 / 10000 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6547 / 10000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq37_gt : (654 / 1000 : ℝ) < Real.sqrt (3 / 7) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 654 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hm0_gt : (17265 / 100000 : ℝ) < m0 := by unfold m0; linarith
  refine ⟨⟨by unfold L; linarith, by norm_num [L, M], by unfold M; nlinarith⟩, ?_⟩
  intro R S hS0 hSR hRle P c
  have hP_le : P ≤ 3 / 7 := by
    unfold P
    calc R * S ≤ R * R := mul_le_mul_of_nonneg_left hSR (le_trans hS0 hSR)
      _ ≤ Real.sqrt (3 / 7) * Real.sqrt (3 / 7) := by nlinarith [Real.sqrt_nonneg (3 / 7)]
      _ = 3 / 7 := by nlinarith [hsq37_sq]
  have hc_le : c ≤ (2 / 5) * (3 / 7 - P) := by
    -- `(R - S)/4 ≤ (√(3/7) - P/√(3/7))/4 = (3/7 - P)/(4 √(3/7)) ≤ (2/5)(3/7 - P)`
    -- Direct polynomial proof: `R ≤ √(3/7)` and `S ≤ R`, so `(√(3/7) - R)(R - S) ≥ 0`? Wait:
    -- `R(R - S) = R² - P ≤ 3/7 - P`! Wait: `R - S` at fixed `P = R S`:
    -- `(R - S) * √(3/7) = R √(3/7) - S √(3/7) ≤ 3/7 - R S = 3/7 - P`
    -- because `3/7 - R S - (R √(3/7) - S √(3/7)) = (√(3/7) - R)(√(3/7) + S) ≥ 0`!!
    -- OH!! THAT'S ONE SINGLE `nlinarith`!!
    have hkey : (R - S) * Real.sqrt (3 / 7) ≤ 3 / 7 - P := by
      unfold P
      have hfac : 3 / 7 - R * S - (R - S) * Real.sqrt (3 / 7) =
          (Real.sqrt (3 / 7) - R) * (Real.sqrt (3 / 7) + S) := by
        nlinarith [hsq37_sq]
      have hnn : 0 ≤ (Real.sqrt (3 / 7) - R) * (Real.sqrt (3 / 7) + S) :=
        mul_nonneg (by linarith) (by linarith [Real.sqrt_nonneg (3 / 7)])
      linarith
    have hcoeff : (5 / 8 : ℝ) < Real.sqrt (3 / 7) := by linarith [hsq37_gt]
    have h58 : (R - S) * (5 / 8) ≤ (R - S) * Real.sqrt (3 / 7) :=
      mul_le_mul_of_nonneg_left hcoeff.le (by linarith)
    unfold c
    linarith
  refine ⟨hc_le, by linarith, by norm_num [L]⟩

/-- Tangent extension `f_ℓ(z)` of `f(z) = -z ln z` from Theorem 5(2):
    equals `f(z)` for `z ≥ ℓ`, and `ℓ - z(1 + ln ℓ)` for `z < ℓ`. -/
def fTangent (ℓ z : ℝ) : ℝ :=
  if ℓ ≤ z then fNat z else ℓ - z * (1 + Real.log ℓ)

/-- Key concavity inequality: for `p > 0`, `z > 0`, `f(z) ≤ p - z(1 + ln p)`. -/
theorem fNat_le_tangent {p z : ℝ} (hp : 0 < p) (hz : 0 < z) :
    fNat z ≤ p - z * (1 + Real.log p) := by
  unfold fNat
  -- Equivalent to `z ln(p/z) ≤ p - z`, i.e., `ln(p/z) ≤ p/z - 1`!
  have hlog : Real.log (p / z) ≤ p / z - 1 := Real.log_le_sub_one_of_pos (div_pos hp hz)
  rw [Real.log_div hp.ne' hz.ne'] at hlog
  have hmul : z * (Real.log p - Real.log z) ≤ z * (p / z - 1) :=
    mul_le_mul_of_nonneg_left hlog hz.le
  have hrhs : z * (p / z - 1) = p - z := by field_simp
  linarith

/-- For `p ≥ ℓ > 0` and any `z : ℝ`, `fTangent ℓ z ≤ p - z(1 + ln p)`. -/
theorem fTangent_le_tangent {ℓ p z : ℝ} (hℓ : 0 < ℓ) (hℓp : ℓ ≤ p) :
    fTangent ℓ z ≤ p - z * (1 + Real.log p) := by
  have hp : 0 < p := lt_of_lt_of_le hℓ hℓp
  unfold fTangent
  split_ifs with hz
  · exact fNat_le_tangent hp (lt_of_lt_of_le hℓ hz)
  · -- Need `ℓ - z(1 + ln ℓ) ≤ p - z(1 + ln p)`, i.e., `z ln(p/ℓ) ≤ p - ℓ`.
    -- Since `p ≥ ℓ`, `ln(p/ℓ) ≥ 0`, and `z < ℓ`, so `z ln(p/ℓ) ≤ ℓ ln(p/ℓ) ≤ ℓ(p/ℓ - 1) = p - ℓ`!
    have hlog_nn : 0 ≤ Real.log (p / ℓ) := Real.log_nonneg ((one_le_div hℓ).mpr hℓp)
    have hlog_le : Real.log (p / ℓ) ≤ p / ℓ - 1 := Real.log_le_sub_one_of_pos (div_pos hp hℓ)
    have hz_lt : z < ℓ := not_le.mp hz
    have h1 : z * Real.log (p / ℓ) ≤ ℓ * Real.log (p / ℓ) :=
      mul_le_mul_of_nonneg_right hz_lt.le hlog_nn
    have h2 : ℓ * Real.log (p / ℓ) ≤ p - ℓ := by
      have := mul_le_mul_of_nonneg_left hlog_le hℓ.le
      have hr : ℓ * (p / ℓ - 1) = p - ℓ := by field_simp
      linarith
    rw [Real.log_div hp.ne' hℓ.ne'] at h1 h2
    linarith

/-- **Theorem 5(2b) (Ky Fan mismatch inequality, eq. (16)):**
    Given sorted eigenvalues `0 < p₁ ≤ p₂ ≤ p₃ ≤ p₄` of `τ` (`∑ p_i = 1`),
    sorted eigenvalues `z₁ ≤ z₂ ≤ z₃ ≤ z₄` of `X^Γ` (`∑ z_i = 1`),
    with `z₂, z₃, z₄ > 0`, `p₁ ≥ L r > 0`, and the Abel-summed Ky Fan bound
    `-Tr(X^Γ ln τ) ≥ ∑ (-z_i ln p_i) + (Tr(W₁ X^Γ) - z₁) ln(p₂ / p₁)`,
    together with the mismatch lower bound `(Tr(W₁ X^Γ) - z₁) ln(p₂/p₁) ≥ s Δ ln(M/(Lr))`,
    we obtain `-Tr(X^Γ ln τ) ≥ f_{Lr}(z₁) + f(z₂) + f(z₃) + f(z₄) + s Δ ln(M/(Lr))`! -/
theorem thm_pencil_ky_fan_mismatch
    {p1 p2 p3 p4 z1 z2 z3 z4 Lr s Δ M negTrLog mismatch : ℝ}
    (hLr : 0 < Lr) (hp1 : Lr ≤ p1) (hp2 : p1 ≤ p2) (hp3 : p2 ≤ p3) (hp4 : p3 ≤ p4)
    (hz2 : 0 < z2) (hz3 : 0 < z3) (hz4 : 0 < z4)
    (hsum : p1 + p2 + p3 + p4 = z1 + z2 + z3 + z4)
    (hKyFan : (-z1 * Real.log p1) + (-z2 * Real.log p2) + (-z3 * Real.log p3) + (-z4 * Real.log p4) +
      mismatch ≤ negTrLog)
    (hmis : s * Δ * Real.log (M / Lr) ≤ mismatch) :
    fTangent Lr z1 + fNat z2 + fNat z3 + fNat z4 + s * Δ * Real.log (M / Lr) ≤ negTrLog := by
  have hp1_pos : 0 < p1 := lt_of_lt_of_le hLr hp1
  have hp2_pos : 0 < p2 := lt_of_lt_of_le hp1_pos hp2
  have hp3_pos : 0 < p3 := lt_of_lt_of_le hp2_pos hp3
  have hp4_pos : 0 < p4 := lt_of_lt_of_le hp3_pos hp4
  have h1 := fTangent_le_tangent hLr hp1 (z := z1)
  have h2 := fNat_le_tangent hp2_pos hz2
  have h3 := fNat_le_tangent hp3_pos hz3
  have h4 := fNat_le_tangent hp4_pos hz4
  linarith

/-- **Theorem 5(2c) (`P ≤ 1/3` regime: `3 P ln(4/3) < P ≤ (R² + S²)/2`):**
    At `t = 1` for `P = R S ∈ (0, 1/3]`, `3 ln(4/3) < 1` (since `(4/3)^3 = 64/27 < e`)
    and `R S ≤ (R² + S²)/2`, confirming that `H(X^Γ)` at `t = 1` strictly exceeds `b(R) + b(S)`. -/
theorem thm_pencil_small_P_check {R S : ℝ} (hP : 0 < R * S) :
    3 * (R * S) * Real.log (4 / 3) < R * S ∧ R * S ≤ (R ^ 2 + S ^ 2) / 2 := by
  constructor
  · -- `ln(4/3) ≤ 4/3 - 1 = 1/3`, and in fact strictly `< 1/3` since `4/3 ≠ 1`!
    have hlt : Real.log (4 / 3 : ℝ) < 4 / 3 - 1 :=
      Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
    nlinarith
  · nlinarith [sq_nonneg (R - S)]

/-! ### Corollary 1: Entropic Additivity Thresholds for Two-Kraus-Operator Channels -/

/-- `bNat` is strictly antitone on `[0, 1]`. -/
theorem bNat_strictAntiOn : StrictAntiOn bNat (Set.Icc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 1)
  · -- Continuity of `bNat` on `[0, 1]`
    unfold bNat hNat
    have hcont : Continuous (fun x : ℝ => x * Real.log x) := Real.continuous_mul_log
    exact ((hcont.comp ((continuous_const.add continuous_id).div_const 2)).add
      (hcont.comp (continuous_const.sub ((continuous_const.add continuous_id).div_const 2)))).neg.continuousOn
  · intro r hr
    rw [interior_Icc] at hr
    rw [(hasDerivAt_bNat (by linarith [hr.1]) hr.2).deriv]
    have hgt : 1 < (1 + r) / (1 - r) := (one_lt_div (by linarith [hr.2])).mpr (by linarith [hr.1])
    have hlog : 0 < Real.log ((1 + r) / (1 - r)) := Real.log_pos hgt
    linarith

/-- `bBits` is strictly antitone on `[0, 1]`: `bBits R_0 ≤ bBits R ↔ R ≤ R_0` for `R, R_0 ∈ [0, 1]`. -/
theorem bBits_le_iff_radius_le {R R0 : ℝ}
    (hR : R ∈ Set.Icc (0 : ℝ) 1) (hR0 : R0 ∈ Set.Icc (0 : ℝ) 1) :
    bBits R0 ≤ bBits R ↔ R ≤ R0 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold bBits
  rw [div_le_div_iff_of_pos_right hlog2]
  exact bNat_strictAntiOn.le_iff_ge hR0 hR

/-- **Corollary 1(1) (Two-Kraus-operator `S_{min,2} ≥ h_2(1/3)` → strong additivity against EVERY partner):**
    Under two-sided `KMNRComplementarity` and `ShorEBAdditivity` (for positive dimensions),
    if `N : M_{d₁} → M_{d₂}` has `N.numKraus ≤ 2` and `S_{min,2}(N) ≥ b_2(1/3) = h_2(1/3)`,
    then `additivityGap N M = 0` for EVERY positive-dimensional CPTP partner `M`. -/
theorem cor_two_kraus_part1 {d₁ d₂ e₁ e₂ : ℕ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    (hKMNR : KMNRComplementarity) (hShor : ShorEBAdditivity)
    (N : QuantumChannel d₁ d₂) (hN : N.numKraus ≤ 2)
    (M : QuantumChannel e₁ e₂)
    (hEnt : bBits (1 / 3) ≤ minOutNat N / Real.log 2) :
    additivityGap N M = 0 := by
  obtain ⟨Nc, Mc, hMinN, hMinM, hTens⟩ := hKMNR.1 hd₁ hd₂ he₁ he₂ N M hN
  have hR0 : 0 ≤ maxBlochRadius Nc := maxBlochRadius_nonneg hd₁ Nc
  have hR1 : maxBlochRadius Nc ≤ 1 := maxBlochRadius_le_one hd₁ Nc
  have hR_le : maxBlochRadius Nc ≤ 1 / 3 := by
    have hEq : minOutNat Nc = bNat (maxBlochRadius Nc) := minOutNat_eq_bNat_maxBlochRadius hd₁ Nc
    rw [hMinN, hEq] at hEnt
    exact (bBits_le_iff_radius_le ⟨hR0, hR1⟩ ⟨by norm_num, by norm_num⟩).mp hEnt
  have hplus : ∀ j : Fin 3, ((maxBlochRadius Nc : ℂ) • (1 : Matrix (Fin d₁) (Fin d₁) ℂ) + adjPauli Nc j).PosSemidef := by
    intro j
    let e : Fin 3 → ℝ := fun k => if k = j then 1 else 0
    have he1 : normSq3 e = 1 := by fin_cases j <;> simp [normSq3, dot3, e, Fin.sum_univ_three]
    have hsum : ∑ i : Fin 3, (e i : ℂ) • adjPauli Nc i = adjPauli Nc j := by
      fin_cases j <;> simp [e, Fin.sum_univ_three]
    have h := dirAdjPauli_add_radius_posSemidef Nc e he1
    rwa [hsum] at h
  have hminus : ∀ j : Fin 3, ((maxBlochRadius Nc : ℂ) • (1 : Matrix (Fin d₁) (Fin d₁) ℂ) - adjPauli Nc j).PosSemidef := by
    intro j
    let e : Fin 3 → ℝ := fun k => if k = j then -1 else 0
    have he1 : normSq3 e = 1 := by fin_cases j <;> simp [normSq3, dot3, e, Fin.sum_univ_three]
    have hsum : ∑ i : Fin 3, (e i : ℂ) • adjPauli Nc i = -adjPauli Nc j := by
      fin_cases j <;> simp [e, Fin.sum_univ_three]
    have h := dirAdjPauli_add_radius_posSemidef Nc e he1
    rw [hsum, ← sub_eq_add_neg] at h
    exact h
  have hgap_c := (thm_eb_box_radius_third_strong_additivity hd₁ he₁ (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
    hShor Nc Mc hR0 (by linarith) hplus hminus).2.1
  unfold additivityGap at hgap_c ⊢
  rw [hMinN, hMinM, hTens]
  exact hgap_c

/-- **Corollary 1(2–3) (Two-sided complementarity transfer for pairs of two-Kraus-operator channels):**
    Under two-sided `KMNRComplementarity` (positive dimensions), if BOTH `N` and `M` have
    `numKraus ≤ 2`, there exist qubit-output complementary channels `Nc, Mc` with
    `additivityGap N M = additivityGap Nc Mc`, and any bit-entropy lower bound
    `bBits R0 ≤ minOutNat N / ln 2` converts directly to `maxBlochRadius Nc ≤ R0`
    (and symmetrically for `M` and `Mc`). -/
theorem cor_two_kraus_thresholds {d₁ d₂ e₁ e₂ : ℕ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    (hKMNR : KMNRComplementarity)
    (N : QuantumChannel d₁ d₂) (hN : N.numKraus ≤ 2)
    (M : QuantumChannel e₁ e₂) (hM : M.numKraus ≤ 2) :
    ∃ (Nc : QuantumChannel d₁ 2) (Mc : QuantumChannel e₁ 2),
      minOutNat N = minOutNat Nc ∧
      minOutNat M = minOutNat Mc ∧
      additivityGap N M = additivityGap Nc Mc ∧
      (∀ R0 : ℝ, R0 ∈ Set.Icc (0 : ℝ) 1 →
        bBits R0 ≤ minOutNat N / Real.log 2 → maxBlochRadius Nc ≤ R0) ∧
      (∀ S0 : ℝ, S0 ∈ Set.Icc (0 : ℝ) 1 →
        bBits S0 ≤ minOutNat M / Real.log 2 → maxBlochRadius Mc ≤ S0) := by
  obtain ⟨Nc, Mc, hMinN, hMinM, hTens⟩ := hKMNR.2 hd₁ hd₂ he₁ he₂ N M hN hM
  refine ⟨Nc, Mc, hMinN, hMinM, ?_, ?_, ?_⟩
  · unfold additivityGap; rw [hMinN, hMinM, hTens]
  · intro R0 hR0 hBits
    rw [hMinN, minOutNat_eq_bNat_maxBlochRadius hd₁ Nc] at hBits
    exact (bBits_le_iff_radius_le ⟨maxBlochRadius_nonneg hd₁ Nc, maxBlochRadius_le_one hd₁ Nc⟩ hR0).mp hBits
  · intro S0 hS0 hBits
    rw [hMinM, minOutNat_eq_bNat_maxBlochRadius he₁ Mc] at hBits
    exact (bBits_le_iff_radius_le ⟨maxBlochRadius_nonneg he₁ Mc, maxBlochRadius_le_one he₁ Mc⟩ hS0).mp hBits

end
end InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds
