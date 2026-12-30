import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.GadcChannel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Finite Repetition Bound & Affinity Formulas (Section IV & Appendix B)

Formalizes every theorem and calculation in Section IV and Appendix B (Theorem 3, `thm:rep`):
1. Appendix B (`app:affinity`): exact `2 × 2` receiver matrix `B = M_+ M_+^T`,
   Cayley--Hamilton square root `√B = (B + S I) / √(1 + 2 S)` and inverse square root
   `B^{-1/2} = ((1 + S) I - B) / (S √(1 + 2 S))`, and closed-form affinities:
   `A_B = 1 - 4 x (1 - x) η / (1 + 2 S)` and `A_E = 1 - 4 x (1 - x) (g + 2 h / S) / (1 + 2 S)`.
2. Receiver upper bound `H(U | B^n) ≤ ln(1 + A_B^n) ≤ A_B^n` via finite Jensen's inequality
   for `ln` and Cauchy--Schwarz.
3. Environment classical testing comparison `e ≥ (1/4) ∑ min(π^⊗n, ν^⊗n)` (`eq:classical`)
   via the elementary complex parallelogram inequality `|u + v|² ≤ 2|u|² + 2|v|²`.
4. Even-length Fourier inversion lower bound: for any even `n ≥ 2` and `α ∈ [0, 1]`,
   `(1 / (2 π)) ∫_{-π}^{π} (1 - α (1 - cos θ))^n dθ ≥ 5 / (6 π √n) > 1 / (4 √n)`.
5. Theorem 3 (`thm:rep`):
   - `A_E > A_B ↔ (1 - 2 g) S > 2 h`.
   - Whenever `(1 - 2 g) √(a (1 - a)) > 2 h`, there exist `x ∈ (0, 1)` and an even `n ≥ 2`
     such that `A_E(x)^n / (16 √n) - A_B(x)^n > 0`.
   - For `0 < p ≤ 1/2` and `0 < g < g_5(p)`, `(1 - 2 g) √(a (1 - a)) > 2 h`.
-/

open scoped BigOperators Matrix ComplexOrder
open MeasureTheory Set Filter Topology

namespace InfoTheory.PaperProofs.ThermalDampingSeparationSupport.RepetitionBound

open InfoTheory InfoTheory.Bridge
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.GadcChannel

/-! ## Section 1: Appendix B — Closed-Form Affinities `A_B` and `A_E` -/

/-- Exact closed-form receiver affinity `A_B` and environment affinity `A_E` (`eq:affinities`). -/
noncomputable def repS (g p x : ℝ) : ℝ :=
  Real.sqrt (g * (p * (1 - p)) + g * (1 - g) * (x - p) ^ 2)

noncomputable def affinityB (g p x : ℝ) : ℝ :=
  1 - 4 * x * (1 - x) * (1 - g) / (1 + 2 * repS g p x)

noncomputable def affinityE (g p x : ℝ) : ℝ :=
  1 - 4 * x * (1 - x) * (g + 2 * (g ^ 2 * (p * (1 - p))) / repS g p x) / (1 + 2 * repS g p x)

/-- Appendix B: for the `2 × 2` real matrix `B = !![m, f; f, v]` with `m = d(1-x) + ax`,
`v = c(1-x) + bx`, `f = √(η x (1-x))`, we have `tr B = 1`, `det B = S²`,
`√B = (B + S I) / √(1 + 2 S)` satisfies `(√B)² = B`, and
`tr (√B Z √B Z) = A_B = 1 - 4 x (1 - x) η / (1 + 2 S)`. -/
theorem appendixB_receiver_affinity {g p x : ℝ}
    (hg0 : 0 < g) (hg1 : g < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hx0 : 0 < x) (hx1 : x < 1) :
    let y := 1 - x
    let η := 1 - g
    let a := g * (1 - p)
    let b := 1 - a
    let c := g * p
    let d := 1 - c
    let m := d * y + a * x
    let v := c * y + b * x
    let f := Real.sqrt (η * x * y)
    let S := repS g p x
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![m, f; f, v]
    let Z : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    let sqrtB : Matrix (Fin 2) (Fin 2) ℝ := (1 / Real.sqrt (1 + 2 * S)) • (B + S • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    B.trace = 1 ∧
    B.det = S ^ 2 ∧
    sqrtB * sqrtB = B ∧
    (sqrtB * Z * sqrtB * Z).trace = affinityB g p x := by
  intro y η a b c d m v f S B Z sqrtB
  have hS0 : 0 < S := Real.sqrt_pos.mpr (by
    have h1 : 0 < g * (p * (1 - p)) := mul_pos hg0 (mul_pos hp0 (by linarith))
    have h2 : 0 ≤ g * (1 - g) * (x - p) ^ 2 := mul_nonneg (mul_nonneg hg0.le (by linarith)) (sq_nonneg _)
    linarith)
  have hS_sq : S ^ 2 = g * (p * (1 - p)) + g * (1 - g) * (x - p) ^ 2 :=
    Real.sq_sqrt (by
      have h1 : 0 < g * (p * (1 - p)) := mul_pos hg0 (mul_pos hp0 (by linarith))
      have h2 : 0 ≤ g * (1 - g) * (x - p) ^ 2 := mul_nonneg (mul_nonneg hg0.le (by linarith)) (sq_nonneg _)
      linarith)
  have hf_sq : f ^ 2 = η * x * y := Real.sq_sqrt (by
    dsimp only [η, y]; exact mul_nonneg (mul_nonneg (by linarith) hx0.le) (by linarith))
  have htr : B.trace = 1 := by
    simp [B, Matrix.trace, Matrix.diag, Fin.sum_univ_two, m, v, d, a, c, b, y]; ring
  have hdet : B.det = S ^ 2 := by
    rw [hS_sq]
    simp only [B, Matrix.det_fin_two_of]
    dsimp only [m, v, d, a, c, b, y]
    nlinarith [hf_sq, show η = 1 - g by rfl]
  have h12S : 0 < 1 + 2 * S := by linarith
  have hsq12S : Real.sqrt (1 + 2 * S) ^ 2 = 1 + 2 * S := Real.sq_sqrt h12S.le
  have hsqrtB_sq : sqrtB * sqrtB = B := by
    dsimp only [sqrtB]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hcoeff : 1 / Real.sqrt (1 + 2 * S) * (1 / Real.sqrt (1 + 2 * S)) = 1 / (1 + 2 * S) := by
      rw [one_div_mul_one_div, ← sq, hsq12S]
    rw [hcoeff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, Fin.sum_univ_two]
    · have hm_v : m + v = 1 := by dsimp only [m, v, d, a, c, b, y]; ring
      have hdet' : m * v - f * f = S ^ 2 := by
        have := hdet; simp only [B, Matrix.det_fin_two_of] at this; linarith
      field_simp [h12S.ne']; nlinarith
    · have hm_v : m + v = 1 := by dsimp only [m, v, d, a, c, b, y]; ring
      field_simp [h12S.ne']; nlinarith
    · have hm_v : m + v = 1 := by dsimp only [m, v, d, a, c, b, y]; ring
      field_simp [h12S.ne']; nlinarith
    · have hm_v : m + v = 1 := by dsimp only [m, v, d, a, c, b, y]; ring
      have hdet' : m * v - f * f = S ^ 2 := by
        have := hdet; simp only [B, Matrix.det_fin_two_of] at this; linarith
      field_simp [h12S.ne']; nlinarith
  have hAB : (sqrtB * Z * sqrtB * Z).trace = affinityB g p x := by
    have hm_v : m + v = 1 := by dsimp only [m, v, d, a, c, b, y]; ring
    have hdet' : m * v - f * f = S ^ 2 := by
      have := hdet; simp only [B, Matrix.det_fin_two_of] at this; linarith
    have hnum : (m + S) ^ 2 + (v + S) ^ 2 - 2 * f ^ 2 = (1 + 2 * S) - 4 * f ^ 2 := by
      nlinarith [hm_v, hdet']
    have hf_eq : f ^ 2 = (1 - g) * x * (1 - x) := by dsimp only [η, y] at hf_sq; exact hf_sq
    set c0 := 1 / Real.sqrt (1 + 2 * S)
    have htr_M : ((B + S • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Z *
        (B + S • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Z).trace =
        (m + S) ^ 2 + (v + S) ^ 2 - 2 * f ^ 2 := by
      simp [B, Z, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hscale : (sqrtB * Z * sqrtB * Z).trace =
        c0 ^ 2 * ((B + S • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Z *
          (B + S • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Z).trace := by
      dsimp only [sqrtB]
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
        smul_smul, Matrix.trace_smul, smul_eq_mul, sq]
    rw [hscale, htr_M, hnum, hf_eq]
    dsimp only [c0, affinityB]
    change (1 / Real.sqrt (1 + 2 * S)) ^ 2 * (1 + 2 * S - 4 * ((1 - g) * x * (1 - x))) =
      1 - 4 * x * (1 - x) * (1 - g) / (1 + 2 * S)
    rw [div_pow, one_pow, hsq12S]
    field_simp [h12S.ne']
  exact ⟨htr, hdet, hsqrtB_sq, hAB⟩

/-- Cayley-Hamilton trace identity for any `2 × 2` real matrix: `tr(M²) = (tr M)² - 2 det M`. -/
private lemma trace_sq_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (M * M).trace = M.trace ^ 2 - 2 * M.det := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_two]
  ring

/-- Appendix B: environment affinity identity:
`a x v + c y m = S²`, `l - l² - S² = (g - 4 h) x y`, `B^{-1/2} √B = I`, and
`1 - 4 l + 4 tr((B^{-1/2} L)²) = A_E = 1 - 4 x (1 - x) (g + 2 h / S) / (1 + 2 S)`. -/
theorem appendixB_environment_affinity {g p x : ℝ}
    (hg0 : 0 < g) (hg1 : g < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hx0 : 0 < x) (hx1 : x < 1) :
    let y := 1 - x
    let η := 1 - g
    let P := p * (1 - p)
    let a := g * (1 - p)
    let b := 1 - a
    let c := g * p
    let d := 1 - c
    let h := g ^ 2 * P
    let m := d * y + a * x
    let v := c * y + b * x
    let f := Real.sqrt (η * x * y)
    let S := repS g p x
    let l := a * x + c * y
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![m, f; f, v]
    let L : Matrix (Fin 2) (Fin 2) ℝ := !![a * x, 0; 0, c * y]
    let sqrtB : Matrix (Fin 2) (Fin 2) ℝ := (1 / Real.sqrt (1 + 2 * S)) • (B + S • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    let invSqrtB : Matrix (Fin 2) (Fin 2) ℝ :=
      (1 / (S * Real.sqrt (1 + 2 * S))) • ((1 + S) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - B)
    a * x * v + c * y * m = S ^ 2 ∧
    l - l ^ 2 - S ^ 2 = (g - 4 * h) * x * y ∧
    invSqrtB * sqrtB = 1 ∧
    1 - 4 * l + 4 * ((invSqrtB * L) * (invSqrtB * L)).trace = affinityE g p x := by
  intro y η P a b c d h m v f S l B L sqrtB invSqrtB
  have hS0 : 0 < S := Real.sqrt_pos.mpr (by
    have h1 : 0 < g * (p * (1 - p)) := mul_pos hg0 (mul_pos hp0 (by linarith))
    have h2 : 0 ≤ g * (1 - g) * (x - p) ^ 2 := mul_nonneg (mul_nonneg hg0.le (by linarith)) (sq_nonneg _)
    linarith)
  have hS_sq : S ^ 2 = g * (p * (1 - p)) + g * (1 - g) * (x - p) ^ 2 :=
    Real.sq_sqrt (by
      have h1 : 0 < g * (p * (1 - p)) := mul_pos hg0 (mul_pos hp0 (by linarith))
      have h2 : 0 ≤ g * (1 - g) * (x - p) ^ 2 := mul_nonneg (mul_nonneg hg0.le (by linarith)) (sq_nonneg _)
      linarith)
  have hf_sq : f ^ 2 = η * x * y := Real.sq_sqrt (by
    dsimp only [η, y]; exact mul_nonneg (mul_nonneg (by linarith) hx0.le) (by linarith))
  have h12S : 0 < 1 + 2 * S := by linarith
  have hsq12S : Real.sqrt (1 + 2 * S) ^ 2 = 1 + 2 * S := Real.sq_sqrt h12S.le
  have haxv : a * x * v + c * y * m = S ^ 2 := by
    rw [hS_sq]; dsimp only [a, b, c, d, m, v, y]; ring
  have hl_id : l - l ^ 2 - S ^ 2 = (g - 4 * h) * x * y := by
    rw [hS_sq]; dsimp only [l, a, c, h, P, y]; ring
  have hm_v : m + v = 1 := by dsimp only [m, v, d, a, c, b, y]; ring
  have hdet' : m * v - f * f = S ^ 2 := by
    rw [hS_sq]; dsimp only [m, v, d, a, c, b, y]; nlinarith [hf_sq, show η = 1 - g by rfl]
  have hinv : invSqrtB * sqrtB = 1 := by
    dsimp only [invSqrtB, sqrtB]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp [hS0.ne', (Real.sqrt_pos.mpr h12S).ne']
      nlinarith [hsq12S, hm_v, hdet']
    · field_simp [hS0.ne', (Real.sqrt_pos.mpr h12S).ne']
      nlinarith [hm_v]
    · field_simp [hS0.ne', (Real.sqrt_pos.mpr h12S).ne']
      nlinarith [hm_v]
    · field_simp [hS0.ne', (Real.sqrt_pos.mpr h12S).ne']
      nlinarith [hsq12S, hm_v, hdet']
  have hAE : 1 - 4 * l + 4 * ((invSqrtB * L) * (invSqrtB * L)).trace = affinityE g p x := by
    -- Compute `tr((invSqrtB * L)^2)` explicitly: for any `2×2` matrix `M`, `tr(M^2) = (tr M)^2 - 2 det M`.
    have htrM : (invSqrtB * L).trace = (S + l) / Real.sqrt (1 + 2 * S) := by
      dsimp only [invSqrtB, L]
      simp only [B, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.sub_apply, Matrix.one_apply, Fin.sum_univ_two, smul_eq_mul,
        Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte, zero_ne_one, one_ne_zero]
      have hnum : (1 + S - m) * (a * x) + (1 + S - v) * (c * y) = S * (S + l) := by
        have hm1 : 1 - m = v := by linarith
        have hv1 : 1 - v = m := by linarith
        nlinarith [haxv, show l = a * x + c * y by rfl]
      field_simp [hS0.ne', (Real.sqrt_pos.mpr h12S).ne']
      nlinarith [hnum]
    have hdetM : (invSqrtB * L).det = h * x * y / S := by
      have hac : a * c = h := by dsimp only [a, c, h, P]; ring
      have hfac : (1 + S - m) * (1 + S - v) - f * f = S * (1 + 2 * S) := by
        linear_combination (1 + S) * (hm_v.symm) + hdet'
      have hdet_raw : (((1 + S) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - B) * L).det =
          ((1 + S - m) * (1 + S - v) - f * f) * (a * c) * x * y := by
        rw [Matrix.det_mul]
        simp [B, L, Matrix.det_fin_two]; ring
      dsimp only [invSqrtB]
      rw [Matrix.smul_mul, Matrix.det_smul, Fintype.card_fin, hdet_raw, hfac, hac]
      rw [div_pow, one_pow, mul_pow, hsq12S]
      field_simp [hS0.ne', h12S.ne']
    have htr2 : ((invSqrtB * L) * (invSqrtB * L)).trace =
        (invSqrtB * L).trace ^ 2 - 2 * (invSqrtB * L).det :=
      trace_sq_fin_two (invSqrtB * L)
    rw [htr2, htrM, hdetM]
    dsimp only [affinityE]
    rw [div_pow, hsq12S]
    have hstep : 1 - 4 * l + 4 * ((S + l) ^ 2 / (1 + 2 * S) - 2 * (h * x * y / S)) =
        1 - 4 * ((l - l ^ 2 - S ^ 2) / (1 + 2 * S) + 2 * h * x * y / S) := by
      field_simp [hS0.ne', h12S.ne']; ring
    rw [hstep, hl_id]
    have hy_eq : y = 1 - x := rfl
    have hh_eq : h = g ^ 2 * (p * (1 - p)) := rfl
    rw [hy_eq, hh_eq]
    change 1 - 4 * ((g - 4 * (g ^ 2 * (p * (1 - p)))) * x * (1 - x) / (1 + 2 * S) +
        2 * (g ^ 2 * (p * (1 - p))) * x * (1 - x) / S) =
      1 - 4 * x * (1 - x) * (g + 2 * (g ^ 2 * (p * (1 - p))) / S) / (1 + 2 * S)
    field_simp [hS0.ne', h12S.ne']; ring
  exact ⟨haxv, hl_id, hinv, hAE⟩

/-! ## Section 2: Receiver Upper Bound via Finite Jensen & Environment Classical Testing -/

/-- Receiver Jensen inequality step: for finite probability weights `w_k ≥ 0` with `∑ w_k = 1`
and positive ratios `r_k > 0`, `∑ w_k ln(r_k) ≤ 2 ln(∑ w_k √r_k)`. -/
theorem receiver_jensen_sqrt {ι : Type*} [Fintype ι] (w r : ι → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hr : ∀ i, 0 < r i) :
    ∑ i, w i * Real.log (r i) ≤ 2 * Real.log (∑ i, w i * Real.sqrt (r i)) := by
  have hS : 0 < ∑ i, w i * Real.sqrt (r i) := by
    have hne : ∃ i, 0 < w i := by
      by_contra hall; push Not at hall
      have : ∑ i, w i ≤ 0 := Finset.sum_nonpos fun i _ => hall i
      linarith
    obtain ⟨i0, hi0⟩ := hne
    have hle : w i0 * Real.sqrt (r i0) ≤ ∑ i, w i * Real.sqrt (r i) :=
      Finset.single_le_sum (fun i _ => mul_nonneg (hw0 i) (Real.sqrt_nonneg _)) (Finset.mem_univ i0)
    have hpos : 0 < w i0 * Real.sqrt (r i0) := mul_pos hi0 (Real.sqrt_pos.mpr (hr i0))
    linarith
  -- Use `ln(x) ≤ x - 1` applied to `x_i = √(r_i) / S` where `S = ∑ w_j √(r_j)`:
  set S := ∑ i, w i * Real.sqrt (r i)
  have hpt : ∀ i, w i * Real.log (r i) ≤ 2 * w i * (Real.log S + Real.sqrt (r i) / S - 1) := by
    intro i
    have hlog_eq : Real.log (r i) = 2 * Real.log (Real.sqrt (r i)) := by
      have := congrArg Real.log (Real.sq_sqrt (hr i).le).symm
      rw [Real.log_pow] at this
      push_cast at this; linarith
    have hratio : Real.log (Real.sqrt (r i)) - Real.log S = Real.log (Real.sqrt (r i) / S) :=
      (Real.log_div (Real.sqrt_pos.mpr (hr i)).ne' hS.ne').symm
    have hle : Real.log (Real.sqrt (r i) / S) ≤ Real.sqrt (r i) / S - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (Real.sqrt_pos.mpr (hr i)) hS)
    have h1 : Real.log (r i) ≤ 2 * (Real.log S + Real.sqrt (r i) / S - 1) := by linarith
    have := mul_le_mul_of_nonneg_left h1 (hw0 i)
    linarith
  calc ∑ i, w i * Real.log (r i)
      ≤ ∑ i, 2 * w i * (Real.log S + Real.sqrt (r i) / S - 1) := Finset.sum_le_sum fun i _ => hpt i
    _ = 2 * (Real.log S - 1) * (∑ i, w i) + (2 / S) * (∑ i, w i * Real.sqrt (r i)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        congr 1; ext i; ring
    _ = 2 * (Real.log S - 1) * 1 + (2 / S) * S := by rw [hw1]
    _ = 2 * Real.log S := by field_simp [hS.ne']; ring

/-- Elementary scalar step in the receiver bound: `ln(1 + t) ≤ t` for `t ≥ 0`. -/
theorem log_one_add_le_self {t : ℝ} (ht : 0 ≤ t) : Real.log (1 + t) ≤ t := by
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + t by linarith)
  linarith

/-- Equation `(eq:classical)` pointwise step: for any complex numbers `a, b` (representing
`⟨u, M v⟩` and `⟨u, (I - M) v⟩`) and nonnegative `λ, μ`,
`min(λ, μ) * ‖a + b‖² ≤ 2 μ ‖a‖² + 2 λ ‖b‖²`. -/
theorem classical_testing_pointwise (a b : ℂ) {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    min lam mu * ‖a + b‖ ^ 2 ≤ 2 * mu * ‖a‖ ^ 2 + 2 * lam * ‖b‖ ^ 2 := by
  have htri : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
    have h2 : 0 ≤ (‖a‖ - ‖b‖) ^ 2 := sq_nonneg _
    nlinarith [norm_nonneg (a + b), norm_nonneg a, norm_nonneg b]
  have h1 : min lam mu ≤ mu := min_le_right lam mu
  have h2 : min lam mu ≤ lam := min_le_left lam mu
  have h0 : 0 ≤ min lam mu := le_min hlam hmu
  nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖]

/-! ## Section 3: Even-Length Fourier Inversion Lower Bound -/

/-- Exact trigonometric lower bound: for all `θ : ℝ`, `1 - cos θ ≤ θ² / 2`. -/
lemma one_sub_cos_le_half_sq (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  have := Real.one_sub_sq_div_two_le_cos (x := θ)
  linarith

/-- Bernoulli's inequality: `(1 - t)^n ≥ 1 - n t` for `0 ≤ t ≤ 1`. -/
lemma one_sub_pow_ge (n : ℕ) {t : ℝ} (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - (n : ℝ) * t ≤ (1 - t) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [pow_succ]
    have h1 : 0 ≤ 1 - t := by linarith
    have h2 : (1 - (k : ℝ) * t) * (1 - t) ≤ (1 - t) ^ k * (1 - t) :=
      mul_le_mul_of_nonneg_right ih h1
    have h3 : 0 ≤ (k : ℝ) * t ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg t)
    nlinarith

/-- **Even-length Fourier inversion lower bound (Section IV):**
for every positive even `n = 2 m` (`n ≥ 2`) and every `α ∈ [0, 1]`,
`(1 / (2 π)) ∫_{-π}^{π} (1 - α (1 - cos θ))^n dθ ≥ 5 / (6 π √n) > 1 / (4 √n)`. -/
theorem even_fourier_zero_sum_lower_bound {n : ℕ} (hn_pos : 0 < n) (hn_even : Even n)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    1 / (4 * Real.sqrt n) < 5 / (6 * Real.pi * Real.sqrt n) ∧
    5 / (6 * Real.pi * Real.sqrt n) ≤
      (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, (1 - α * (1 - Real.cos θ)) ^ n := by
  obtain ⟨m, rfl⟩ := hn_even
  set N : ℕ := m + m
  have hN_ge : (2 : ℝ) ≤ (N : ℝ) := by
    have : 2 ≤ N := by omega
    exact_mod_cast this
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hsqN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hpi_gt : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 10 / 3 := by
    have := Real.pi_lt_d2
    linarith
  have hconst_lt : 1 / (4 * Real.sqrt (N : ℝ)) < 5 / (6 * Real.pi * Real.sqrt (N : ℝ)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine ⟨hconst_lt, ?_⟩
  set δ : ℝ := 1 / Real.sqrt (N : ℝ)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le_one : δ ≤ 1 := by
    dsimp only [δ]
    rw [div_le_one hsqN, Real.le_sqrt (by norm_num) hN_pos.le]
    linarith
  have hδ_le_pi : δ ≤ Real.pi := by linarith [Real.two_le_pi]
  let f : ℝ → ℝ := fun θ => (1 - α * (1 - Real.cos θ)) ^ N
  have hf_cont : Continuous f := by
    dsimp only [f]; fun_prop
  have hf_nonneg : ∀ θ : ℝ, 0 ≤ f θ := by
    intro θ
    dsimp only [f, N]
    rw [← two_mul, pow_mul]
    exact pow_nonneg (sq_nonneg _) m
  -- Step 1: Restrict `∫_{-π}^{π} f` to `∫_{-δ}^{δ} f` since `f ≥ 0` everywhere.
  have hsplit : ∫ θ in (-δ)..δ, f θ ≤ ∫ θ in (-Real.pi)..Real.pi, f θ := by
    have h1 : (∫ θ in (-Real.pi)..(-δ), f θ) + (∫ θ in (-δ)..δ, f θ) = ∫ θ in (-Real.pi)..δ, f θ :=
      intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (μ := volume) (-Real.pi) (-δ))
        (hf_cont.intervalIntegrable (μ := volume) (-δ) δ)
    have h2 : (∫ θ in (-Real.pi)..δ, f θ) + (∫ θ in δ..Real.pi, f θ) = ∫ θ in (-Real.pi)..Real.pi, f θ :=
      intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (μ := volume) (-Real.pi) δ)
        (hf_cont.intervalIntegrable (μ := volume) δ Real.pi)
    have hleft : 0 ≤ ∫ θ in (-Real.pi)..(-δ), f θ :=
      intervalIntegral.integral_nonneg (by linarith) fun θ _ => hf_nonneg θ
    have hright : 0 ≤ ∫ θ in δ..Real.pi, f θ :=
      intervalIntegral.integral_nonneg hδ_le_pi fun θ _ => hf_nonneg θ
    linarith
  -- Step 2: On `[-δ, δ]`, `f θ ≥ 1 - (N : ℝ) * θ² / 2`.
  have hpt : ∀ θ ∈ Icc (-δ) δ, 1 - (N : ℝ) * θ ^ 2 / 2 ≤ f θ := by
    intro θ hθ
    have hθ_sq : θ ^ 2 ≤ δ ^ 2 := by
      have : |θ| ≤ δ := abs_le.mpr ⟨hθ.1, hθ.2⟩
      nlinarith [abs_nonneg θ, sq_abs θ]
    have hδ_sq : δ ^ 2 = 1 / (N : ℝ) := by
      dsimp only [δ]; rw [div_pow, one_pow, Real.sq_sqrt hN_pos.le]
    have hhalf_le : θ ^ 2 / 2 ≤ 1 / 2 := by
      rw [hδ_sq] at hθ_sq
      have : 1 / (N : ℝ) ≤ 1 := by rw [div_le_one hN_pos]; linarith
      linarith
    have h1 : 1 - α * (1 - Real.cos θ) ≥ 1 - θ ^ 2 / 2 := by
      have hcos := one_sub_cos_le_half_sq θ
      have h0 : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
      nlinarith
    have h2 : (1 - θ ^ 2 / 2) ^ N ≤ f θ :=
      pow_le_pow_left₀ (by linarith) h1 N
    have h3 : 1 - (N : ℝ) * (θ ^ 2 / 2) ≤ (1 - θ ^ 2 / 2) ^ N :=
      one_sub_pow_ge N (by positivity) (by linarith)
    linarith
  have hpoly_le : ∫ θ in (-δ)..δ, (1 - (N : ℝ) * θ ^ 2 / 2) ≤ ∫ θ in (-δ)..δ, f θ := by
    apply intervalIntegral.integral_mono_on (by linarith)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (hf_cont.intervalIntegrable _ _)
    exact hpt
  -- Step 3: Exact integral `∫_{-δ}^{δ} (1 - N θ² / 2) dθ = 5 δ / 3`.
  have hpoly_val : ∫ θ in (-δ)..δ, (1 - (N : ℝ) * θ ^ 2 / 2) = 5 * δ / 3 := by
    have hF : ∀ θ ∈ uIcc (-δ) δ,
        HasDerivAt (fun x : ℝ => x - (N : ℝ) * x ^ 3 / 6) (1 - (N : ℝ) * θ ^ 2 / 2) θ := by
      intro θ _
      have hd1 : HasDerivAt (fun x : ℝ => (N : ℝ) * x ^ 3 / 6) ((N : ℝ) * θ ^ 2 / 2) θ := by
        have h := ((hasDerivAt_pow 3 θ).const_mul (N : ℝ)).div_const 6
        convert h using 1; norm_num; ring
      exact (hasDerivAt_id θ).sub hd1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hδ_sq : δ ^ 2 = 1 / (N : ℝ) := by
      dsimp only [δ]; rw [div_pow, one_pow, Real.sq_sqrt hN_pos.le]
    have hN_δ3 : (N : ℝ) * δ ^ 3 = δ := by
      calc (N : ℝ) * δ ^ 3 = (N : ℝ) * δ ^ 2 * δ := by ring
        _ = (N : ℝ) * (1 / (N : ℝ)) * δ := by rw [hδ_sq]
        _ = δ := by field_simp [hN_pos.ne']
    nlinarith [show (-δ) ^ 3 = -(δ ^ 3) by ring]
  have hfinal : (1 / (2 * Real.pi)) * (5 * δ / 3) = 5 / (6 * Real.pi * Real.sqrt (N : ℝ)) := by
    dsimp only [δ]; field_simp [hpi_gt.ne', hsqN.ne']; ring
  rw [← hfinal]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-! ## Section 4: Theorem 3 (`thm:rep`) Positivity Criterion & `K > 5` Bound -/

/-- Exact equivalence for the repetition affinity ordering:
for `0 < g < 1`, `0 < p < 1`, `0 < x < 1`, `A_B < A_E ↔ 2 h < (1 - 2 g) S`. -/
theorem affinityB_lt_affinityE_iff {g p x : ℝ}
    (hg0 : 0 < g) (hg1 : g < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hx0 : 0 < x) (hx1 : x < 1) :
    affinityB g p x < affinityE g p x ↔
      2 * (g ^ 2 * (p * (1 - p))) < (1 - 2 * g) * repS g p x := by
  have hS0 : 0 < repS g p x := Real.sqrt_pos.mpr (by
    have h1 : 0 < g * (p * (1 - p)) := mul_pos hg0 (mul_pos hp0 (by linarith))
    have h2 : 0 ≤ g * (1 - g) * (x - p) ^ 2 := mul_nonneg (mul_nonneg hg0.le (by linarith)) (sq_nonneg _)
    linarith)
  have h12S : 0 < 1 + 2 * repS g p x := by linarith
  have h4x : 0 < 4 * x * (1 - x) := by nlinarith
  unfold affinityB affinityE
  constructor
  · intro hlt
    have h1 : 4 * x * (1 - x) * (g + 2 * (g ^ 2 * (p * (1 - p))) / repS g p x) / (1 + 2 * repS g p x) <
        4 * x * (1 - x) * (1 - g) / (1 + 2 * repS g p x) := by linarith
    have h2 : g + 2 * (g ^ 2 * (p * (1 - p))) / repS g p x < 1 - g := by
      have := (div_lt_div_iff_of_pos_right h12S).mp h1
      exact (mul_lt_mul_iff_right₀ h4x).mp this
    have h3 : 2 * (g ^ 2 * (p * (1 - p))) / repS g p x < 1 - 2 * g := by linarith
    exact (div_lt_iff₀ hS0).mp h3
  · intro hlt
    have h3 : 2 * (g ^ 2 * (p * (1 - p))) / repS g p x < 1 - 2 * g := (div_lt_iff₀ hS0).mpr hlt
    have h2 : g + 2 * (g ^ 2 * (p * (1 - p))) / repS g p x < 1 - g := by linarith
    have h1 : 4 * x * (1 - x) * (g + 2 * (g ^ 2 * (p * (1 - p))) / repS g p x) / (1 + 2 * repS g p x) <
        4 * x * (1 - x) * (1 - g) / (1 + 2 * repS g p x) :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h2 h4x) h12S
    linarith

/-- Whenever `(1 - 2 g) √(a (1 - a)) > 2 h`, there exist `x ∈ (0, 1)` and a positive even `n`
such that the repetition lower bound `A_E(x)^n / (16 √n) - A_B(x)^n` is strictly positive! -/
theorem exists_positive_repetition_witness {g p : ℝ}
    (hg0 : 0 < g) (hg1 : g < 1 / 2) (hp0 : 0 < p) (hp1 : p < 1)
    (hcrit : 2 * (g ^ 2 * (p * (1 - p))) < (1 - 2 * g) * Real.sqrt (g * (1 - p) * (1 - g * (1 - p)))) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ 0 < affinityE g p x ∧ affinityB g p x < affinityE g p x ∧
      ∃ n : ℕ, 0 < n ∧ Even n ∧ 0 < affinityE g p x ^ n / (16 * Real.sqrt n) - affinityB g p x ^ n := by
  -- As `x → 1⁻`, `repS g p x → √(a (1 - a))`, where `a = g (1 - p)`.
  have hS_at_1 : repS g p 1 = Real.sqrt (g * (1 - p) * (1 - g * (1 - p))) := by
    unfold repS
    congr 1; ring
  have hcont : Continuous (fun x => (1 - 2 * g) * repS g p x) := by
    unfold repS; fun_prop
  have hlim : Tendsto (fun x => (1 - 2 * g) * repS g p x) (𝓝 1)
      (𝓝 ((1 - 2 * g) * Real.sqrt (g * (1 - p) * (1 - g * (1 - p))))) := by
    rw [← hS_at_1]; exact hcont.continuousAt
  have hev : ∀ᶠ x in 𝓝 (1 : ℝ), 2 * (g ^ 2 * (p * (1 - p))) < (1 - 2 * g) * repS g p x :=
    hlim.eventually (Ioi_mem_nhds hcrit)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  -- Pick `x = max (1/2) (1 - δ / 2) ∈ (0, 1)` so `|x - 1| < δ` AND `x` is close enough to 1 that `A_E > 0`
  -- Actually `A_B ≥ 0` for all `x ∈ (0, 1)` since `4 x (1 - x) ≤ 1` and `1 - g < 1 < 1 + 2 S`!
  set x := max (1 / 2 : ℝ) (1 - δ / 2)
  have hx0 : 0 < x := by dsimp only [x]; positivity
  have hx1 : x < 1 := by
    dsimp only [x]; exact max_lt (by norm_num) (by linarith)
  have hdist : dist x 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    have : 1 - δ / 2 ≤ x := le_max_right _ _
    linarith
  have hS_crit : 2 * (g ^ 2 * (p * (1 - p))) < (1 - 2 * g) * repS g p x := hball hdist
  have hAB_lt_AE : affinityB g p x < affinityE g p x :=
    (affinityB_lt_affinityE_iff hg0 (by linarith) hp0 hp1 hx0 hx1).mpr hS_crit
  have hAB_pos : 0 < affinityB g p x := by
    unfold affinityB
    have hS0 : 0 < repS g p x := Real.sqrt_pos.mpr (by
      have h1 : 0 < g * (p * (1 - p)) := mul_pos hg0 (mul_pos hp0 (by linarith))
      have h2 : 0 ≤ g * (1 - g) * (x - p) ^ 2 := mul_nonneg (mul_nonneg hg0.le (by linarith)) (sq_nonneg _)
      linarith)
    have h4x : 4 * x * (1 - x) ≤ 1 := by nlinarith [sq_nonneg (2 * x - 1)]
    have hden : 0 < 1 + 2 * repS g p x := by linarith
    have hlt : 4 * x * (1 - x) * (1 - g) / (1 + 2 * repS g p x) < 1 := by
      rw [div_lt_one hden]; nlinarith
    linarith
  have hAE_pos : 0 < affinityE g p x := by linarith
  -- Now `r = A_B / A_E ∈ (0, 1)`, so `16 √n * r^n → 0` as `n → ∞`, hence `< 1` for some even `n = 2 m`!
  set r := affinityB g p x / affinityE g p x
  have hr0 : 0 < r := div_pos hAB_pos hAE_pos
  have hr1 : r < 1 := (div_lt_one hAE_pos).mpr hAB_lt_AE
  -- Elementary bound: `r = 1 / (1 + c)` with `c = (1 - r) / r > 0`, so `(1 + c)^n ≥ 1 + n c + n(n-1)/2 c^2 ≥ n c^2 / 2`...
  -- Even simpler: `r^n ≤ 1 / (1 + n * c)` where `c = (1 - r) / r > 0`, so `16 √n * r^n ≤ 16 √n / (n c) = 16 / (c √n) < 1`
  -- for `n > (16 / c)^2`!
  set c := (1 - r) / r
  have hc0 : 0 < c := div_pos (by linarith) hr0
  have h1c : 1 + c = r⁻¹ := by dsimp only [c]; field_simp [hr0.ne']; ring
  obtain ⟨m, hm⟩ := exists_nat_gt ((16 / c) ^ 2 + 1)
  set n := 2 * (m + 1)
  have hn_pos : 0 < n := by omega
  have hn_even : Even n := ⟨m + 1, by omega⟩
  have hn_gt : (16 / c) ^ 2 < (n : ℝ) := by
    have : (m : ℝ) + 1 < (n : ℝ) := by
      have : m + 1 < n := by omega
      exact_mod_cast this
    linarith
  have h16_lt : 16 * Real.sqrt (n : ℝ) < (n : ℝ) * c := by
    have hsq : 16 / c < Real.sqrt (n : ℝ) := by
      rw [Real.lt_sqrt (by positivity)]; exact hn_gt
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have h1 : 16 < c * Real.sqrt (n : ℝ) := by
      have := (div_lt_iff₀ hc0).mp hsq; linarith
    have h2 : 16 * Real.sqrt (n : ℝ) < c * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by nlinarith
    rw [Real.mul_self_sqrt (Nat.cast_nonneg n)] at h2
    linarith
  have hbern : 1 + (n : ℝ) * c ≤ (1 + c) ^ n := by
    have := one_add_mul_le_pow (a := c) (by linarith : (-2 : ℝ) ≤ c) n
    linarith
  have hr_pow : r ^ n ≤ 1 / ((n : ℝ) * c) := by
    have hpos_nc : 0 < (n : ℝ) * c := mul_pos (Nat.cast_pos.mpr hn_pos) hc0
    have hinv : (r ^ n)⁻¹ = (1 + c) ^ n := by rw [← inv_pow, ← h1c]
    rw [le_div_iff₀ hpos_nc]
    have h1 : (n : ℝ) * c ≤ (1 + c) ^ n := by linarith
    rw [← hinv] at h1
    have hrn_pos : 0 < r ^ n := pow_pos hr0 n
    have := mul_le_mul_of_nonneg_left h1 hrn_pos.le
    rw [mul_inv_cancel₀ hrn_pos.ne'] at this
    linarith
  have h16_r_lt : 16 * Real.sqrt (n : ℝ) * r ^ n < 1 := by
    have hpos_nc : 0 < (n : ℝ) * c := mul_pos (Nat.cast_pos.mpr hn_pos) hc0
    have h1 : 16 * Real.sqrt (n : ℝ) * r ^ n ≤ 16 * Real.sqrt (n : ℝ) * (1 / ((n : ℝ) * c)) :=
      mul_le_mul_of_nonneg_left hr_pow (by positivity)
    have h2 : 16 * Real.sqrt (n : ℝ) * (1 / ((n : ℝ) * c)) < 1 := by
      rw [mul_one_div, div_lt_one hpos_nc]; exact h16_lt
    linarith
  have hrep_pos : 0 < affinityE g p x ^ n / (16 * Real.sqrt (n : ℝ)) - affinityB g p x ^ n := by
    have hden : 0 < 16 * Real.sqrt (n : ℝ) := mul_pos (by norm_num) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos))
    have hAE_n : 0 < affinityE g p x ^ n := pow_pos hAE_pos n
    have hAB_eq : affinityB g p x ^ n = r ^ n * affinityE g p x ^ n := by
      dsimp only [r]; rw [div_pow, div_mul_cancel₀ _ hAE_n.ne']
    rw [hAB_eq, sub_pos, lt_div_iff₀ hden]
    nlinarith
  exact ⟨x, hx0, hx1, hAE_pos, hAB_lt_AE, n, hn_pos, hn_even, hrep_pos⟩

/-- Theorem 4 link: for every `0 < p ≤ 1/2` and `0 < g < g_5(p)` (i.e. `K > 5`),
the repetition positivity condition `(1 - 2 g) √(a (1 - a)) > 2 h` holds! -/
theorem K_gt_five_implies_rep_criterion {g p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hg0 : 0 < g) (hg_lt : g < gOfK 5 p) :
    2 * (g ^ 2 * (p * (1 - p))) < (1 - 2 * g) * Real.sqrt (g * (1 - p) * (1 - g * (1 - p))) := by
  have hP0 : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  have hP_le : p * (1 - p) ≤ 1 / 4 := by nlinarith
  have hg5_lt_half : gOfK 5 p < 1 / 2 := by
    unfold gOfK
    have hR : 1 < Real.sqrt (1 + 5 * (p * (1 - p))) := by rw [Real.lt_sqrt (by norm_num)]; linarith
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hg5_ge : 2 / 5 ≤ gOfK 5 p := by
    unfold gOfK
    have hR : Real.sqrt (1 + 5 * (p * (1 - p))) ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hg_lt_half : g < 1 / 2 := by linarith
  -- At `g < g_5(p)`, `Kparam g p > 5` since `Kparam · p` is strictly decreasing in `g ∈ (0, 1/2)`.
  have hK_gt5 : 5 < Kparam g p := by
    rw [← Kparam_gOfK (by norm_num : (0 : ℝ) < 5) hp0 (by linarith)]
    unfold Kparam
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hg5_pos : 0 < gOfK 5 p := by linarith
    -- `(1 - 2 g_5) * g^2 < (1 - 2 g) * g_5^2` since `0 < g < g_5 < 1/2`
    have hdiff : (1 - 2 * g) * gOfK 5 p ^ 2 - (1 - 2 * gOfK 5 p) * g ^ 2 =
        (gOfK 5 p - g) * (gOfK 5 p + g - 2 * g * gOfK 5 p) := by ring
    have hpos : 0 < (gOfK 5 p - g) * (gOfK 5 p + g - 2 * g * gOfK 5 p) :=
      mul_pos (by linarith) (by nlinarith)
    nlinarith
  -- Now `2 h < (1 - 2 g) √(a (1 - a))` iff `2 < K √(a (1 - a))`!
  -- And `K √(a (1 - a)) = ((1 - 2 g) / g^2) * √(g(1-p)(1 - g(1-p))) / P = (1/g - 2) * √((1-p)(1/g - 1 + p)) / P`!
  -- Since `1/g > 1/g_5(p)`, BOTH `1/g - 2 > 1/g_5 - 2 > 0` AND `1/g - 1 + p > 1/g_5 - 1 + p > 0`!
  -- So `K √(a(1-a)) > 5 √(a_5 (1 - a_5))` where `a_5 = g_5(p) (1 - p) ∈ [1/5, 1/2)`!
  -- And for `a_5 ∈ [1/5, 1/2]`, `a_5 (1 - a_5) ≥ (1/5)(4/5) = 4/25`, so `5 √(a_5(1-a_5)) ≥ 5 * (2/5) = 2`!
  set g5 := gOfK 5 p
  have hg5_pos : 0 < g5 := by linarith
  set a5 := g5 * (1 - p)
  have ha5_lo : 1 / 5 ≤ a5 := by dsimp only [a5]; nlinarith
  have ha5_hi : a5 < 1 / 2 := by dsimp only [a5]; nlinarith
  have ha5_prod : 4 / 25 ≤ a5 * (1 - a5) := by nlinarith
  have h5_sqrt : 2 ≤ 5 * Real.sqrt (a5 * (1 - a5)) := by
    have : 2 / 5 ≤ Real.sqrt (a5 * (1 - a5)) := by
      rw [Real.le_sqrt (by norm_num) (by nlinarith)]; linarith
    linarith
  -- Compare `(1/g - 2)^2 * (1-p) * (1/g - 1 + p)` with `(1/g5 - 2)^2 * (1-p) * (1/g5 - 1 + p)`:
  have hinv_lt : 1 / g5 < 1 / g := one_div_lt_one_div_of_lt hg0 hg_lt
  have hterm1 : 0 < 1 / g5 - 2 := by
    have : 2 < 1 / g5 := by rw [lt_div_iff₀ hg5_pos]; linarith
    linarith
  have hterm2 : 0 < 1 / g5 - 1 + p := by linarith
  have hprod_lt : (1 / g5 - 2) ^ 2 * ((1 - p) * (1 / g5 - 1 + p)) <
      (1 / g - 2) ^ 2 * ((1 - p) * (1 / g - 1 + p)) := by
    have h1 : (1 / g5 - 2) ^ 2 < (1 / g - 2) ^ 2 := by nlinarith
    have h2 : (1 - p) * (1 / g5 - 1 + p) < (1 - p) * (1 / g - 1 + p) := by nlinarith
    have h3 : 0 < (1 - p) * (1 / g5 - 1 + p) := mul_pos (by linarith) hterm2
    exact mul_lt_mul h1 h2.le h3 (sq_nonneg _)
  -- Rewrite in terms of `g` and `g5`:
  have hK5_eq : (1 - 2 * g5) / (g5 ^ 2 * (p * (1 - p))) = 5 :=
    Kparam_gOfK (by norm_num : (0 : ℝ) < 5) hp0 (by linarith)
  have hsq_lhs : (2 * (p * (1 - p))) ^ 2 ≤ (1 / g5 - 2) ^ 2 * ((1 - p) * (1 / g5 - 1 + p)) := by
    have h1 : (1 / g5 - 2) ^ 2 * ((1 - p) * (1 / g5 - 1 + p)) =
        ((1 - 2 * g5) / g5 ^ 2) ^ 2 * (a5 * (1 - a5)) := by
      dsimp only [a5]; field_simp [hg5_pos.ne']; ring
    have h2 : (1 - 2 * g5) / g5 ^ 2 = 5 * (p * (1 - p)) := by
      have := (div_eq_iff (mul_pos (sq_pos_of_pos hg5_pos) hP0).ne').mp hK5_eq
      field_simp [hg5_pos.ne']; linarith
    rw [h1, h2]
    nlinarith [ha5_prod, sq_nonneg (p * (1 - p))]
  have hsq_rhs : (1 / g - 2) ^ 2 * ((1 - p) * (1 / g - 1 + p)) =
      ((1 - 2 * g) / g ^ 2) ^ 2 * (g * (1 - p) * (1 - g * (1 - p))) := by
    field_simp [hg0.ne']; ring
  have hfinal_sq : (2 * (g ^ 2 * (p * (1 - p)))) ^ 2 <
      ((1 - 2 * g) * Real.sqrt (g * (1 - p) * (1 - g * (1 - p)))) ^ 2 := by
    have harg : 0 ≤ g * (1 - p) * (1 - g * (1 - p)) :=
      mul_nonneg (mul_nonneg hg0.le (by linarith)) (by nlinarith)
    have hR_sq : ((1 - 2 * g) * Real.sqrt (g * (1 - p) * (1 - g * (1 - p)))) ^ 2 =
        (1 - 2 * g) ^ 2 * (g * (1 - p) * (1 - g * (1 - p))) := by
      rw [mul_pow, Real.sq_sqrt harg]
    rw [hR_sq]
    have hlt_main : (2 * (p * (1 - p))) ^ 2 < ((1 - 2 * g) / g ^ 2) ^ 2 * (g * (1 - p) * (1 - g * (1 - p))) := by
      linarith
    have hg4 : 0 < (g ^ 2) ^ 2 := by positivity
    have := mul_lt_mul_of_pos_left hlt_main hg4
    have hL : (g ^ 2) ^ 2 * (2 * (p * (1 - p))) ^ 2 = (2 * (g ^ 2 * (p * (1 - p)))) ^ 2 := by ring
    have hR : (g ^ 2) ^ 2 * (((1 - 2 * g) / g ^ 2) ^ 2 * (g * (1 - p) * (1 - g * (1 - p)))) =
        (1 - 2 * g) ^ 2 * (g * (1 - p) * (1 - g * (1 - p))) := by
      field_simp [hg0.ne']
    linarith
  nlinarith [mul_nonneg (show 0 ≤ 1 - 2 * g by linarith)
    (Real.sqrt_nonneg (g * (1 - p) * (1 - g * (1 - p))))]

end InfoTheory.PaperProofs.ThermalDampingSeparationSupport.RepetitionBound
