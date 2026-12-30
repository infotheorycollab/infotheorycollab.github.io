import InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBoundsSupport.Basic
import InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBoundsSupport.Duality
import InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBoundsSupport.Schmidt
import InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBoundsSupport.TwoSpike
import InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBoundsSupport.PovmReduction

/-!
# Fourier-Balanced Bound in Qutrit–Qudit Systems (`C^3 ⊗ C^n`) and Ravi–Schur Inequality

This file formalizes:
1. **Appendix A (`app:ravi`)**: Schur's degree-three inequality `schur_deg3` and the 6-subcase
   Ravi–Schur polynomial inequality `ravi_schur_ineq`.
2. **Theorem 2(a) (`thm:qutrit`)**: Sharp balanced `2×2` POVM triple bound
   `∑_{i<j} λ_max(M_i M_j) ≤ 17/36` and equality witness `diag(2/3, 0), diag(1/6, 1/2), diag(1/6, 1/2)`.
3. **Theorem 2(b)**: `μ_1^-(W) + μ_2^-(W) ≤ (√51 / 9) Tr(W) ≤ 0.793493 Tr(W)` for all `W ∈ W_{3,n}` (`n ≥ 3`).
4. **Theorem 2(c)**: `λ_FB^{(3,n)} ∈ AS_{3,n}` for all `n ≥ 3` and the `3×3` certified scalar
   benchmarks (`λ_1 + λ_2 ≥ 0.392387`, `Tr(ρ^2) ≥ 0.129725 > 1/8`).
-/

namespace InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBounds

open scoped Matrix ComplexOrder BigOperators
open Matrix

section AppendixA

/-- **Schur's Degree-Three Inequality (Eq. `eq:schur`):**
    For all `u, v, w ≥ 0`, `(u + v + w)^3 - 4(u + v + w)(uv + uw + vw) + 9uvw ≥ 0`. -/
theorem schur_deg3 {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ (u + v + w) ^ 3 - 4 * (u + v + w) * (u * v + u * w + v * w) + 9 * u * v * w := by
  have hord : ∀ a b c : ℝ, 0 ≤ c → c ≤ b → b ≤ a →
      0 ≤ (a + b + c) ^ 3 - 4 * (a + b + c) * (a * b + a * c + b * c) + 9 * a * b * c := by
    intro a b c hc hcb hba
    have hid : (a + b + c) ^ 3 - 4 * (a + b + c) * (a * b + a * c + b * c) + 9 * a * b * c =
        (a - b) ^ 2 * (a + b - c) + c * (a - c) * (b - c) := by ring
    rw [hid]
    have h1 : 0 ≤ (a - b) ^ 2 * (a + b - c) := mul_nonneg (sq_nonneg _) (by linarith)
    have h2 : 0 ≤ c * (a - c) * (b - c) := mul_nonneg (mul_nonneg hc (by linarith)) (by linarith)
    linarith
  rcases le_total u v with huv | hvu
  · rcases le_total v w with hvw | hwv
    · have h := hord w v u hu huv hvw; linarith
    · rcases le_total u w with huw | hwu
      · have h := hord v w u hu huw hwv; linarith
      · have h := hord v u w hw hwu huv; linarith
  · rcases le_total u w with huw | hwu
    · have h := hord w u v hv hvu huw; linarith
    · rcases le_total v w with hvw | hwv
      · have h := hord u w v hv hvw hwu; linarith
      · have h := hord u v w hw hwv hvu; linarith

set_option maxHeartbeats 400000 in
/-- **Appendix A (`app:ravi`, Ravi–Schur Inequality):**
    For `x, y, z ≥ 0` with `x + y, x + z, y + z ≤ 1`, writing `e_1 = x + y + z`,
    `e_2 = xy + xz + yz`, `e_3 = xyz`, we have
    `P(x, y, z) = (e_1 - 1)^2 + 1/4 - e_2 + 6 e_1 e_3 ≥ 0`. -/
theorem ravi_schur_ineq {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hxy : x + y ≤ 1) (hxz : x + z ≤ 1) (hyz : y + z ≤ 1) :
    0 ≤ ((x + y + z) - 1) ^ 2 + 1 / 4 - (x * y + x * z + y * z) +
      6 * (x + y + z) * (x * y * z) := by
  set e₁ : ℝ := x + y + z
  set e₂ : ℝ := x * y + x * z + y * z
  set e₃ : ℝ := x * y * z
  have he1_nn : 0 ≤ e₁ := by dsimp [e₁]; linarith
  have he2_nn : 0 ≤ e₂ := by dsimp [e₂]; nlinarith
  have he3_nn : 0 ≤ e₃ := by dsimp [e₃]; positivity
  by_cases hcase1 : e₁ ≤ 1
  · -- Case 1: 0 ≤ e₁ ≤ 1
    by_cases h1a : e₂ ≤ e₁ ^ 2 / 4
    · -- Subcase 1a
      have hprod : 0 ≤ (1 - e₁) * (5 - 3 * e₁) := mul_nonneg (by linarith) (by linarith)
      nlinarith [mul_nonneg he1_nn he3_nn]
    · push Not at h1a
      by_cases h1b : e₁ ^ 2 ≤ 3 / 8
      · -- Subcase 1b: e₂ ≤ e₁^2 / 3 and e₁ ≤ √(3/8) < 3/4
        have he2_le : 3 * e₂ ≤ e₁ ^ 2 := by
          have : e₁ ^ 2 - 3 * e₂ = ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 2 := by
            dsimp [e₁, e₂]; ring
          nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
        have he1_lt : e₁ ≤ 3 / 4 := by nlinarith
        nlinarith [mul_nonneg he1_nn he3_nn]
      · -- Subcase 1c: e₂ > e₁^2 / 4 and 3/8 < e₁^2 ≤ 1
        push Not at h1b
        have hsch := schur_deg3 hx hy hz
        have h6 : 2 / 3 * e₁ ^ 2 * (4 * e₂ - e₁ ^ 2) ≤ 6 * e₁ * e₃ := by
          have : 6 * e₁ * e₃ - 2 / 3 * e₁ ^ 2 * (4 * e₂ - e₁ ^ 2) =
              (2 / 3) * e₁ * ((x + y + z) ^ 3 - 4 * (x + y + z) * (x * y + x * z + y * z) +
                9 * x * y * z) := by
            dsimp [e₁, e₂, e₃]; ring
          nlinarith
        have hcoef : 0 ≤ 8 / 3 * e₁ ^ 2 - 1 := by linarith
        have hprod : 0 ≤ (1 - e₁) * (5 - 3 * e₁) := mul_nonneg (by linarith) (by linarith)
        have hstep : 0 ≤ (8 / 3 * e₁ ^ 2 - 1) * (e₂ - e₁ ^ 2 / 4) :=
          mul_nonneg hcoef (by linarith)
        nlinarith
  · -- Case 2: 1 < e₁ ≤ 3/2
    push Not at hcase1
    set t : ℝ := e₁ - 1
    have ht_pos : 0 < t := by dsimp [t]; linarith
    have ht_le : t ≤ 1 / 2 := by dsimp [t, e₁]; linarith
    set a : ℝ := x - t
    set b : ℝ := y - t
    set c : ℝ := z - t
    have ha : 0 ≤ a := by dsimp [a, t, e₁]; linarith
    have hb : 0 ≤ b := by dsimp [b, t, e₁]; linarith
    have hc : 0 ≤ c := by dsimp [c, t, e₁]; linarith
    set s₁ : ℝ := a + b + c
    set s₂ : ℝ := a * b + a * c + b * c
    set s₃ : ℝ := a * b * c
    have hs1_eq : s₁ = 1 - 2 * t := by dsimp [s₁, a, b, c, t, e₁]; ring
    have hs2_nn : 0 ≤ s₂ := by dsimp [s₂]; nlinarith
    have hs3_nn : 0 ≤ s₃ := by dsimp [s₃]; positivity
    have hP_eq : (e₁ - 1) ^ 2 + 1 / 4 - e₂ + 6 * e₁ * e₃ =
        (1 / 4 - 2 * t + 8 * t ^ 2 - 6 * t ^ 4) + (6 * t * (1 + t) - 1) * s₂ + 6 * (1 + t) * s₃ := by
      have hx' : x = t + a := by dsimp [a]; ring
      have hy' : y = t + b := by dsimp [b]; ring
      have hz' : z = t + c := by dsimp [c]; ring
      have he1' : e₁ = 1 + t := by dsimp [t]; ring
      have habc : a + b + c = 1 - 2 * t := hs1_eq
      dsimp [e₂, e₃, s₂, s₃]
      rw [he1', hx', hy', hz']
      linear_combination (6 * t ^ 2 + 6 * t - 1) * (2 * t) * habc +
        (6 * t ^ 2 + 6 * t ^ 3 - 2 * t) * (a + b + c - (1 - 2 * t))
    rw [hP_eq]
    by_cases h2a : 1 ≤ 6 * t * (1 + t)
    · -- Subcase 2a
      have hf : 0 ≤ 1 / 4 - 2 * t + 8 * t ^ 2 - 6 * t ^ 4 := by
        have hid : 1 / 4 - 2 * t + 8 * t ^ 2 - 6 * t ^ 4 =
            (2 * t - 1 / 2) ^ 2 + 2 * t ^ 2 * (2 - 3 * t ^ 2) := by ring
        rw [hid]
        have h23 : 0 ≤ 2 - 3 * t ^ 2 := by nlinarith
        nlinarith [sq_nonneg (2 * t - 1 / 2), sq_nonneg t]
      have hterm1 : 0 ≤ (6 * t * (1 + t) - 1) * s₂ := mul_nonneg (by linarith) hs2_nn
      have hterm2 : 0 ≤ 6 * (1 + t) * s₃ := mul_nonneg (by linarith) hs3_nn
      linarith
    · push Not at h2a
      by_cases h2b : s₂ ≤ s₁ ^ 2 / 4
      · -- Subcase 2b
        have hterm1 : -(1 - 6 * t * (1 + t)) * (s₁ ^ 2 / 4) ≤ (6 * t * (1 + t) - 1) * s₂ := by
          nlinarith
        have hterm2 : 0 ≤ 6 * (1 + t) * s₃ := mul_nonneg (by linarith) hs3_nn
        have hval : (1 / 4 - 2 * t + 8 * t ^ 2 - 6 * t ^ 4) - (1 - 6 * t * (1 + t)) * ((1 - 2 * t) ^ 2 / 4) =
            t * (1 + 5 * t) / 2 := by ring
        rw [hs1_eq] at hterm1
        nlinarith
      · -- Subcase 2c
        push Not at h2b
        have hsch := schur_deg3 ha hb hc
        have hs3_lb : (4 * s₁ * s₂ - s₁ ^ 3) / 9 ≤ s₃ := by
          change (4 * (a + b + c) * (a * b + a * c + b * c) - (a + b + c) ^ 3) / 9 ≤ a * b * c
          linarith
        have h1 : 6 * (1 + t) * ((4 * s₁ * s₂ - s₁ ^ 3) / 9) ≤ 6 * (1 + t) * s₃ :=
          mul_le_mul_of_nonneg_left hs3_lb (by linarith)
        have hcomb : (1 / 4 - 2 * t + 8 * t ^ 2 - 6 * t ^ 4) +
            (6 * t * (1 + t) - 1) * s₂ + 6 * (1 + t) * ((4 * s₁ * s₂ - s₁ ^ 3) / 9) =
            t * (1 + 5 * t) / 2 + ((5 + 10 * t + 2 * t ^ 2) / 3) * (s₂ - s₁ ^ 2 / 4) := by
          rw [hs1_eq]; ring
        have hcoef : 0 ≤ (5 + 10 * t + 2 * t ^ 2) / 3 := by positivity
        have hprod : 0 ≤ ((5 + 10 * t + 2 * t ^ 2) / 3) * (s₂ - s₁ ^ 2 / 4) :=
          mul_nonneg hcoef (by linarith only [h2b])
        have ht_term : 0 ≤ t * (1 + 5 * t) / 2 :=
          div_nonneg (mul_nonneg ht_pos.le (by linarith only [ht_pos])) (by norm_num)
        linarith only [hP_eq, h1, hcomb, hprod, ht_term]

end AppendixA

section Theorem2PartA

/-- For any `2×2` Hermitian matrix `H`, `lambdaMax hH` equals
    `(Tr(H) + √((Tr(H))^2 - 4 det(H))) / 2`. -/
lemma lambdaMax_two_by_two {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.IsHermitian) :
    lambdaMax hH =
      (H.trace.re + Real.sqrt (H.trace.re ^ 2 - 4 * H.det.re)) / 2 := by
  have htr : H.trace.re = hH.eigenvalues 0 + hH.eigenvalues 1 := by
    rw [trace_re_eq_sum_eigenvalues hH, Fin.sum_univ_two]
  have hdet : H.det.re = hH.eigenvalues 0 * hH.eigenvalues 1 := by
    have hspec : H = (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) *
        Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
        (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
      simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hH.spectral_theorem
    have hU := hH.eigenvectorUnitary.2
    have hUU : (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
        (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hU
    have hdet_c : H.det = (hH.eigenvalues 0 : ℂ) * (hH.eigenvalues 1 : ℂ) := by
      calc H.det = ((hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) *
              Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
              (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ).det := by rw [← hspec]
        _ = (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ).det *
              (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))).det *
              ((hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ).det := by
              rw [Matrix.det_mul, Matrix.det_mul]
        _ = (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))).det *
              (((hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ).det *
                (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ).det) := by ring
        _ = (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))).det := by
              rw [← Matrix.det_mul, hUU, Matrix.det_one, mul_one]
        _ = (hH.eigenvalues 0 : ℂ) * (hH.eigenvalues 1 : ℂ) := by
              rw [Matrix.det_diagonal, Fin.prod_univ_two]
    rw [hdet_c]; simp
  have hdisc : H.trace.re ^ 2 - 4 * H.det.re = (hH.eigenvalues 0 - hH.eigenvalues 1) ^ 2 := by
    rw [htr, hdet]; ring
  rw [hdisc, Real.sqrt_sq_eq_abs, htr]
  have hsup : lambdaMax hH = max (hH.eigenvalues 0) (hH.eigenvalues 1) := by
    unfold lambdaMax
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    simp [huniv]
  rw [hsup, max_def]
  split_ifs with h
  · rw [abs_of_nonpos (by linarith)]; ring
  · rw [abs_of_pos (by linarith)]; ring

/-- For `2×2` PSD matrices `A, B`, `det ((√A √B)ᴴ (√A √B)) = det A * det B` and
    `Tr ((√A √B)ᴴ (√A √B)) = Tr (A * B)`. -/
lemma two_by_two_prod_trace_det {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ((posSqrt hA * posSqrt hB)ᴴ * (posSqrt hA * posSqrt hB)).trace = (A * B).trace ∧
    ((posSqrt hA * posSqrt hB)ᴴ * (posSqrt hA * posSqrt hB)).det = A.det * B.det := by
  have hHA := (posSqrt_posSemidef hA).isHermitian.eq
  have hHB := (posSqrt_posSemidef hB).isHermitian.eq
  have hsqA := posSqrt_mul_self hA
  have hsqB := posSqrt_mul_self hB
  have hmat : (posSqrt hA * posSqrt hB)ᴴ * (posSqrt hA * posSqrt hB) =
      posSqrt hB * A * posSqrt hB := by
    rw [Matrix.conjTranspose_mul, hHA, hHB, Matrix.mul_assoc, ← Matrix.mul_assoc (posSqrt hA),
      hsqA, Matrix.mul_assoc]
  rw [hmat]
  constructor
  · rw [Matrix.trace_mul_comm (posSqrt hB * A) (posSqrt hB), ← Matrix.mul_assoc, hsqB]
    exact Matrix.trace_mul_comm B A
  · rw [Matrix.det_mul, Matrix.det_mul]
    calc (posSqrt hB).det * A.det * (posSqrt hB).det
        = A.det * ((posSqrt hB).det * (posSqrt hB).det) := by ring
      _ = A.det * (posSqrt hB * posSqrt hB).det := by rw [← Matrix.det_mul]
      _ = A.det * B.det := by rw [hsqB]

private lemma hermitian_two_by_two_disc_nonneg {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hH : H.IsHermitian) : 0 ≤ H.trace.re ^ 2 - 4 * H.det.re := by
  have htr : H.trace.re = hH.eigenvalues 0 + hH.eigenvalues 1 := by
    rw [trace_re_eq_sum_eigenvalues hH, Fin.sum_univ_two]
  have hdet : H.det.re = hH.eigenvalues 0 * hH.eigenvalues 1 := by
    have hspec : H = (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) *
        Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
        (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
      simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hH.spectral_theorem
    have hUU : (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
        (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    have hd : H.det = (hH.eigenvalues 0 : ℂ) * (hH.eigenvalues 1 : ℂ) := by
      calc H.det = ((hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) *
              Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
              (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ).det := by rw [← hspec]
        _ = (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))).det *
              ((hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
                (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)).det := by
              rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]; ring
        _ = (hH.eigenvalues 0 : ℂ) * (hH.eigenvalues 1 : ℂ) := by
              rw [hUU, Matrix.det_one, mul_one, Matrix.det_diagonal, Fin.prod_univ_two]
    rw [hd]; simp
  rw [htr, hdet]; nlinarith [sq_nonneg (hH.eigenvalues 0 - hH.eigenvalues 1)]

private lemma fin3_sum_zero_perm {f : Fin 3 → ℝ} (hf : f 0 + f 1 + f 2 = 0)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    f i + f j = -f k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> linarith

private lemma fin3_cross_perm {ux uy uz : Fin 3 → ℝ}
    (hx : ux 0 + ux 1 + ux 2 = 0) (hy : uy 0 + uy 1 + uy 2 = 0) (hz : uz 0 + uz 1 + uz 2 = 0)
    {i j : Fin 3} (hij : i ≠ j) :
    (uy i * uz j - uz i * uy j) ^ 2 + (uz i * ux j - ux i * uz j) ^ 2 +
    (ux i * uy j - uy i * ux j) ^ 2 =
    (uy 0 * uz 1 - uz 0 * uy 1) ^ 2 + (uz 0 * ux 1 - ux 0 * uz 1) ^ 2 +
    (ux 0 * uy 1 - uy 0 * ux 1) ^ 2 := by
  have hx2 : ux 2 = -ux 0 - ux 1 := by linarith
  have hy2 : uy 2 = -uy 0 - uy 1 := by linarith
  have hz2 : uz 2 = -uz 0 - uz 1 := by linarith
  have h02a : uy 0 * uz 2 - uz 0 * uy 2 = -(uy 0 * uz 1 - uz 0 * uy 1) := by rw [hy2, hz2]; ring
  have h02b : uz 0 * ux 2 - ux 0 * uz 2 = -(uz 0 * ux 1 - ux 0 * uz 1) := by rw [hz2, hx2]; ring
  have h02c : ux 0 * uy 2 - uy 0 * ux 2 = -(ux 0 * uy 1 - uy 0 * ux 1) := by rw [hx2, hy2]; ring
  have h12a : uy 1 * uz 2 - uz 1 * uy 2 = uy 0 * uz 1 - uz 0 * uy 1 := by rw [hy2, hz2]; ring
  have h12b : uz 1 * ux 2 - ux 1 * uz 2 = uz 0 * ux 1 - ux 0 * uz 1 := by rw [hz2, hx2]; ring
  have h12c : ux 1 * uy 2 - uy 1 * ux 2 = ux 0 * uy 1 - uy 0 * ux 1 := by rw [hx2, hy2]; ring
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · rfl
  · simp only [Fin.zero_eta, Fin.reduceFinMk, h02a, h02b, h02c, neg_sq]
  · simp only [Fin.mk_one, Fin.zero_eta]; ring
  · exact absurd rfl hij
  · simp only [Fin.mk_one, Fin.reduceFinMk, h12a, h12b, h12c]
  · simp only [Fin.reduceFinMk, Fin.zero_eta]
    have ha : uy 2 * uz 0 - uz 2 * uy 0 = uy 0 * uz 1 - uz 0 * uy 1 := by linarith [h02a]
    have hb : uz 2 * ux 0 - ux 2 * uz 0 = uz 0 * ux 1 - ux 0 * uz 1 := by linarith [h02b]
    have hc : ux 2 * uy 0 - uy 2 * ux 0 = ux 0 * uy 1 - uy 0 * ux 1 := by linarith [h02c]
    rw [ha, hb, hc]
  · simp only [Fin.reduceFinMk, Fin.mk_one]
    have ha : uy 2 * uz 1 - uz 2 * uy 1 = -(uy 0 * uz 1 - uz 0 * uy 1) := by linarith [h12a]
    have hb : uz 2 * ux 1 - ux 2 * uz 1 = -(uz 0 * ux 1 - ux 0 * uz 1) := by linarith [h12b]
    have hc : ux 2 * uy 1 - uy 2 * ux 1 = -(ux 0 * uy 1 - uy 0 * ux 1) := by linarith [h12c]
    rw [ha, hb, hc, neg_sq, neg_sq, neg_sq]
  · exact absurd rfl hij

private lemma bloch_pair_disc_id (xi yi zi xj yj zj : ℝ) :
    ((2 / 9) * (1 + (xi * xj + yi * yj + zi * zj))) ^ 2 -
      4 * ((1 - (xi ^ 2 + yi ^ 2 + zi ^ 2)) * (1 - (xj ^ 2 + yj ^ 2 + zj ^ 2)) / 81) =
    (4 / 81) * (((-(xi + xj)) ^ 2 + (-(yi + yj)) ^ 2 + (-(zi + zj)) ^ 2) -
      ((yi * zj - zi * yj) ^ 2 + (zi * xj - xi * zj) ^ 2 + (xi * yj - yi * xj) ^ 2)) := by
  have hlag : (xi ^ 2 + yi ^ 2 + zi ^ 2) * (xj ^ 2 + yj ^ 2 + zj ^ 2) -
      (xi * xj + yi * yj + zi * zj) ^ 2 =
      (yi * zj - zi * yj) ^ 2 + (zi * xj - xi * zj) ^ 2 + (xi * yj - yi * xj) ^ 2 := by
    ring
  have hsum : (-(xi + xj)) ^ 2 + (-(yi + yj)) ^ 2 + (-(zi + zj)) ^ 2 =
      (xi ^ 2 + yi ^ 2 + zi ^ 2) + (xj ^ 2 + yj ^ 2 + zj ^ 2) +
      2 * (xi * xj + yi * yj + zi * zj) := by
    ring
  rw [hsum, ← hlag]
  generalize xi ^ 2 + yi ^ 2 + zi ^ 2 = ni
  generalize xj ^ 2 + yj ^ 2 + zj ^ 2 = nj
  generalize xi * xj + yi * yj + zi * zj = d
  ring

private lemma bloch_vectors_ravi_bound (ux uy uz : Fin 3 → ℝ)
    (hsum_x : ux 0 + ux 1 + ux 2 = 0)
    (hsum_y : uy 0 + uy 1 + uy 2 = 0)
    (hsum_z : uz 0 + uz 1 + uz 2 = 0)
    (hunorm_le : ∀ i, ux i ^ 2 + uy i ^ 2 + uz i ^ 2 ≤ 1) :
    3 + (Real.sqrt (ux 0 ^ 2 + uy 0 ^ 2 + uz 0 ^ 2) +
         Real.sqrt (ux 1 ^ 2 + uy 1 ^ 2 + uz 1 ^ 2) +
         Real.sqrt (ux 2 ^ 2 + uy 2 ^ 2 + uz 2 ^ 2)) -
      ((ux 0 ^ 2 + uy 0 ^ 2 + uz 0 ^ 2) +
       (ux 1 ^ 2 + uy 1 ^ 2 + uz 1 ^ 2) +
       (ux 2 ^ 2 + uy 2 ^ 2 + uz 2 ^ 2)) / 2 -
      3 * ((uy 0 * uz 1 - uz 0 * uy 1) ^ 2 + (uz 0 * ux 1 - ux 0 * uz 1) ^ 2 +
           (ux 0 * uy 1 - uy 0 * ux 1) ^ 2) / 2 ≤ 17 / 4 := by
  let unorm2 : Fin 3 → ℝ := fun i => ux i ^ 2 + uy i ^ 2 + uz i ^ 2
  let udot : Fin 3 → Fin 3 → ℝ := fun i j => ux i * ux j + uy i * uy j + uz i * uz j
  let crossSq : ℝ :=
    (uy 0 * uz 1 - uz 0 * uy 1) ^ 2 + (uz 0 * ux 1 - ux 0 * uz 1) ^ 2 +
    (ux 0 * uy 1 - uy 0 * ux 1) ^ 2
  let u : Fin 3 → ℝ := fun i => Real.sqrt (unorm2 i)
  have hu0 : ∀ i, 0 ≤ u i := fun i => Real.sqrt_nonneg _
  have hu1 : ∀ i, u i ≤ 1 := fun i => by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (hunorm_le i)
  have hu_sq : ∀ i, u i ^ 2 = unorm2 i := fun i =>
    Real.sq_sqrt (by dsimp [unorm2]; positivity)
  have htri : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → u k ≤ u i + u j := by
    intro i j k hij hik hjk
    have hperm : ux k = -(ux i + ux j) ∧ uy k = -(uy i + uy j) ∧ uz k = -(uz i + uz j) :=
      ⟨by linarith only [fin3_sum_zero_perm hsum_x hij hik hjk],
       by linarith only [fin3_sum_zero_perm hsum_y hij hik hjk],
       by linarith only [fin3_sum_zero_perm hsum_z hij hik hjk]⟩
    have hsq : u k ^ 2 ≤ (u i + u j) ^ 2 := by
      have hcs : udot i j ≤ u i * u j := by
        have h1 : udot i j ^ 2 ≤ unorm2 i * unorm2 j := by
          have hid : unorm2 i * unorm2 j - udot i j ^ 2 =
              (ux i * uy j - uy i * ux j) ^ 2 + (ux i * uz j - uz i * ux j) ^ 2 +
              (uy i * uz j - uz i * uy j) ^ 2 := by
            dsimp [udot, unorm2]; ring
          have hnn : 0 ≤ (ux i * uy j - uy i * ux j) ^ 2 + (ux i * uz j - uz i * ux j) ^ 2 +
              (uy i * uz j - uz i * uy j) ^ 2 := by positivity
          linarith only [hid, hnn]
        rw [← hu_sq i, ← hu_sq j, ← mul_pow] at h1
        have habs := sq_le_sq.mp h1
        rw [abs_of_nonneg (mul_nonneg (hu0 i) (hu0 j))] at habs
        exact le_trans (le_abs_self _) habs
      have hexp : u k ^ 2 = u i ^ 2 + u j ^ 2 + 2 * udot i j := by
        rw [hu_sq k, hu_sq i, hu_sq j]
        dsimp [unorm2, udot]
        rw [hperm.1, hperm.2.1, hperm.2.2]; ring
      have hsq_add : (u i + u j) ^ 2 = u i ^ 2 + u j ^ 2 + 2 * (u i * u j) := by ring
      linarith only [hexp, hcs, hsq_add]
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (hu0 k), abs_of_nonneg (add_nonneg (hu0 i) (hu0 j))] at habs
  let rx : ℝ := (u 1 + u 2 - u 0) / 2
  let ry : ℝ := (u 0 + u 2 - u 1) / 2
  let rz : ℝ := (u 0 + u 1 - u 2) / 2
  have hrx : 0 ≤ rx := by dsimp [rx]; linarith only [htri 1 2 0 (by decide) (by decide) (by decide)]
  have hry : 0 ≤ ry := by dsimp [ry]; linarith only [htri 0 2 1 (by decide) (by decide) (by decide)]
  have hrz : 0 ≤ rz := by dsimp [rz]; linarith only [htri 0 1 2 (by decide) (by decide) (by decide)]
  have hxy : rx + ry ≤ 1 := by dsimp [rx, ry]; linarith only [hu1 2]
  have hxz : rx + rz ≤ 1 := by dsimp [rx, rz]; linarith only [hu1 1]
  have hyz : ry + rz ≤ 1 := by dsimp [ry, rz]; linarith only [hu1 0]
  have hheron : crossSq / 4 = (rx + ry + rz) * (rx * ry * rz) := by
    have hlag : crossSq = unorm2 0 * unorm2 1 - udot 0 1 ^ 2 := by
      dsimp [crossSq, unorm2, udot]; ring
    have hdot01 : udot 0 1 = (u 2 ^ 2 - u 0 ^ 2 - u 1 ^ 2) / 2 := by
      rw [hu_sq 0, hu_sq 1, hu_sq 2]
      dsimp [udot, unorm2]
      have hx : ux 2 = -(ux 0 + ux 1) := by linarith only [hsum_x]
      have hy : uy 2 = -(uy 0 + uy 1) := by linarith only [hsum_y]
      have hz : uz 2 = -(uz 0 + uz 1) := by linarith only [hsum_z]
      rw [hx, hy, hz]; ring
    rw [hlag, ← hu_sq 0, ← hu_sq 1, hdot01]
    dsimp [rx, ry, rz]; ring
  have hravi := ravi_schur_ineq hrx hry hrz hxy hxz hyz
  have hident : 17 / 4 - (3 + (u 0 + u 1 + u 2) - (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) / 2 -
      3 * crossSq / 2) =
      ((rx + ry + rz) - 1) ^ 2 + 1 / 4 - (rx * ry + rx * rz + ry * rz) +
        6 * (rx + ry + rz) * (rx * ry * rz) := by
    rw [mul_assoc 6, ← hheron]; dsimp [rx, ry, rz]; ring
  have hgoal : 3 + (u 0 + u 1 + u 2) - (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) / 2 - 3 * crossSq / 2 ≤ 17 / 4 := by
    linarith only [hravi, hident]
  rw [hu_sq 0, hu_sq 1, hu_sq 2] at hgoal
  exact hgoal

set_option maxHeartbeats 400000 in
/-- **Theorem 2(a) (`thm:qutrit`, Balanced `2×2` POVM Triple Bound):**
    Every triple `M_0, M_1, M_2 ∈ M_2(ℂ)` with `M_i ⪰ 0`, `M_0 + M_1 + M_2 = I_2`, and
    `Tr(M_i) = 2/3` obeys
    `λ_max(M_0 M_1) + λ_max(M_0 M_2) + λ_max(M_1 M_2) ≤ 17/36`. -/
theorem qutrit_balanced_povm_sum_le
    (M : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hpsd : ∀ i, (M i).PosSemidef)
    (hsum : M 0 + M 1 + M 2 = 1)
    (htr : ∀ i, (M i).trace.re = 2 / 3) :
    lambdaMax (Matrix.posSemidef_conjTranspose_mul_self (posSqrt (hpsd 0) * posSqrt (hpsd 1))).isHermitian +
    lambdaMax (Matrix.posSemidef_conjTranspose_mul_self (posSqrt (hpsd 0) * posSqrt (hpsd 2))).isHermitian +
    lambdaMax (Matrix.posSemidef_conjTranspose_mul_self (posSqrt (hpsd 1) * posSqrt (hpsd 2))).isHermitian ≤
      17 / 36 := by
  -- Define Bloch vectors `u_i = (ux i, uy i, uz i)` of `3 M_i = I_2 + u_i · σ`
  obtain ⟨ux, hux⟩ : ∃ ux : Fin 3 → ℝ, ux = fun i => (3 / 2) * ((M i) 0 1).re + (3 / 2) * ((M i) 1 0).re := ⟨_, rfl⟩
  obtain ⟨uy, huy⟩ : ∃ uy : Fin 3 → ℝ, uy = fun i => (3 / 2) * ((M i) 1 0).im - (3 / 2) * ((M i) 0 1).im := ⟨_, rfl⟩
  obtain ⟨uz, huz⟩ : ∃ uz : Fin 3 → ℝ, uz = fun i => (3 / 2) * ((M i) 0 0).re - (3 / 2) * ((M i) 1 1).re := ⟨_, rfl⟩
  have hH_entries : ∀ i : Fin 3,
      (M i) 0 0 = (((1 + uz i) / 3 : ℝ) : ℂ) ∧
      (M i) 1 1 = (((1 - uz i) / 3 : ℝ) : ℂ) ∧
      (M i) 0 1 = ⟨ux i / 3, -uy i / 3⟩ ∧
      (M i) 1 0 = ⟨ux i / 3, uy i / 3⟩ := by
    intro i
    have hH := (hpsd i).isHermitian.eq
    have h00_im : ((M i) 0 0).im = 0 := by
      have := congrArg Complex.im (congr_fun (congr_fun hH 0) 0)
      simp [Matrix.conjTranspose_apply] at this; linarith
    have h11_im : ((M i) 1 1).im = 0 := by
      have := congrArg Complex.im (congr_fun (congr_fun hH 1) 1)
      simp [Matrix.conjTranspose_apply] at this; linarith
    have h01_re : ((M i) 0 1).re = ((M i) 1 0).re := by
      have := congrArg Complex.re (congr_fun (congr_fun hH 0) 1)
      simpa [Matrix.conjTranspose_apply] using this.symm
    have h01_im : ((M i) 0 1).im = -((M i) 1 0).im := by
      have := congrArg Complex.im (congr_fun (congr_fun hH 0) 1)
      simpa [Matrix.conjTranspose_apply] using this.symm
    have htr_i : ((M i) 0 0).re + ((M i) 1 1).re = 2 / 3 := by
      have := htr i
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using this
    refine ⟨Complex.ext ?_ ?_, Complex.ext ?_ ?_, Complex.ext ?_ ?_, Complex.ext ?_ ?_⟩
    · rw [huz]; simp only [Complex.ofReal_re]; linarith
    · simp only [Complex.ofReal_im]; exact h00_im
    · rw [huz]; simp only [Complex.ofReal_re]; linarith
    · simp only [Complex.ofReal_im]; exact h11_im
    · rw [hux]; simp only; linarith
    · rw [huy]; simp only; linarith
    · rw [hux]; simp only; linarith
    · rw [huy]; simp only; linarith
  -- Sum of Bloch vectors is 0
  have hsum_x : ux 0 + ux 1 + ux 2 = 0 := by
    have h01 := congrArg Complex.re (congr_fun (congr_fun hsum 0) 1)
    have h10 := congrArg Complex.re (congr_fun (congr_fun hsum 1) 0)
    simp only [Matrix.add_apply, Matrix.one_apply, show (0 : Fin 2) ≠ 1 by decide,
      show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Complex.add_re, Complex.zero_re] at h01 h10
    rw [hux]; linarith
  have hsum_y : uy 0 + uy 1 + uy 2 = 0 := by
    have h01 := congrArg Complex.im (congr_fun (congr_fun hsum 0) 1)
    have h10 := congrArg Complex.im (congr_fun (congr_fun hsum 1) 0)
    simp only [Matrix.add_apply, Matrix.one_apply, show (0 : Fin 2) ≠ 1 by decide,
      show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Complex.add_im, Complex.zero_im] at h01 h10
    rw [huy]; linarith
  have hsum_z : uz 0 + uz 1 + uz 2 = 0 := by
    have h00 := congrArg Complex.re (congr_fun (congr_fun hsum 0) 0)
    have h11 := congrArg Complex.re (congr_fun (congr_fun hsum 1) 1)
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Complex.add_re, Complex.one_re] at h00 h11
    rw [huz]; linarith
  -- Norm squared `unorm2 i = ux i ^ 2 + uy i ^ 2 + uz i ^ 2 ≤ 1`
  let unorm2 : Fin 3 → ℝ := fun i => ux i ^ 2 + uy i ^ 2 + uz i ^ 2
  have hdet_M : ∀ i : Fin 3, (M i).det.re = (1 - unorm2 i) / 9 := by
    intro i
    obtain ⟨h00, h11, h01, h10⟩ := hH_entries i
    rw [Matrix.det_fin_two, h00, h11, h01, h10]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, unorm2]
    ring
  have hunorm_le : ∀ i : Fin 3, unorm2 i ≤ 1 := by
    intro i
    have hdet_nn : 0 ≤ (M i).det.re := by
      have hH := (hpsd i).isHermitian
      have hspec : (M i) = (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) *
          Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) *
          (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
        simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hH.spectral_theorem
      have hUU : (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
          (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
      have hd : (M i).det = (hH.eigenvalues 0 : ℂ) * (hH.eigenvalues 1 : ℂ) := by
        calc (M i).det = ((hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) *
                Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) *
                (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ).det := by rw [← hspec]
          _ = (Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ))).det *
                ((hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
                  (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)).det := by
                rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]; ring
          _ = (hH.eigenvalues 0 : ℂ) * (hH.eigenvalues 1 : ℂ) := by
                rw [hUU, Matrix.det_one, mul_one, Matrix.det_diagonal, Fin.prod_univ_two]
      rw [hd]; simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact mul_nonneg ((hpsd i).eigenvalues_nonneg 0) ((hpsd i).eigenvalues_nonneg 1)
    rw [hdet_M i] at hdet_nn
    linarith
  -- Pairwise trace formula: `Tr(M_i M_j).re = (2 / 9) * (1 + u_i · u_j)`
  let udot : Fin 3 → Fin 3 → ℝ := fun i j => ux i * ux j + uy i * uy j + uz i * uz j
  have htr_prod : ∀ i j : Fin 3, (M i * M j).trace.re = (2 / 9) * (1 + udot i j) := by
    intro i j
    obtain ⟨hi00, hi11, hi01, hi10⟩ := hH_entries i
    obtain ⟨hj00, hj11, hj01, hj10⟩ := hH_entries j
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      hi00, hi11, hi01, hi10, hj00, hj11, hj01, hj10, udot,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hdet_prod : ∀ i j : Fin 3, ((M i).det * (M j).det).re =
      (1 - unorm2 i) * (1 - unorm2 j) / 81 := by
    intro i j
    have him : ∀ k : Fin 3, (M k).det.im = 0 := by
      intro k
      obtain ⟨h00, h11, h01, h10⟩ := hH_entries k
      rw [Matrix.det_fin_two, h00, h11, h01, h10]
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [Complex.mul_re, him i, him j, hdet_M i, hdet_M j]; ring
  -- Cross product squared norm `crossSq = 4 Δ^2`
  let crossSq : ℝ :=
    (uy 0 * uz 1 - uz 0 * uy 1) ^ 2 + (uz 0 * ux 1 - ux 0 * uz 1) ^ 2 +
    (ux 0 * uy 1 - uy 0 * ux 1) ^ 2
  have hcross_nn : 0 ≤ crossSq := by dsimp [crossSq]; positivity
  -- Exact formula for `9 * lambdaMax(M_i M_j)`
  let u : Fin 3 → ℝ := fun i => Real.sqrt (unorm2 i)
  have hu0 : ∀ i, 0 ≤ u i := fun i => Real.sqrt_nonneg _
  have hu1 : ∀ i, u i ≤ 1 := fun i => by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (hunorm_le i)
  have hu_sq : ∀ i, u i ^ 2 = unorm2 i := fun i =>
    Real.sq_sqrt (by dsimp [unorm2]; positivity)
  have hpair_bound : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      9 * lambdaMax (Matrix.posSemidef_conjTranspose_mul_self (posSqrt (hpsd i) * posSqrt (hpsd j))).isHermitian ≤
      1 + (u k ^ 2 - u i ^ 2 - u j ^ 2) / 2 + u k - crossSq / 2 := by
    intro i j k hij hik hjk
    have hperm : ux i + ux j = -ux k ∧ uy i + uy j = -uy k ∧ uz i + uz j = -uz k :=
      ⟨fin3_sum_zero_perm hsum_x hij hik hjk,
       fin3_sum_zero_perm hsum_y hij hik hjk,
       fin3_sum_zero_perm hsum_z hij hik hjk⟩
    have hcross_ij : (uy i * uz j - uz i * uy j) ^ 2 + (uz i * ux j - ux i * uz j) ^ 2 +
        (ux i * uy j - uy i * ux j) ^ 2 = crossSq :=
      fin3_cross_perm hsum_x hsum_y hsum_z hij
    have htd := two_by_two_prod_trace_det (hpsd i) (hpsd j)
    rw [lambdaMax_two_by_two, htd.1, htd.2, htr_prod i j, hdet_prod i j]
    have hx : ux k = -(ux i + ux j) := by linarith only [hperm.1]
    have hy : uy k = -(uy i + uy j) := by linarith only [hperm.2.1]
    have hz : uz k = -(uz i + uz j) := by linarith only [hperm.2.2]
    have hdot_eq : udot i j = (u k ^ 2 - u i ^ 2 - u j ^ 2) / 2 := by
      rw [hu_sq i, hu_sq j, hu_sq k]
      dsimp [udot, unorm2]
      rw [hx, hy, hz]; ring
    have hdisc_eq : ((2 / 9) * (1 + udot i j)) ^ 2 -
        4 * ((1 - unorm2 i) * (1 - unorm2 j) / 81) =
        (4 / 81) * (u k ^ 2 - crossSq) := by
      rw [hu_sq k, ← hcross_ij]
      dsimp [udot, unorm2]
      rw [hx, hy, hz]
      exact bloch_pair_disc_id (ux i) (uy i) (uz i) (ux j) (uy j) (uz j)
    rw [hdisc_eq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 / 81),
      show Real.sqrt (4 / 81) = 2 / 9 by
        rw [show (4 / 81 : ℝ) = (2 / 9) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hsqrt_le : Real.sqrt (u k ^ 2 - crossSq) ≤ u k - crossSq / 2 := by
      have hrhs_nn : 0 ≤ u k - crossSq / 2 := by
        have hdisc_nn : 0 ≤ ((2 / 9) * (1 + udot i j)) ^ 2 -
            4 * ((1 - unorm2 i) * (1 - unorm2 j) / 81) := by
          rw [← htr_prod i j, ← hdet_prod i j, ← htd.1, ← htd.2]
          exact hermitian_two_by_two_disc_nonneg
            (Matrix.posSemidef_conjTranspose_mul_self (posSqrt (hpsd i) * posSqrt (hpsd j))).isHermitian
        have hcs : crossSq ≤ u k ^ 2 := by rw [hdisc_eq] at hdisc_nn; linarith only [hdisc_nn]
        have hle1 : u k ^ 2 ≤ u k := by rw [sq]; exact mul_le_of_le_one_right (hu0 k) (hu1 k)
        linarith only [hcs, hle1, hcross_nn]
      refine Real.sqrt_le_iff.mpr ⟨hrhs_nn, ?_⟩
      have hdiff : (u k - crossSq / 2) ^ 2 - (u k ^ 2 - crossSq) =
          crossSq * (1 - u k + crossSq / 4) := by ring
      have hnn : 0 ≤ crossSq * (1 - u k + crossSq / 4) :=
        mul_nonneg hcross_nn (by linarith only [hu1 k, hcross_nn])
      linarith only [hdiff, hnn]
    rw [hdot_eq]
    have hsimp : 9 * ((2 / 9 * (1 + (u k ^ 2 - u i ^ 2 - u j ^ 2) / 2) +
        2 / 9 * Real.sqrt (u k ^ 2 - crossSq)) / 2) =
        1 + (u k ^ 2 - u i ^ 2 - u j ^ 2) / 2 + Real.sqrt (u k ^ 2 - crossSq) := by ring
    rw [hsimp]
    linarith only [hsqrt_le]
  have h01 := hpair_bound 0 1 2 (by decide) (by decide) (by decide)
  have h02 := hpair_bound 0 2 1 (by decide) (by decide) (by decide)
  have h12 := hpair_bound 1 2 0 (by decide) (by decide) (by decide)
  have hravi_bound := bloch_vectors_ravi_bound ux uy uz hsum_x hsum_y hsum_z hunorm_le
  have hravi_bound' : 3 + (u 0 + u 1 + u 2) - (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) / 2 -
      3 * crossSq / 2 ≤ 17 / 4 := by
    rw [hu_sq 0, hu_sq 1, hu_sq 2]
    exact hravi_bound
  linarith only [h01, h02, h12, hravi_bound']

/-- **Theorem 2(a) Equality Witness:** `M_0 = diag(2/3, 0)`, `M_1 = M_2 = diag(1/6, 1/2)`
    satisfies all hypotheses of Theorem 2(a) and attains `17/36`. -/
theorem qutrit_balanced_povm_equality_witness :
    let M : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun i =>
      if i = 0 then Matrix.diagonal ![((2 / 3 : ℝ) : ℂ), 0]
      else Matrix.diagonal ![((1 / 6 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)]
    ∃ hpsd : ∀ i, (M i).PosSemidef,
    (M 0 + M 1 + M 2 = 1) ∧
    (∀ i, (M i).trace.re = 2 / 3) ∧
    lambdaMax (Matrix.posSemidef_conjTranspose_mul_self (posSqrt (hpsd 0) * posSqrt (hpsd 1))).isHermitian +
    lambdaMax (Matrix.posSemidef_conjTranspose_mul_self (posSqrt (hpsd 0) * posSqrt (hpsd 2))).isHermitian +
    lambdaMax (Matrix.posSemidef_conjTranspose_mul_self (posSqrt (hpsd 1) * posSqrt (hpsd 2))).isHermitian =
      17 / 36 := by
  intro M
  have hpsd : ∀ i, (M i).PosSemidef := by
    intro i
    dsimp only [M]
    split_ifs <;> (rw [Matrix.posSemidef_diagonal_iff]; intro j; fin_cases j <;> simp [Complex.le_def] <;> norm_num)
  have hsum : M 0 + M 1 + M 2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M] <;> norm_num
  have htr : ∀ i, (M i).trace.re = 2 / 3 := by
    intro i
    fin_cases i <;> simp [M, Matrix.trace, Matrix.diag, Fin.sum_univ_two] <;> norm_num
  have h01 : lambdaMax (Matrix.posSemidef_conjTranspose_mul_self (posSqrt (hpsd 0) * posSqrt (hpsd 1))).isHermitian = 1 / 9 := by
    have htd := two_by_two_prod_trace_det (hpsd 0) (hpsd 1)
    rw [lambdaMax_two_by_two, htd.1, htd.2]
    have ht : (M 0 * M 1).trace.re = 1 / 9 := by
      simp [M, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hd : ((M 0).det * (M 1).det).re = 0 := by
      simp [M, Matrix.det_fin_two]
    rw [ht, hd]
    rw [show (1 / 9 : ℝ) ^ 2 - 4 * 0 = (1 / 9) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have h02 : lambdaMax (Matrix.posSemidef_conjTranspose_mul_self (posSqrt (hpsd 0) * posSqrt (hpsd 2))).isHermitian = 1 / 9 := by
    have htd := two_by_two_prod_trace_det (hpsd 0) (hpsd 2)
    rw [lambdaMax_two_by_two, htd.1, htd.2]
    have ht : (M 0 * M 2).trace.re = 1 / 9 := by
      simp [M, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hd : ((M 0).det * (M 2).det).re = 0 := by
      simp [M, Matrix.det_fin_two]
    rw [ht, hd]
    rw [show (1 / 9 : ℝ) ^ 2 - 4 * 0 = (1 / 9) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have h12 : lambdaMax (Matrix.posSemidef_conjTranspose_mul_self (posSqrt (hpsd 1) * posSqrt (hpsd 2))).isHermitian = 1 / 4 := by
    have htd := two_by_two_prod_trace_det (hpsd 1) (hpsd 2)
    rw [lambdaMax_two_by_two, htd.1, htd.2]
    have ht : (M 1 * M 2).trace.re = 5 / 18 := by
      simp [M, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hd : ((M 1).det * (M 2).det).re = 1 / 144 := by
      simp [M, Matrix.det_fin_two]; norm_num
    rw [ht, hd]
    have hsq : (5 / 18 : ℝ) ^ 2 - 4 * (1 / 144) = (2 / 9) ^ 2 := by norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]; norm_num
  refine ⟨hpsd, hsum, htr, ?_⟩
  linarith [h01, h02, h12]

end Theorem2PartA

section Theorem2PartsBC

/-- Primitive cube root of unity `ω = -1/2 + i √3 / 2`. -/
private noncomputable def omega3 : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

private lemma omega3_mul_conj : star omega3 * omega3 = 1 := by
  apply Complex.ext
  · simp [omega3, Complex.star_def, Complex.mul_re]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    linarith
  · simp [omega3, Complex.star_def, Complex.mul_im]; ring

private lemma omega3_sq : omega3 ^ 2 = star omega3 := by
  apply Complex.ext
  · simp [omega3, sq, Complex.star_def, Complex.mul_re]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    linarith
  · simp [omega3, sq, Complex.star_def, Complex.mul_im]; ring

private lemma omega3_sum : 1 + omega3 + star omega3 = 0 := by
  apply Complex.ext <;> simp [omega3, Complex.star_def] <;> ring

/-- The `3×3` discrete Fourier transform matrix `F_3` with `(F_3)_{jk} = ω^{jk} / √3`. -/
noncomputable def dft3 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun j k => ((1 / Real.sqrt 3 : ℝ) : ℂ) * omega3 ^ (j.1 * k.1)

private lemma dft3_mem_unitaryGroup : dft3 ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hom3 : omega3 ^ 3 = 1 := by rw [pow_succ, omega3_sq, omega3_mul_conj]
  have hom4 : omega3 ^ 4 = omega3 := by rw [pow_succ, hom3, one_mul]
  have hstar_sq : (starRingEnd ℂ) omega3 ^ 2 = omega3 := by
    rw [← map_pow, omega3_sq, Complex.star_def, Complex.conj_conj]
  have hstar_4 : (starRingEnd ℂ) omega3 ^ 4 = (starRingEnd ℂ) omega3 := by
    rw [← map_pow, hom4]
  ext j k
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    dft3, Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_three]
  fin_cases j <;> fin_cases k <;>
    (simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, mul_zero, one_mul, mul_one,
       show (2 : ℕ) * 2 = 4 by rfl, Complex.star_def, map_mul, map_pow,
       hom4, omega3_sq, hstar_sq, hstar_4, pow_zero, pow_one, Complex.conj_conj];
     apply Complex.ext <;>
       simp [omega3, Complex.mul_re, Complex.mul_im] <;>
       field_simp [h3_ne] <;>
       nlinarith [h3])

/-- Key step of Theorem 2(b)–(c): for any `n ≥ 3`, any `W ∈ W_{3,n}`, and any rank-two
    projector `P_2 = |ψ_0⟩⟨ψ_0| + |ψ_1⟩⟨ψ_1|` (`{ψ_0, ψ_1}` orthonormal),
    `-Re Tr(W P_2) ≤ (√51 / 9) Tr(W)`. -/
theorem qutrit_rank2_projector_bound {n : ℕ} (hn : 3 ≤ n)
    {W : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ} (hW : IsBlockPositive W)
    (ψ : Fin 2 → Fin 3 × Fin n → ℂ)
    (hψ : ∀ r s, star (ψ r) ⬝ᵥ ψ s = if r = s then 1 else 0) :
    -(W * (ketbra (ψ 0) + ketbra (ψ 1))).trace.re ≤ (Real.sqrt 51 / 9) * W.trace.re := by
  -- Reduced operator `ρ_A = Tr_B(P_2)` on `ℂ^3`
  let ρA : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j => ∑ r : Fin 2, ∑ a : Fin n, ψ r (i, a) * star (ψ r (j, a))
  have hρA_H : ρA.IsHermitian := by
    ext i j
    simp only [ρA, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum, star_mul, star_star]
  have hρA_tr : ρA.trace.re = 2 := by
    simp only [ρA, Matrix.trace, Matrix.diag, Matrix.of_apply]
    rw [Finset.sum_comm]
    have h1 : ∀ r : Fin 2, (∑ i : Fin 3, ∑ a : Fin n, ψ r (i, a) * star (ψ r (i, a))) = 1 := by
      intro r
      have h := hψ r r
      simp only [↓reduceIte, dotProduct, Pi.star_apply, Fintype.sum_prod_type] at h
      rw [← h]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => mul_comm _ _
    simp_rw [h1]
    simp [Fin.sum_univ_two]
  obtain ⟨VA, hVA_mem, hVA_eq⟩ : ∃ VA : Matrix (Fin 3) (Fin 3) ℂ,
      VA ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧
      VA = (hρA_H.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ) :=
    ⟨hρA_H.eigenvectorUnitary, hρA_H.eigenvectorUnitary.2, rfl⟩
  let UA : Matrix (Fin 3) (Fin 3) ℂ := dft3 * VAᴴ
  have hVA_star : VAᴴ ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hVA_mem
  have hUA_mem : UA ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
    Submonoid.mul_mem _ dft3_mem_unitaryGroup hVA_star
  let M := povmElem (fun _ : Fin 2 => (1 : ℝ)) ψ UA
  have hM_psd : ∀ i, (M i).PosSemidef := povmElem_posSemidef _ _ _
  have hM_sum : M 0 + M 1 + M 2 = 1 := by
    have h := povmElem_sum_eq_diag (fun _ : Fin 2 => (1 : ℝ)) (fun _ => by norm_num) ψ hψ UA hUA_mem
    rw [Fin.sum_univ_three] at h
    convert h using 1
  -- `Tr(M_i) = (UA * ρA * UAᴴ)_{ii} = (dft3 * diag(d) * dft3ᴴ)_{ii} = Tr(ρA)/3 = 2/3`
  have hM_tr : ∀ i : Fin 3, (M i).trace.re = 2 / 3 := by
    intro i
    have htr_i : (M i).trace = (UA * ρA * UAᴴ) i i := by
      simp only [M, povmElem, Matrix.trace, Matrix.diag, Matrix.of_apply, Real.sqrt_one, mul_one,
        Complex.ofReal_one, one_mul, Matrix.mul_apply, Matrix.conjTranspose_apply, ρA,
        star_sum, star_mul]
      have hterm : ∀ (r : Fin 2) (a : Fin n),
          (∑ l₁ : Fin 3, star (ψ r (l₁, a)) * star (UA i l₁)) * (∑ l₂ : Fin 3, UA i l₂ * ψ r (l₂, a)) =
          ∑ l₁ : Fin 3, ∑ l₂ : Fin 3, UA i l₂ * (ψ r (l₂, a) * star (ψ r (l₁, a))) * star (UA i l₁) := by
        intro r a
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l₂ _ => by ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hswap1 : ∀ a : Fin n, ∑ r : Fin 2, ∑ l₁ : Fin 3, ∑ l₂ : Fin 3,
            UA i l₂ * (ψ r (l₂, a) * star (ψ r (l₁, a))) * star (UA i l₁) =
          ∑ l₁ : Fin 3, ∑ l₂ : Fin 3, ∑ r : Fin 2,
            UA i l₂ * (ψ r (l₂, a) * star (ψ r (l₁, a))) * star (UA i l₁) := by
        intro a
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l₁ _ => Finset.sum_comm
      simp_rw [hswap1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l₁ _ => ?_
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l₂ _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    have hspec : ρA = VA * Matrix.diagonal (fun k => (hρA_H.eigenvalues k : ℂ)) * VAᴴ := by
      rw [hVA_eq]; simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hρA_H.spectral_theorem
    have hdiag : UA * ρA * UAᴴ =
        dft3 * Matrix.diagonal (fun k => (hρA_H.eigenvalues k : ℂ)) * dft3ᴴ := by
      have hV1 : VAᴴ * VA = 1 := unitary_conjTranspose_mul hVA_mem
      have hUA_H : UAᴴ = VA * dft3ᴴ := by
        simp [UA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [hUA_H]
      calc UA * ρA * (VA * dft3ᴴ)
          = dft3 * VAᴴ * (VA * Matrix.diagonal (fun k => (hρA_H.eigenvalues k : ℂ)) * VAᴴ) * (VA * dft3ᴴ) := by
              conv_lhs => rw [hspec]
        _ = dft3 * (VAᴴ * VA) * Matrix.diagonal (fun k => (hρA_H.eigenvalues k : ℂ)) *
              (VAᴴ * VA) * dft3ᴴ := by simp only [Matrix.mul_assoc]
        _ = dft3 * Matrix.diagonal (fun k => (hρA_H.eigenvalues k : ℂ)) * dft3ᴴ := by
              rw [hV1, Matrix.mul_one, Matrix.mul_one]
    rw [htr_i, hdiag]
    have hentry : (dft3 * Matrix.diagonal (fun k => (hρA_H.eigenvalues k : ℂ)) * dft3ᴴ) i i =
        ∑ k : Fin 3, ((1 / 3 : ℝ) : ℂ) * (hρA_H.eigenvalues k : ℂ) := by
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [dft3, Matrix.of_apply, star_mul, star_pow]
      have h13 : ((1 / Real.sqrt 3 : ℝ) : ℂ) * star ((1 / Real.sqrt 3 : ℝ) : ℂ) = ((1 / 3 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
        have : (1 / Real.sqrt 3) * (1 / Real.sqrt 3) = (1 / 3 : ℝ) := by
          rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
        exact_mod_cast this
      have hom_pow : omega3 ^ (i.1 * k.1) * (star omega3) ^ (i.1 * k.1) = 1 := by
        rw [← mul_pow, mul_comm, omega3_mul_conj, one_pow]
      have hrearr : ((1 / Real.sqrt 3 : ℝ) : ℂ) * omega3 ^ (i.1 * k.1) * (hρA_H.eigenvalues k : ℂ) *
            ((star omega3) ^ (i.1 * k.1) * star ((1 / Real.sqrt 3 : ℝ) : ℂ)) =
          (((1 / Real.sqrt 3 : ℝ) : ℂ) * star ((1 / Real.sqrt 3 : ℝ) : ℂ)) *
            (omega3 ^ (i.1 * k.1) * (star omega3) ^ (i.1 * k.1)) * (hρA_H.eigenvalues k : ℂ) := by ring
      rw [hrearr, h13, hom_pow, mul_one]
    rw [hentry, ← Finset.mul_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.re_sum]
    simp only [Complex.ofReal_re]
    rw [← trace_re_eq_sum_eigenvalues hρA_H, hρA_tr]; norm_num
  -- Apply Theorem 1, Lemma 2, and Theorem 2(a)
  have hthm1 := povm_matrix_reduction (m := 3) (n := n) (k := 2) (by omega) hn (by omega)
    hW (fun _ => 1) (fun _ => by norm_num) ψ UA hUA_mem
  have hX_eq : (∑ r : Fin 2, ((1 : ℝ) : ℂ) • ketbra (ψ r)) = ketbra (ψ 0) + ketbra (ψ 1) := by
    rw [Fin.sum_univ_two]; simp
  rw [hX_eq] at hthm1
  have hB_herm := povmBMatrix_isHermitian hM_psd
  have hlem2 := hollow_symmetric_lambdaMax_le (by omega : 2 ≤ 3) hB_herm (povmBMatrix_trace hM_psd)
  have hfrob : realFrobNormSq (povmBMatrix hM_psd) ≤ 2 * (17 / 36 : ℝ) := by
    have hsum17 := qutrit_balanced_povm_sum_le M hM_psd hM_sum hM_tr
    have hB_sq : ∀ i j : Fin 3, i ≠ j →
        (povmBMatrix hM_psd i j) ^ 2 =
          lambdaMax (Matrix.posSemidef_conjTranspose_mul_self (posSqrt (hM_psd i) * posSqrt (hM_psd j))).isHermitian := by
      intro i j hij
      simp only [povmBMatrix, Matrix.of_apply, hij, ↓reduceIte]
      refine Real.sq_sqrt ?_
      unfold lambdaMax
      exact le_trans ((Matrix.posSemidef_conjTranspose_mul_self _).eigenvalues_nonneg 0)
        (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 2)))
    have hsym : ∀ i j : Fin 3, povmBMatrix hM_psd j i = povmBMatrix hM_psd i j := by
      intro i j
      have := congr_fun (congr_fun hB_herm.eq i) j
      simpa [Matrix.conjTranspose_apply] using this
    unfold realFrobNormSq
    simp only [Fin.sum_univ_three]
    have hdiag0 : ∀ i : Fin 3, povmBMatrix hM_psd i i = 0 := fun i => by simp [povmBMatrix]
    rw [hdiag0 0, hdiag0 1, hdiag0 2, hsym 0 1, hsym 0 2, hsym 1 2,
      hB_sq 0 1 (by decide), hB_sq 0 2 (by decide), hB_sq 1 2 (by decide)]
    linarith
  have hlam_le : realLambdaMax hB_herm ≤ Real.sqrt 51 / 9 := by
    have h1 : Real.sqrt (((3 : ℝ) - 1) / (3 : ℝ)) * Real.sqrt (realFrobNormSq (povmBMatrix hM_psd)) ≤
        Real.sqrt (2 / 3) * Real.sqrt (2 * (17 / 36)) := by
      have : ((3 : ℝ) - 1) / (3 : ℝ) = 2 / 3 := by norm_num
      rw [this]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfrob) (Real.sqrt_nonneg _)
    have h2 : Real.sqrt (2 / 3) * Real.sqrt (2 * (17 / 36)) = Real.sqrt 51 / 9 := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3)]
      have harg : (2 / 3 : ℝ) * (2 * (17 / 36)) = 51 / 81 := by norm_num
      rw [harg, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 51),
        show Real.sqrt 81 = 9 by rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    linarith
  have hWtr0 : 0 ≤ W.trace.re := by
    have h1 : W.trace.re = ∑ i : Fin 3, (block W i i).trace.re := by
      simp [Matrix.trace, Matrix.diag, block, Fintype.sum_prod_type, Complex.re_sum]
    rw [h1]
    exact Finset.sum_nonneg fun i _ => posSemidef_trace_re_nonneg (blockPositive_diag_posSemidef hW i)
  exact le_trans hthm1 (mul_le_mul_of_nonneg_right hlam_le hWtr0)

/-- **Theorem 2(b) (`thm:qutrit`):** For every `n ≥ 3` and every `W ∈ W_{3,n}`,
    `μ_1^-(W) + μ_2^-(W) ≤ (√51 / 9) Tr(W) ≤ 0.793493 Tr(W)`. -/
theorem qutrit_mu1_add_mu2_neg_le {n : ℕ} (hn : 3 ≤ n)
    {W : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ} (hW : IsBlockPositive W) :
    have hD : 2 ≤ Fintype.card (Fin 3 × Fin n) := by
      simp only [Fintype.card_prod, Fintype.card_fin]; omega
    eigNegPart hW.1 ⟨0, by omega⟩ + eigNegPart hW.1 ⟨1, by omega⟩ ≤
      (Real.sqrt 51 / 9) * W.trace.re ∧
    (Real.sqrt 51 / 9) * W.trace.re ≤ 0.793493 * W.trace.re := by
  have hD : 2 ≤ Fintype.card (Fin 3 × Fin n) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; omega
  have hWtr0 : 0 ≤ W.trace.re := by
    have h1 : W.trace.re = ∑ i : Fin 3, (block W i i).trace.re := by
      simp [Matrix.trace, Matrix.diag, block, Fintype.sum_prod_type, Complex.re_sum]
    rw [h1]
    exact Finset.sum_nonneg fun i _ => posSemidef_trace_re_nonneg (blockPositive_diag_posSemidef hW i)
  have hnum : Real.sqrt 51 / 9 ≤ 0.793493 := by
    have hsq : (51 : ℝ) ≤ (9 * 0.793493) ^ 2 := by norm_num
    have hrt : Real.sqrt 51 ≤ 9 * 0.793493 := Real.sqrt_le_iff.mpr ⟨by norm_num, hsq⟩
    linarith
  refine ⟨?_, mul_le_mul_of_nonneg_right hnum hWtr0⟩
  let r0 : Fin (Fintype.card (Fin 3 × Fin n)) := ⟨0, by omega⟩
  let r1 : Fin (Fintype.card (Fin 3 × Fin n)) := ⟨1, by omega⟩
  by_cases hμ2 : 0 ≤ eigAsc hW.1 r1
  · -- `μ_2 ≥ 0`: `μ_1^- + μ_2^- = μ_1^- ≤ (1/2) Tr(W) ≤ (√51 / 9) Tr(W)`
    have h2_zero : eigNegPart hW.1 r1 = 0 := max_eq_left (by linarith)
    have h1_vt : eigNegPart hW.1 r0 ≤ (1 / 2 : ℝ) * W.trace.re := by
      have hvt := vidal_tarrach_mu1_neg (m := 3) (n := n) (by omega) hn hW
      linarith
    have hhalf : (1 / 2 : ℝ) ≤ Real.sqrt 51 / 9 := by
      have : (4.5 : ℝ) ^ 2 ≤ 51 := by norm_num
      have : 4.5 ≤ Real.sqrt 51 := Real.le_sqrt_of_sq_le this
      linarith
    rw [h2_zero, add_zero]
    exact le_trans h1_vt (mul_le_mul_of_nonneg_right hhalf hWtr0)
  · -- `μ_1 ≤ μ_2 < 0`: take `P_2` onto the two bottom eigenvectors of `W`
    push Not at hμ2
    have hμ1 : eigAsc hW.1 r0 < 0 := lt_of_le_of_lt (eigAsc_monotone hW.1 (by simp [r0, r1])) hμ2
    have hneg1 : eigNegPart hW.1 r0 = -eigAsc hW.1 r0 := max_eq_right (by linarith)
    have hneg2 : eigNegPart hW.1 r1 = -eigAsc hW.1 r1 := max_eq_right (by linarith)
    rw [hneg1, hneg2]
    let e := Fintype.equivFin (Fin 3 × Fin n)
    let idx0 : Fin 3 × Fin n := e.symm (Tuple.sort (hW.1.eigenvalues ∘ e.symm) r0)
    let idx1 : Fin 3 × Fin n := e.symm (Tuple.sort (hW.1.eigenvalues ∘ e.symm) r1)
    have hidx_ne : idx0 ≠ idx1 := fun h => by
      have h1 := (Tuple.sort (hW.1.eigenvalues ∘ e.symm)).injective (e.symm.injective h)
      have := congrArg Fin.val h1; simp [r0, r1] at this
    let U : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ := hW.1.eigenvectorUnitary
    have hU : U ∈ Matrix.unitaryGroup (Fin 3 × Fin n) ℂ := hW.1.eigenvectorUnitary.2
    let ψ : Fin 2 → Fin 3 × Fin n → ℂ := fun k p => if k = 0 then U p idx0 else U p idx1
    have hψ_on : ∀ a b : Fin 2, star (ψ a) ⬝ᵥ ψ b = if a = b then 1 else 0 := by
      intro a b
      have hcol : ∀ q₁ q₂, star (fun p => U p q₁) ⬝ᵥ (fun p => U p q₂) = if q₁ = q₂ then 1 else 0 := by
        intro q₁ q₂
        have h1 := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff'.mp hU) q₁) q₂
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, dotProduct] using h1
      fin_cases a <;> fin_cases b <;> simp [ψ, hcol, hidx_ne, Ne.symm hidx_ne]
    have htr_P2 : (W * (ketbra (ψ 0) + ketbra (ψ 1))).trace.re = eigAsc hW.1 r0 + eigAsc hW.1 r1 := by
      rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, trace_mul_ketbra, trace_mul_ketbra]
      have heig_col : ∀ q : Fin 3 × Fin n,
          (star (fun p => U p q) ⬝ᵥ W.mulVec (fun p => U p q)).re = hW.1.eigenvalues q := by
        intro q
        have hspec : W = U * Matrix.diagonal (fun p => (hW.1.eigenvalues p : ℂ)) * Uᴴ := by
          simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def] using hW.1.spectral_theorem
        have hWU : W * U = U * Matrix.diagonal (fun p => (hW.1.eigenvalues p : ℂ)) := by
          calc W * U = U * Matrix.diagonal (fun p => (hW.1.eigenvalues p : ℂ)) * (Uᴴ * U) := by
                  conv_lhs => rw [hspec]
                  rw [Matrix.mul_assoc]
            _ = _ := by rw [unitary_conjTranspose_mul hU, Matrix.mul_one]
        have hmv : W.mulVec (fun p => U p q) = (hW.1.eigenvalues q : ℂ) • (fun p => U p q) := by
          ext p
          have hp := congr_fun (congr_fun hWU p) q
          simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, mul_comm] using hp
        rw [hmv]
        have hdot : star (fun p => U p q) ⬝ᵥ ((hW.1.eigenvalues q : ℂ) • (fun p => U p q)) =
            (hW.1.eigenvalues q : ℂ) := by
          have h1 := congr_fun (congr_fun (unitary_conjTranspose_mul hU) q) q
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
          simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul]
          calc ∑ p, star (U p q) * ((hW.1.eigenvalues q : ℂ) * U p q)
              = (hW.1.eigenvalues q : ℂ) * ∑ p, star (U p q) * U p q := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
            _ = (hW.1.eigenvalues q : ℂ) := by rw [h1, mul_one]
        rw [hdot, Complex.ofReal_re]
      simp only [ψ, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
      rw [heig_col idx0, heig_col idx1]
      rfl
    have hbound := qutrit_rank2_projector_bound hn hW ψ hψ_on
    rw [htr_P2] at hbound
    linarith

/-- **Theorem 2(c) (`thm:qutrit`):** For every `n ≥ 3`, the Fourier-balanced two-eigenvalue
    spectrum `λ_FB^{(3,n)}` lies in `AS_{3,n}`. -/
theorem qutrit_fourierBalanced_isAbsSeparable {n : ℕ} (hn : 3 ≤ n) :
    let t : ℝ := 3 * Real.sqrt 51 / 17
    let denom : ℝ := (3 * n : ℝ) + 2 * t
    let l : ℝ := (1 + t) / denom
    let b : ℝ := 1 / denom
    IsAbsSeparable (twoSpikeMat 3 n l l b) := by
  intro t denom l b
  have hD : 2 ≤ 3 * n := by omega
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have hdenom_pos : 0 < denom := by dsimp [denom]; positivity
  rw [isAbsSeparable_iff_spectral_duality (twoSpikeMat_isHermitian 3 n l l b)]
  intro W hW
  rw [twoSpike_spectral_pairing hD (le_refl l) (by
    dsimp [l, b]
    exact div_le_div_of_nonneg_right (by linarith) hdenom_pos.le) hW.1]
  have hdiff : l - b = t / denom := by dsimp [l, b]; ring
  rw [hdiff]
  have h1 := (qutrit_mu1_add_mu2_neg_le hn hW).1
  have hD_card : 2 ≤ Fintype.card (Fin 3 × Fin n) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; omega
  let r0 : Fin (Fintype.card (Fin 3 × Fin n)) := ⟨0, by omega⟩
  let r1 : Fin (Fintype.card (Fin 3 × Fin n)) := ⟨1, by omega⟩
  have hle0 : -eigAsc hW.1 r0 ≤ eigNegPart hW.1 r0 := le_max_right _ _
  have hle1 : -eigAsc hW.1 r1 ≤ eigNegPart hW.1 r1 := le_max_right _ _
  have hts : t * (Real.sqrt 51 / 9) = 1 := by
    dsimp [t]
    have h51 : Real.sqrt 51 * Real.sqrt 51 = 51 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  have hmain : 0 ≤ W.trace.re + t * eigAsc hW.1 r0 + t * eigAsc hW.1 r1 := by
    have hsum : -(eigAsc hW.1 r0 + eigAsc hW.1 r1) ≤ (Real.sqrt 51 / 9) * W.trace.re := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum ht_pos.le
    rw [← mul_assoc, hts, one_mul] at hmul
    linarith
  have heq : b * W.trace.re + t / denom * eigAsc hW.1 r0 + t / denom * eigAsc hW.1 r1 =
      (W.trace.re + t * eigAsc hW.1 r0 + t * eigAsc hW.1 r1) / denom := by
    dsimp [b]; ring
  rw [heq]
  exact div_nonneg hmain hdenom_pos.le

/-- **Theorem 2(c) (`3×3` Benchmarks):** For `n = 3`, `λ_FB^{(3,3)}` achieves
    `λ_1 + λ_2 = (34 + 6√51)/(153 + 6√51) ≥ 0.392387` and purity
    `Tr(ρ^2) ≥ 0.129725 > 1/8`. -/
theorem qutrit_3x3_benchmarks :
    let t : ℝ := 3 * Real.sqrt 51 / 17
    let denom : ℝ := 9 + 2 * t
    let l : ℝ := (1 + t) / denom
    let b : ℝ := 1 / denom
    (l + l = (34 + 6 * Real.sqrt 51) / (153 + 6 * Real.sqrt 51)) ∧
    ((34 + 6 * Real.sqrt 51) / (153 + 6 * Real.sqrt 51) ≥ 0.392387) ∧
    (2 * l ^ 2 + 7 * b ^ 2 ≥ 0.129725) ∧
    ((0.129725 : ℝ) > 1 / 8) := by
  intro t denom l b
  have hs_lo : (7.141428 : ℝ) < Real.sqrt 51 := by
    have : (7.141428 : ℝ) ^ 2 < 51 := by norm_num
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 51 by norm_num), Real.sqrt_nonneg 51]
  have hs_hi : Real.sqrt 51 < 7.141429 := by
    have : (51 : ℝ) < 7.141429 ^ 2 := by norm_num
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 51 by norm_num), Real.sqrt_nonneg 51]
  have hdenom_pos : 0 < 153 + 6 * Real.sqrt 51 := by linarith
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · dsimp [l, denom, t]; field_simp; ring
  · rw [ge_iff_le, le_div_iff₀ hdenom_pos]; linarith
  · have hpur : 2 * l ^ 2 + 7 * b ^ 2 =
        (9 * 17 ^ 2 + 4 * 17 * (3 * Real.sqrt 51) + 2 * (3 * Real.sqrt 51) ^ 2) /
          (153 + 6 * Real.sqrt 51) ^ 2 := by
      dsimp [l, b, denom, t]; field_simp; ring
    rw [hpur, ge_iff_le, le_div_iff₀ (sq_pos_of_pos hdenom_pos)]
    have h51 : Real.sqrt 51 ^ 2 = 51 := Real.sq_sqrt (by norm_num)
    nlinarith

end Theorem2PartsBC

end InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBounds
