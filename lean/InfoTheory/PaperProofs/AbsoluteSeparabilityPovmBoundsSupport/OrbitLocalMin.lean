import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBoundsSupport.Basic
import InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBoundsSupport.Duality
import InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBoundsSupport.Schmidt
import InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBoundsSupport.TwoSpike
import InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBoundsSupport.PovmReduction

/-!
# Companion Primal Result: Separability at Orbit Local Minima

This file formalizes **Theorem 4 (`thm:orbit`)** and its singular-PT `APPT_{m,n}` corollary:
for `2 ≤ m ≤ n`, if `X ∈ H_{m,n}` locally minimizes `f(Y) = λ_min(Y^Γ)` on its global unitary
orbit `{U X Uᴴ : U ∈ U(mn)}`, then `X - f(X) I_{mn} ∈ SEP_{m,n}`. In particular, every
`ρ ∈ APPT_{m,n}` with singular partial transpose (`f(ρ) = 0`) is separable.

The proof follows the 4-step proof in `main.tex`:
- Step 1: 2D Givens rotations give `[X, W] = 0` and weak anti-monotonicity.
- Step 2: Simultaneous diagonalization of `W` and `V ∈ C(W)` + finite exponential sum identity
  principle gives `(V X Vᴴ)^Γ |v⟩ = t |v⟩` for all `V ∈ C(W)`, hence block scalarity in `W`'s
  standard eigenbasis and `R = X - t I ⪰ 0`.
- Step 3: Explicit 4-point finite phase average over `ω ∈ {1, i, -1, -i}` proves
  `H|_{H_act} ∈ SEP_{m,n}`.
- Step 4: Complement `ker W` is handled by scalarity (`r < m`), triviality (`r = m = n`), or
  Corollary 1 (`cas_ratio_isAbsSeparable`) when `r = m < n`.
-/

namespace InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBounds

open scoped Matrix ComplexOrder BigOperators
open Matrix

section BasicHelpers

lemma isHermitian_conj_unitary' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (U : Matrix ι ι ℂ) :
    (U * A * Uᴴ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]

/-- Local minimality of `Y ↦ λ_min(Y^Γ)` on the global unitary orbit of `X`. -/
def IsOrbitLocalMin {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (X : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) (hX : X.IsHermitian) : Prop :=
  haveI : Nonempty (Fin m × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  ∃ ε : ℝ, 0 < ε ∧ ∀ U : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ,
    U ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ →
    (∀ p q, ‖U p q - (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) p q‖ < ε) →
    lambdaMin (partialTranspose_isHermitian hX) ≤
      lambdaMin (partialTranspose_isHermitian (isHermitian_conj_unitary' hX U))

lemma posSemidef_mulVec_eq_zero_of_quad_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (v : ι → ℂ)
    (hquad : (star v ⬝ᵥ A.mulVec v).re = 0) :
    A.mulVec v = 0 := by
  have hsq : posSqrt hA * posSqrt hA = A := posSqrt_mul_self hA
  have hH : (posSqrt hA)ᴴ = posSqrt hA := (posSqrt_posSemidef hA).isHermitian.eq
  have hnorm : ∑ p : ι, ‖(posSqrt hA).mulVec v p‖ ^ 2 = 0 := by
    rw [sum_norm_sq_eq_dotProduct, dotProduct_conjTranspose_mul_self, hH, hsq, hquad]
  have hsqv : (posSqrt hA).mulVec v = 0 := by
    ext p
    have hp : ‖(posSqrt hA).mulVec v p‖ ^ 2 = 0 :=
      le_antisymm (hnorm ▸ Finset.single_le_sum (f := fun q => ‖(posSqrt hA).mulVec v q‖ ^ 2)
        (fun q _ => sq_nonneg _) (Finset.mem_univ p)) (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hp)
  rw [← hsq, ← Matrix.mulVec_mulVec, hsqv, Matrix.mulVec_zero]

lemma exists_unit_eigenvector_lambdaMin {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ∃ v : ι → ℂ, (∑ p : ι, ‖v p‖ ^ 2 = 1) ∧ A.mulVec v = (lambdaMin hA : ℂ) • v := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hA.eigenvalues
  obtain ⟨U, hU_mem, hU_eq⟩ : ∃ U : Matrix ι ι ℂ, U ∈ Matrix.unitaryGroup ι ℂ ∧
      U = (hA.eigenvectorUnitary : Matrix ι ι ℂ) :=
    ⟨hA.eigenvectorUnitary, hA.eigenvectorUnitary.2, rfl⟩
  let v : ι → ℂ := fun p => U p k
  refine ⟨v, ?_, ?_⟩
  · have h1 := congr_fun (congr_fun (unitary_conjTranspose_mul hU_mem) k) k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
    have hre := congrArg Complex.re h1
    rw [Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  · have hspec : A = U * Matrix.diagonal (fun r => (hA.eigenvalues r : ℂ)) * Uᴴ := by
      rw [hU_eq]; simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hA.spectral_theorem
    have hAU : A * U = U * Matrix.diagonal (fun r => (hA.eigenvalues r : ℂ)) := by
      calc A * U = U * Matrix.diagonal (fun r => (hA.eigenvalues r : ℂ)) * (Uᴴ * U) := by
              conv_lhs => rw [hspec]
              rw [Matrix.mul_assoc]
        _ = _ := by rw [unitary_conjTranspose_mul hU_mem, Matrix.mul_one]
    ext p
    have hp := congr_fun (congr_fun hAU p) k
    have hlam_eq : lambdaMin hA = hA.eigenvalues k := hk
    rw [hlam_eq]
    simpa [v, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, mul_comm] using hp

end BasicHelpers

section GivensAndStep1

/-- 2D complex Givens rotation in the `(p, q)` plane (`p ≠ q`) with angle `θ : ℝ` and phase `φ : ℂ`. -/
noncomputable def givensUnitary {ι : Type*} [DecidableEq ι] (p q : ι) (θ : ℝ) (φ : ℂ) :
    Matrix ι ι ℂ :=
  Matrix.of fun a b =>
    if a = p ∧ b = p then (Real.cos θ : ℂ)
    else if a = q ∧ b = q then (Real.cos θ : ℂ)
    else if a = p ∧ b = q then φ * (Real.sin θ : ℂ)
    else if a = q ∧ b = p then -(star φ) * (Real.sin θ : ℂ)
    else if a = b then 1
    else 0

lemma givensUnitary_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p q : ι} (hpq : p ≠ q) (θ : ℝ) {φ : ℂ} (hφ : ‖φ‖ = 1) :
    givensUnitary p q θ φ ∈ Matrix.unitaryGroup ι ℂ := by
  have hφ_mul : φ * star φ = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hφ]; simp
  have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  rw [Matrix.mem_unitaryGroup_iff]
  ext a b
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.one_apply]
  by_cases ha : a = p ∨ a = q
  · have hsupp : ∀ k : ι, k ≠ p → k ≠ q →
        givensUnitary p q θ φ a k * star (givensUnitary p q θ φ b k) = 0 := by
      intro k hkp hkq
      rcases ha with rfl | rfl <;>
        simp [givensUnitary, hpq, Ne.symm hpq, hkp, hkq, Ne.symm hkp, Ne.symm hkq]
    have hsum : ∑ k : ι, givensUnitary p q θ φ a k * star (givensUnitary p q θ φ b k) =
        givensUnitary p q θ φ a p * star (givensUnitary p q θ φ b p) +
        givensUnitary p q θ φ a q * star (givensUnitary p q θ φ b q) := by
      rw [← Finset.sum_subset (s₁ := ({p, q} : Finset ι)) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hpq]
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        exact hsupp k hk.1 hk.2
    rw [hsum]
    rcases ha with ha | ha
    · subst a
      by_cases hbp : b = p
      · subst b
        simp only [givensUnitary, Matrix.of_apply, hpq, Ne.symm hpq, ↓reduceIte, and_self,
          and_false, false_and, star_mul, Complex.star_def, Complex.conj_ofReal]
        have hφ' : φ * (starRingEnd ℂ) φ = 1 := by simpa [Complex.star_def] using hφ_mul
        linear_combination (Real.sin θ : ℂ) ^ 2 * hφ' + hcs
      · by_cases hbq : b = q
        · subst b
          simp only [givensUnitary, Matrix.of_apply, hpq, Ne.symm hpq, ↓reduceIte, and_self,
            and_false, false_and, star_mul, star_neg, Complex.star_def, Complex.conj_ofReal,
            Complex.conj_conj]
          ring
        · simp [givensUnitary, hpq, Ne.symm hpq, hbp, hbq, Ne.symm hbp, Ne.symm hbq]
    · subst a
      by_cases hbp : b = p
      · subst b
        simp only [givensUnitary, Matrix.of_apply, hpq, Ne.symm hpq, ↓reduceIte, and_self,
          and_false, false_and, star_mul, star_neg, Complex.star_def, Complex.conj_ofReal,
          Complex.conj_conj]
        ring
      · by_cases hbq : b = q
        · subst b
          simp only [givensUnitary, Matrix.of_apply, hpq, Ne.symm hpq, ↓reduceIte, and_self,
            and_false, false_and, star_mul, star_neg, Complex.star_def, Complex.conj_ofReal,
            Complex.conj_conj]
          have hφ' : φ * (starRingEnd ℂ) φ = 1 := by simpa [Complex.star_def] using hφ_mul
          linear_combination (Real.sin θ : ℂ) ^ 2 * hφ' + hcs
        · simp [givensUnitary, hpq, Ne.symm hpq, hbp, hbq, Ne.symm hbp, Ne.symm hbq]
  · push Not at ha
    rw [Finset.sum_eq_single a]
    · by_cases hab : a = b
      · subst hab; simp [givensUnitary, ha.1, ha.2]
      · simp [givensUnitary, ha.1, ha.2, hab, Ne.symm hab]
    · intro k _ hka
      simp [givensUnitary, ha.1, ha.2, Ne.symm hka]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma abs_sin_le_abs' (x : ℝ) : |Real.sin x| ≤ |x| := by
  have hnn : ∀ y : ℝ, 0 ≤ y → |Real.sin y| ≤ y := fun y hy => by
    rw [abs_le]; refine ⟨?_, Real.sin_le hy⟩
    by_cases hy1 : y ≤ 1
    · linarith [Real.sin_nonneg_of_nonneg_of_le_pi hy (by linarith [Real.two_le_pi])]
    · linarith [Real.neg_one_le_sin y]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact hnn x hx
  · rw [abs_of_nonpos hx, ← abs_neg, ← Real.sin_neg]; exact hnn (-x) (by linarith)

lemma givensUnitary_entry_bound {ι : Type*} [DecidableEq ι]
    {p q : ι} (hpq : p ≠ q) (θ : ℝ) {φ : ℂ} (hφ : ‖φ‖ = 1) (a b : ι) :
    ‖givensUnitary p q θ φ a b - (1 : Matrix ι ι ℂ) a b‖ ≤ |θ| := by
  have hsin : |Real.sin θ| ≤ |θ| := abs_sin_le_abs' θ
  have hcos : |Real.cos θ - 1| ≤ |θ| := by
    have h1 : Real.cos θ - 1 = -2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul' (θ / 2)
      have hsq := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this
      linarith
    rw [h1, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
    have hs1 : |Real.sin (θ / 2)| ≤ 1 := Real.abs_sin_le_one _
    have hs2 : |Real.sin (θ / 2)| ≤ |θ / 2| := abs_sin_le_abs' (θ / 2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hs2
    nlinarith [abs_nonneg (Real.sin (θ / 2))]
  simp only [givensUnitary, Matrix.of_apply]
  split_ifs with h1 h2 h3 h4 h5
  · rcases h1 with ⟨rfl, rfl⟩
    simp only [Matrix.one_apply_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]; exact hcos
  · rcases h2 with ⟨rfl, rfl⟩
    simp only [Matrix.one_apply_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]; exact hcos
  · rcases h3 with ⟨rfl, rfl⟩
    simp only [Matrix.one_apply_ne hpq, sub_zero, norm_mul, hφ, one_mul, Complex.norm_real,
      Real.norm_eq_abs]; exact hsin
  · rcases h4 with ⟨rfl, rfl⟩
    simp only [Matrix.one_apply_ne (Ne.symm hpq), sub_zero, norm_mul, norm_neg, norm_star, hφ,
      one_mul, Complex.norm_real, Real.norm_eq_abs]; exact hsin
  · subst h5; simp
  · simp [Matrix.one_apply_ne h5]

lemma conj_unitary_close {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℂ} (hQ : Q ∈ Matrix.unitaryGroup ι ℂ)
    {G : Matrix ι ι ℂ} {δ : ℝ} (hδ : 0 ≤ δ) (hG : ∀ a b, ‖G a b - (1 : Matrix ι ι ℂ) a b‖ ≤ δ)
    (a b : ι) :
    ‖(Q * G * Qᴴ) a b - (1 : Matrix ι ι ℂ) a b‖ ≤ (Fintype.card ι : ℝ) ^ 2 * δ := by
  have hQQ : Q * Qᴴ = 1 := unitary_mul_conjTranspose hQ
  have hdiff : Q * G * Qᴴ - 1 = Q * (G - 1) * Qᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQQ]
  have hQ_le1 : ∀ r s : ι, ‖Q r s‖ ≤ 1 := by
    intro r s
    have h1 := congr_fun (congr_fun (unitary_conjTranspose_mul hQ) s) s
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
    have hre := congrArg Complex.re h1
    rw [Complex.re_sum, Complex.one_re] at hre
    have hsum : ∑ k : ι, ‖Q k s‖ ^ 2 = 1 := by
      rw [← hre]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hle : ‖Q r s‖ ^ 2 ≤ 1 :=
      hsum ▸ Finset.single_le_sum (f := fun k => ‖Q k s‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ r)
    nlinarith [norm_nonneg (Q r s)]
  change ‖(Q * G * Qᴴ - 1) a b‖ ≤ _
  rw [hdiff]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sub_apply]
  refine le_trans (norm_sum_le _ _) ?_
  calc ∑ r : ι, ‖(∑ k : ι, Q a k * (G k r - (1 : Matrix ι ι ℂ) k r)) * star (Q b r)‖
      ≤ ∑ r : ι, (Fintype.card ι : ℝ) * δ := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [norm_mul, norm_star]
          have h1 : ‖∑ k : ι, Q a k * (G k r - (1 : Matrix ι ι ℂ) k r)‖ ≤
              (Fintype.card ι : ℝ) * δ := by
            refine le_trans (norm_sum_le _ _) ?_
            calc ∑ k : ι, ‖Q a k * (G k r - (1 : Matrix ι ι ℂ) k r)‖
                ≤ ∑ _k : ι, δ := Finset.sum_le_sum fun k _ => by
                    rw [norm_mul]
                    exact le_trans (mul_le_mul (hQ_le1 a k) (hG k r) (norm_nonneg _) (by norm_num))
                      (by rw [one_mul])
              _ = (Fintype.card ι : ℝ) * δ := by simp
          exact le_trans (mul_le_mul h1 (hQ_le1 b r) (norm_nonneg _) (by positivity))
            (by rw [mul_one])
    _ = (Fintype.card ι : ℝ) ^ 2 * δ := by simp [sq, mul_assoc]

/-- Exact trace shift under a 2D Givens rotation of a Hermitian matrix `X'` against `diag(w)`. -/
private lemma givens_trace_shift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) {X' : Matrix ι ι ℂ} (hX' : X'.IsHermitian)
    {p q : ι} (hpq : p ≠ q) (θ : ℝ) {φ : ℂ} (hφ : ‖φ‖ = 1) :
    (Matrix.diagonal (fun k => (w k : ℂ)) * (givensUnitary p q θ φ * X' * (givensUnitary p q θ φ)ᴴ)).trace.re -
    (Matrix.diagonal (fun k => (w k : ℂ)) * X').trace.re =
    (w p - w q) * (-((X' p p).re - (X' q q).re) * Real.sin θ ^ 2 +
      2 * Real.sin θ * Real.cos θ * (φ * X' q p).re) := by
  let G := givensUnitary p q θ φ
  have hφ_mul : φ * star φ = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hφ]; simp
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hdiag_diff : ∀ k : ι, k ≠ p → k ≠ q → (G * X' * Gᴴ) k k = X' k k := by
    intro k hkp hkq
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, G]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single k]
      · simp [givensUnitary, hkp, hkq]
      · intro r _ hrk; simp [givensUnitary, hkp, hkq, Ne.symm hrk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r _ hrk; simp [givensUnitary, hkp, hkq, Ne.symm hrk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have htr : ∀ A : Matrix ι ι ℂ, (Matrix.diagonal (fun k => (w k : ℂ)) * A).trace.re =
      ∑ k : ι, w k * (A k k).re := by
    intro A
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [htr, htr, ← Finset.sum_sub_distrib]
  have hsum_pq : ∑ k : ι, (w k * ((G * X' * Gᴴ) k k).re - w k * (X' k k).re) =
      (w p * ((G * X' * Gᴴ) p p).re - w p * (X' p p).re) +
      (w q * ((G * X' * Gᴴ) q q).re - w q * (X' q q).re) := by
    rw [← Finset.sum_subset (s₁ := ({p, q} : Finset ι)) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hpq]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [hdiag_diff k hk.1 hk.2, sub_self]
  rw [hsum_pq]
  have hrow_p : ∀ r : ι, r ≠ p → r ≠ q → G p r = 0 := fun r hrp hrq => by
    simp [G, givensUnitary, hpq, hrp, hrq, Ne.symm hrp, Ne.symm hrq]
  have hrow_q : ∀ r : ι, r ≠ p → r ≠ q → G q r = 0 := fun r hrp hrq => by
    simp [G, givensUnitary, hpq, Ne.symm hpq, hrp, hrq, Ne.symm hrp, Ne.symm hrq]
  have hHpq : X' p q = star (X' q p) := by
    have := congr_fun (congr_fun hX'.eq p) q
    simpa [Matrix.conjTranspose_apply] using this.symm
  have hpp_im : (X' p p).im = 0 := by
    have := congrArg Complex.im (congr_fun (congr_fun hX'.eq p) p)
    simp [Matrix.conjTranspose_apply] at this; linarith
  have hqq_im : (X' q q).im = 0 := by
    have := congrArg Complex.im (congr_fun (congr_fun hX'.eq q) q)
    simp [Matrix.conjTranspose_apply] at this; linarith
  have hGXGp : (G * X' * Gᴴ) p p =
      (Real.cos θ : ℂ) ^ 2 * X' p p + (Real.sin θ : ℂ) ^ 2 * X' q q +
      (Real.sin θ : ℂ) * (Real.cos θ : ℂ) * (φ * X' q p + star (φ * X' q p)) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    have h1 : ∀ a : ι, (∑ r : ι, G p r * X' r a) = G p p * X' p a + G p q * X' q a := by
      intro a
      rw [← Finset.sum_subset (s₁ := ({p, q} : Finset ι)) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hpq]
      · intro r _ hr
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        rw [hrow_p r hr.1 hr.2, zero_mul]
    simp_rw [h1]
    rw [← Finset.sum_subset (s₁ := ({p, q} : Finset ι)) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hpq]
      simp only [G, givensUnitary, Matrix.of_apply, hpq, Ne.symm hpq, ↓reduceIte, and_self,
        and_false, false_and, star_mul, Complex.star_def, Complex.conj_ofReal, hHpq]
      have hφ' : φ * (starRingEnd ℂ) φ = 1 := by simpa [Complex.star_def] using hφ_mul
      linear_combination (Real.sin θ : ℂ) ^ 2 * X' q q * hφ'
    · intro a _ ha
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      rw [hrow_p a ha.1 ha.2, star_zero, mul_zero]
  have hGXGq : (G * X' * Gᴴ) q q =
      (Real.sin θ : ℂ) ^ 2 * X' p p + (Real.cos θ : ℂ) ^ 2 * X' q q -
      (Real.sin θ : ℂ) * (Real.cos θ : ℂ) * (φ * X' q p + star (φ * X' q p)) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    have h1 : ∀ a : ι, (∑ r : ι, G q r * X' r a) = G q p * X' p a + G q q * X' q a := by
      intro a
      rw [← Finset.sum_subset (s₁ := ({p, q} : Finset ι)) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hpq]
      · intro r _ hr
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        rw [hrow_q r hr.1 hr.2, zero_mul]
    simp_rw [h1]
    rw [← Finset.sum_subset (s₁ := ({p, q} : Finset ι)) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hpq]
      simp only [G, givensUnitary, Matrix.of_apply, hpq, Ne.symm hpq, ↓reduceIte, and_self,
        and_false, false_and, star_mul, star_neg, star_star, hHpq]
      simp only [Complex.star_def, Complex.conj_ofReal]
      have hφ' : φ * (starRingEnd ℂ) φ = 1 := by simpa [Complex.star_def] using hφ_mul
      linear_combination (Real.sin θ : ℂ) ^ 2 * X' p p * hφ'
    · intro a _ ha
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      rw [hrow_q a ha.1 ha.2, star_zero, mul_zero]
  have hre_p : ((G * X' * Gᴴ) p p).re =
      Real.cos θ ^ 2 * (X' p p).re + Real.sin θ ^ 2 * (X' q q).re +
      2 * Real.sin θ * Real.cos θ * (φ * X' q p).re := by
    rw [hGXGp]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    ring
  have hre_q : ((G * X' * Gᴴ) q q).re =
      Real.sin θ ^ 2 * (X' p p).re + Real.cos θ ^ 2 * (X' q q).re -
      2 * Real.sin θ * Real.cos θ * (φ * X' q p).re := by
    rw [hGXGq]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    ring
  rw [hre_p, hre_q]
  linear_combination (w p * (X' p p).re + w q * (X' q q).re) * hcs

/-- **Step 1 of Theorem 4:** If `X` locally minimizes `U ↦ Re Tr(W (U X Uᴴ))` at `U = 1`, then
    `X * W = W * X` and for any common orthonormal eigenbasis `(w_k, x_k)`,
    `(w_p - w_q) * (x_p - x_q) ≤ 0`. -/
lemma step1_comm_and_antimono {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {X W : Matrix ι ι ℂ} (hX : X.IsHermitian) (hW : W.IsHermitian)
    (hloc : ∃ ε : ℝ, 0 < ε ∧ ∀ U : Matrix ι ι ℂ, U ∈ Matrix.unitaryGroup ι ℂ →
      (∀ p q, ‖U p q - (1 : Matrix ι ι ℂ) p q‖ < ε) →
      (W * X).trace.re ≤ (W * (U * X * Uᴴ)).trace.re) :
    X * W = W * X ∧
    ∀ (P : Matrix ι ι ℂ) (w x : ι → ℝ), P ∈ Matrix.unitaryGroup ι ℂ →
      W = P * Matrix.diagonal (fun k => (w k : ℂ)) * Pᴴ →
      X = P * Matrix.diagonal (fun k => (x k : ℂ)) * Pᴴ →
      ∀ p q : ι, (w p - w q) * (x p - x q) ≤ 0 := by
  obtain ⟨ε, hε, hmin⟩ := hloc
  have hD_pos : (0 : ℝ) < (Fintype.card ι : ℝ) ^ 2 := by positivity
  let δ : ℝ := min (ε / (2 * (Fintype.card ι : ℝ) ^ 2)) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hlocal_rot : ∀ (Q : Matrix ι ι ℂ), Q ∈ Matrix.unitaryGroup ι ℂ →
      ∀ (w : ι → ℝ), W = Q * Matrix.diagonal (fun k => (w k : ℂ)) * Qᴴ →
      ∀ (p q : ι), p ≠ q → ∀ (θ : ℝ), |θ| < δ → ∀ (φ : ℂ), ‖φ‖ = 1 →
        let X' := Qᴴ * X * Q
        0 ≤ (w p - w q) * (-((X' p p).re - (X' q q).re) * Real.sin θ ^ 2 +
          2 * Real.sin θ * Real.cos θ * (φ * X' q p).re) := by
    intro Q hQ w hW_spec p q hpq θ hθ φ hφ X'
    have hX'_H : X'.IsHermitian := by
      have h1 := isHermitian_conj_unitary' hX Qᴴ
      simpa [X', Matrix.conjTranspose_conjTranspose] using h1
    let G := givensUnitary p q θ φ
    have hG_mem : G ∈ Matrix.unitaryGroup ι ℂ := givensUnitary_mem_unitaryGroup hpq θ hφ
    let U := Q * G * Qᴴ
    have hQ' : Qᴴ ∈ Matrix.unitaryGroup ι ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      exact unitary_conjTranspose_mul hQ
    have hU_mem : U ∈ Matrix.unitaryGroup ι ℂ :=
      Submonoid.mul_mem _ (Submonoid.mul_mem _ hQ hG_mem) hQ'
    have hU_close : ∀ a b, ‖U a b - (1 : Matrix ι ι ℂ) a b‖ < ε := by
      intro a b
      have h1 := conj_unitary_close hQ (abs_nonneg θ) (givensUnitary_entry_bound hpq θ hφ) a b
      have h2 : |θ| < ε / (2 * (Fintype.card ι : ℝ) ^ 2) := lt_of_lt_of_le hθ (min_le_left _ _)
      have h3 : (Fintype.card ι : ℝ) ^ 2 * |θ| < ε / 2 := by
        have := mul_lt_mul_of_pos_left h2 hD_pos
        have heq : (Fintype.card ι : ℝ) ^ 2 * (ε / (2 * (Fintype.card ι : ℝ) ^ 2)) = ε / 2 := by
          field_simp [hD_pos.ne']
        linarith
      linarith
    have hle := hmin U hU_mem hU_close
    have hQQ : Qᴴ * Q = 1 := unitary_conjTranspose_mul hQ
    have htr1 : (W * X).trace = (Matrix.diagonal (fun k => (w k : ℂ)) * X').trace := by
      rw [hW_spec]
      calc (Q * Matrix.diagonal (fun k => (w k : ℂ)) * Qᴴ * X).trace
          = (Q * (Matrix.diagonal (fun k => (w k : ℂ)) * Qᴴ * X)).trace := by simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun k => (w k : ℂ)) * Qᴴ * X * Q).trace := Matrix.trace_mul_comm Q _
        _ = (Matrix.diagonal (fun k => (w k : ℂ)) * X').trace := by simp only [X', Matrix.mul_assoc]
    have htr2 : (W * (U * X * Uᴴ)).trace =
        (Matrix.diagonal (fun k => (w k : ℂ)) * (G * X' * Gᴴ)).trace := by
      have hU_H : Uᴴ = Q * Gᴴ * Qᴴ := by
        simp [U, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      have hUXU : Qᴴ * (U * X * Uᴴ) * Q = G * X' * Gᴴ := by
        rw [hU_H]
        calc Qᴴ * (Q * G * Qᴴ * X * (Q * Gᴴ * Qᴴ)) * Q
            = (Qᴴ * Q) * G * (Qᴴ * X * Q) * Gᴴ * (Qᴴ * Q) := by simp only [Matrix.mul_assoc]
          _ = G * X' * Gᴴ := by rw [hQQ, Matrix.one_mul, Matrix.mul_one]
      rw [hW_spec]
      calc (Q * Matrix.diagonal (fun k => (w k : ℂ)) * Qᴴ * (U * X * Uᴴ)).trace
          = (Q * (Matrix.diagonal (fun k => (w k : ℂ)) * Qᴴ * (U * X * Uᴴ))).trace := by
              simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun k => (w k : ℂ)) * Qᴴ * (U * X * Uᴴ) * Q).trace :=
              Matrix.trace_mul_comm Q _
        _ = (Matrix.diagonal (fun k => (w k : ℂ)) * (Qᴴ * (U * X * Uᴴ) * Q)).trace := by
              simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun k => (w k : ℂ)) * (G * X' * Gᴴ)).trace := by rw [hUXU]
    have hshift := givens_trace_shift w hX'_H hpq θ hφ
    rw [htr1, htr2] at hle
    linarith
  -- Part 1: `X * W = W * X`
  have hcomm : X * W = W * X := by
    obtain ⟨Q, hQ_mem, hQ_eq⟩ : ∃ Q : Matrix ι ι ℂ, Q ∈ Matrix.unitaryGroup ι ℂ ∧
        Q = (hW.eigenvectorUnitary : Matrix ι ι ℂ) :=
      ⟨hW.eigenvectorUnitary, hW.eigenvectorUnitary.2, rfl⟩
    let w : ι → ℝ := hW.eigenvalues
    have hW_spec : W = Q * Matrix.diagonal (fun k => (w k : ℂ)) * Qᴴ := by
      rw [hQ_eq]; simpa [w, Matrix.star_eq_conjTranspose, Function.comp_def] using hW.spectral_theorem
    let X' := Qᴴ * X * Q
    have hdiag_comm : X' * Matrix.diagonal (fun k => (w k : ℂ)) =
        Matrix.diagonal (fun k => (w k : ℂ)) * X' := by
      ext q p
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hpq : p = q
      · subst hpq; ring
      · -- Show `(w p - w q) * X' q p = 0` by checking real and imaginary parts
        have hlin_zero : ∀ φ : ℂ, ‖φ‖ = 1 → (w p - w q) * (φ * X' q p).re = 0 := by
          intro φ hφ
          by_contra hne
          let A : ℝ := 2 * (w p - w q) * (φ * X' q p).re
          let B : ℝ := -(w p - w q) * ((X' p p).re - (X' q q).re)
          have hA_ne : A ≠ 0 := by dsimp [A]; rw [mul_assoc]; exact mul_ne_zero (by norm_num) hne
          -- Pick small `θ` of opposite sign to `A` so `B sin²θ + A sinθ cosθ < 0`
          let t0 : ℝ := min (δ / 2) (|A| / (4 * (|B| + 1)))
          have ht0_pos : 0 < t0 := lt_min (by positivity) (div_pos (abs_pos.mpr hA_ne) (by positivity))
          have ht0_lt_δ : t0 < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
          have ht0_le_half : t0 ≤ 1 / 2 := le_trans (le_of_lt ht0_lt_δ) (min_le_right _ _)
          let θ : ℝ := if 0 < A then -t0 else t0
          have hθ_abs : |θ| = t0 := by
            dsimp [θ]; split_ifs <;> simp [abs_of_pos ht0_pos]
          have hrot := hlocal_rot Q hQ_mem w hW_spec p q hpq θ (by rw [hθ_abs]; exact ht0_lt_δ) φ hφ
          have hrot' : 0 ≤ B * Real.sin θ ^ 2 + A * Real.sin θ * Real.cos θ := by
            dsimp [A, B, X'] at hrot ⊢; linarith
          -- On `|θ| ≤ 1/2`, `cos θ ≥ 1/2` and `|sin θ| ≤ t0`, `sin θ ≠ 0` with `sign(sin θ) = sign(θ)`
          have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos θ := by
            have h1 : |Real.cos θ - 1| ≤ |θ| := by
              have hc : Real.cos θ - 1 = -2 * Real.sin (θ / 2) ^ 2 := by
                have := Real.cos_two_mul' (θ / 2)
                have hsq := Real.sin_sq_add_cos_sq (θ / 2)
                rw [show 2 * (θ / 2) = θ by ring] at this; linarith
              rw [hc, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
              have hs1 : |Real.sin (θ / 2)| ≤ 1 := Real.abs_sin_le_one _
              have hs2 : |Real.sin (θ / 2)| ≤ |θ / 2| := abs_sin_le_abs' (θ / 2)
              rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hs2
              nlinarith [abs_nonneg (Real.sin (θ / 2))]
            rw [hθ_abs] at h1
            linarith [(abs_le.mp h1).1]
          have hsin_pos_t0 : 0 < Real.sin t0 :=
            Real.sin_pos_of_pos_of_lt_pi ht0_pos (by linarith [Real.two_le_pi])
          have hsin_abs : |Real.sin θ| = Real.sin t0 := by
            dsimp [θ]; split_ifs
            · rw [Real.sin_neg, abs_neg, abs_of_pos hsin_pos_t0]
            · rw [abs_of_pos hsin_pos_t0]
          have hsin_le_t0 : Real.sin t0 ≤ t0 := le_trans (le_abs_self _) (by
            have := abs_sin_le_abs' t0; rwa [abs_of_pos ht0_pos] at this)
          have hA_sin : A * Real.sin θ = -(|A| * Real.sin t0) := by
            dsimp [θ]; split_ifs with hApos
            · rw [Real.sin_neg, abs_of_pos hApos]; ring
            · have hAneg : A < 0 := lt_of_le_of_ne (not_lt.mp hApos) hA_ne
              rw [abs_of_neg hAneg]; ring
          have hB_bound : B * Real.sin θ ^ 2 ≤ |B| * Real.sin t0 * t0 := by
            calc B * Real.sin θ ^ 2
                ≤ |B| * Real.sin θ ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self B) (sq_nonneg _)
              _ = |B| * (Real.sin t0 * Real.sin t0) := by rw [← sq_abs (Real.sin θ), hsin_abs, sq]
              _ ≤ |B| * (Real.sin t0 * t0) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsin_le_t0 hsin_pos_t0.le) (abs_nonneg B)
              _ = |B| * Real.sin t0 * t0 := by ring
          have ht0_bound : |B| * t0 < |A| / 4 := by
            have h1 : t0 ≤ |A| / (4 * (|B| + 1)) := min_le_right _ _
            have h2 : |B| * t0 ≤ |B| * (|A| / (4 * (|B| + 1))) :=
              mul_le_mul_of_nonneg_left h1 (abs_nonneg B)
            have h3 : |B| * (|A| / (4 * (|B| + 1))) < |A| / 4 := by
              have hposB : (0 : ℝ) < |B| + 1 := by positivity
              rw [show |B| * (|A| / (4 * (|B| + 1))) = |A| / 4 * (|B| / (|B| + 1)) by field_simp [hposB.ne']]
              have hlt1 : |B| / (|B| + 1) < 1 := (div_lt_one hposB).mpr (by linarith)
              have hApos : 0 < |A| / 4 := by positivity
              nlinarith
            linarith
          have hneg : B * Real.sin θ ^ 2 + A * Real.sin θ * Real.cos θ < 0 := by
            rw [hA_sin]
            have h1 : |A| * Real.sin t0 * Real.cos θ ≥ |A| * Real.sin t0 * (1 / 2) :=
              mul_le_mul_of_nonneg_left hcos_ge (mul_nonneg (abs_nonneg A) hsin_pos_t0.le)
            have h4 : |B| * Real.sin t0 * t0 < |A| / 4 * Real.sin t0 := by
              have := mul_lt_mul_of_pos_right ht0_bound hsin_pos_t0
              linarith [show |B| * t0 * Real.sin t0 = |B| * Real.sin t0 * t0 by ring]
            have h5 : |A| * Real.sin t0 * (1 / 2) = 2 * (|A| / 4 * Real.sin t0) := by ring
            have h6 : 0 < |A| / 4 * Real.sin t0 := mul_pos (div_pos (abs_pos.mpr hA_ne) (by norm_num)) hsin_pos_t0
            linarith [hB_bound, h4, h1, h5, h6]
          linarith
        have hre0 : (w p - w q) * (X' q p).re = 0 := by
          simpa using hlin_zero 1 (by simp)
        have him0 : (w p - w q) * (X' q p).im = 0 := by
          have hI := hlin_zero Complex.I (by simp)
          simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] at hI
          linarith
        apply Complex.ext
        · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_mul]
          linarith
        · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero, zero_mul]
          linarith
    have hQQ : Q * Qᴴ = 1 := unitary_mul_conjTranspose hQ_mem
    have hX_eq : X = Q * X' * Qᴴ := by
      simp only [X', Matrix.mul_assoc]
      calc X = (Q * Qᴴ) * X * (Q * Qᴴ) := by rw [hQQ, Matrix.one_mul, Matrix.mul_one]
        _ = Q * (Qᴴ * (X * (Q * Qᴴ))) := by simp only [Matrix.mul_assoc]
    rw [hX_eq, hW_spec]
    calc Q * X' * Qᴴ * (Q * Matrix.diagonal (fun k => (w k : ℂ)) * Qᴴ)
        = Q * X' * (Qᴴ * Q) * Matrix.diagonal (fun k => (w k : ℂ)) * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = Q * (X' * Matrix.diagonal (fun k => (w k : ℂ))) * Qᴴ := by
            rw [unitary_conjTranspose_mul hQ_mem, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal (fun k => (w k : ℂ)) * X') * Qᴴ := by rw [hdiag_comm]
      _ = Q * Matrix.diagonal (fun k => (w k : ℂ)) * (Qᴴ * Q) * X' * Qᴴ := by
            rw [unitary_conjTranspose_mul hQ_mem, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal (fun k => (w k : ℂ)) * Qᴴ * (Q * X' * Qᴴ) := by simp only [Matrix.mul_assoc]
  -- Part 2: Weak anti-monotonicity in any common eigenbasis
  refine ⟨hcomm, fun P w x hP hW_spec hX_spec p q => ?_⟩
  by_cases hpq : p = q
  · subst hpq; simp
  · let θ : ℝ := δ / 2
    have hθ_pos : 0 < θ := by positivity
    have hθ_lt : |θ| < δ := by rw [abs_of_pos hθ_pos]; dsimp [θ]; linarith
    have hrot := hlocal_rot P hP w hW_spec p q hpq θ hθ_lt 1 (by simp)
    have hPP : Pᴴ * P = 1 := unitary_conjTranspose_mul hP
    have hX'_eq : Pᴴ * X * P = Matrix.diagonal (fun k => (x k : ℂ)) := by
      rw [hX_spec]
      calc Pᴴ * (P * Matrix.diagonal (fun k => (x k : ℂ)) * Pᴴ) * P
          = (Pᴴ * P) * Matrix.diagonal (fun k => (x k : ℂ)) * (Pᴴ * P) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun k => (x k : ℂ)) := by rw [hPP, Matrix.one_mul, Matrix.mul_one]
    simp only [hX'_eq, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (Ne.symm hpq),
      Complex.ofReal_re, mul_zero, Complex.zero_re, add_zero] at hrot
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ_pos (by
        have : θ ≤ 1 / 4 := by
          have : δ ≤ 1 / 2 := min_le_right _ _
          dsimp [θ]; linarith
        linarith [Real.two_le_pi])
    have hsin2_pos : 0 < Real.sin θ ^ 2 := sq_pos_of_pos hsin_pos
    nlinarith

end GivensAndStep1

section CommutantContinuation

/-- **Finite Exponential Sum Identity Principle:** If `∑_{ω ∈ S} c ω * exp(i ω u) = 0` for all
    `u ∈ (-δ, δ)` (`δ > 0`), then `c ω = 0` for all `ω ∈ S`. -/
lemma exp_sum_eq_zero_of_nhds :
    ∀ (S : Finset ℝ) (c : ℝ → ℂ) {δ : ℝ}, 0 < δ →
      (∀ u : ℝ, |u| < δ → ∑ ω ∈ S, c ω * Complex.exp (Complex.I * ((ω * u : ℝ) : ℂ)) = 0) →
      ∀ ω ∈ S, c ω = 0 := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _ _ _ _ _ h; exact absurd h (Finset.notMem_empty _)
  | insert ω₀ S hω₀ ih =>
    intro c δ hδ hzero
    -- Multiply by `exp(-i ω₀ u)` to isolate `c ω₀`
    have hshift : ∀ u : ℝ, |u| < δ →
        c ω₀ + ∑ ω ∈ S, c ω * Complex.exp (Complex.I * (((ω - ω₀) * u : ℝ) : ℂ)) = 0 := by
      intro u hu
      have h0 := hzero u hu
      rw [Finset.sum_insert hω₀] at h0
      have hmul := congrArg (fun z : ℂ => z * Complex.exp (-(Complex.I * ((ω₀ * u : ℝ) : ℂ)))) h0
      simp only [zero_mul, add_mul, Finset.sum_mul] at hmul
      have hterm0 : c ω₀ * Complex.exp (Complex.I * ((ω₀ * u : ℝ) : ℂ)) *
          Complex.exp (-(Complex.I * ((ω₀ * u : ℝ) : ℂ))) = c ω₀ := by
        rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      have hterm : ∀ ω ∈ S,
          c ω * Complex.exp (Complex.I * ((ω * u : ℝ) : ℂ)) *
            Complex.exp (-(Complex.I * ((ω₀ * u : ℝ) : ℂ))) =
          c ω * Complex.exp (Complex.I * (((ω - ω₀) * u : ℝ) : ℂ)) := by
        intro ω _
        rw [mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast; ring
      rw [hterm0, Finset.sum_congr rfl hterm] at hmul
      exact hmul
    -- Differentiate at every `u ∈ (-δ, δ)`
    have hderiv_zero : ∀ u : ℝ, |u| < δ →
        ∑ ω ∈ S, (c ω * (Complex.I * ((ω - ω₀ : ℝ) : ℂ))) *
          Complex.exp (Complex.I * (((ω - ω₀) * u : ℝ) : ℂ)) = 0 := by
      intro u hu
      let f : ℝ → ℂ := fun t =>
        c ω₀ + ∑ ω ∈ S, c ω * Complex.exp (Complex.I * (((ω - ω₀) * t : ℝ) : ℂ))
      have hderiv_f : HasDerivAt f
          (∑ ω ∈ S, (c ω * (Complex.I * ((ω - ω₀ : ℝ) : ℂ))) *
            Complex.exp (Complex.I * (((ω - ω₀) * u : ℝ) : ℂ))) u := by
        have hsum_d : HasDerivAt
            (fun t : ℝ => ∑ ω ∈ S, c ω * Complex.exp (Complex.I * (((ω - ω₀) * t : ℝ) : ℂ)))
            (∑ ω ∈ S, (c ω * (Complex.I * ((ω - ω₀ : ℝ) : ℂ))) *
              Complex.exp (Complex.I * (((ω - ω₀) * u : ℝ) : ℂ))) u := by
          have hterm_d : ∀ ω ∈ S, HasDerivAt
              (fun t : ℝ => c ω * Complex.exp (Complex.I * (((ω - ω₀) * t : ℝ) : ℂ)))
              ((c ω * (Complex.I * ((ω - ω₀ : ℝ) : ℂ))) *
                Complex.exp (Complex.I * (((ω - ω₀) * u : ℝ) : ℂ))) u := by
            intro ω _
            have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
            have h2 : HasDerivAt (fun t : ℝ => (Complex.I * ((ω - ω₀ : ℝ) : ℂ)) * (t : ℂ))
                (Complex.I * ((ω - ω₀ : ℝ) : ℂ)) u := by
              simpa [mul_one] using h1.const_mul (Complex.I * ((ω - ω₀ : ℝ) : ℂ))
            have h3 : HasDerivAt (fun t : ℝ => Complex.exp ((Complex.I * ((ω - ω₀ : ℝ) : ℂ)) * (t : ℂ)))
                (Complex.exp ((Complex.I * ((ω - ω₀ : ℝ) : ℂ)) * (u : ℂ)) *
                  (Complex.I * ((ω - ω₀ : ℝ) : ℂ))) u := h2.cexp
            have h4 := h3.const_mul (c ω)
            have hfun : (fun t : ℝ => c ω * Complex.exp ((Complex.I * ((ω - ω₀ : ℝ) : ℂ)) * (t : ℂ))) =
                (fun t : ℝ => c ω * Complex.exp (Complex.I * (((ω - ω₀) * t : ℝ) : ℂ))) := by
              ext t; push_cast; ring_nf
            rw [hfun] at h4
            convert h4 using 1
            push_cast; ring
          simpa using HasDerivAt.fun_sum hterm_d
        simpa [f] using hsum_d.const_add (c ω₀)
      have hfeq : f =ᶠ[nhds u] (fun _ => (0 : ℂ)) := by
        rw [Filter.eventuallyEq_iff_exists_mem]
        refine ⟨Set.Ioo (-δ) δ, Ioo_mem_nhds (by linarith [(abs_lt.mp hu).1])
          (by linarith [(abs_lt.mp hu).2]), fun t ht => hshift t (abs_lt.mpr ht)⟩
      have hderiv_0 : HasDerivAt f 0 u := (hasDerivAt_const u (0 : ℂ)).congr_of_eventuallyEq hfeq
      exact hderiv_f.unique hderiv_0
    -- Apply IH to `S` after multiplying back by `exp(i ω₀ u)`
    have hS_zero : ∀ u : ℝ, |u| < δ →
        ∑ ω ∈ S, (c ω * (Complex.I * ((ω - ω₀ : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((ω * u : ℝ) : ℂ)) = 0 := by
      intro u hu
      have h0 := hderiv_zero u hu
      have hmul := congrArg (fun z : ℂ => z * Complex.exp (Complex.I * ((ω₀ * u : ℝ) : ℂ))) h0
      simp only [zero_mul, Finset.sum_mul] at hmul
      rw [← hmul]
      refine Finset.sum_congr rfl fun ω _ => ?_
      symm
      rw [mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hcoeff_S : ∀ ω ∈ S, c ω = 0 := by
      intro ω hω
      have hprod := ih (fun ω => c ω * (Complex.I * ((ω - ω₀ : ℝ) : ℂ))) hδ hS_zero ω hω
      have hne : ω - ω₀ ≠ 0 := sub_ne_zero.mpr (fun h => hω₀ (h ▸ hω))
      have hneC : Complex.I * ((ω - ω₀ : ℝ) : ℂ) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hne)
      exact (mul_eq_zero.mp hprod).resolve_right hneC
    intro ω hω
    rcases Finset.mem_insert.mp hω with hω_eq | hωS
    · rw [hω_eq]
      have h0 := hshift 0 (by simpa using hδ)
      have hsum0 : ∑ ω' ∈ S, c ω' * Complex.exp (Complex.I * (((ω' - ω₀) * 0 : ℝ) : ℂ)) = 0 :=
        Finset.sum_eq_zero fun ω' hω' => by rw [hcoeff_S ω' hω', zero_mul]
      rw [hsum0, add_zero] at h0
      exact h0
    · exact hcoeff_S ω hωS

/-- Simultaneous unitary diagonalization of a Hermitian matrix `W` and a commuting unitary `V`
    (`V * W = W * V`). -/
lemma exists_simultaneous_diag_hermitian_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W V : Matrix ι ι ℂ} (hW : W.IsHermitian) (hV : V ∈ Matrix.unitaryGroup ι ℂ)
    (hcomm : V * W = W * V) :
    ∃ (Q : Matrix ι ι ℂ) (w : ι → ℝ) (μ : ι → ℂ),
      Q ∈ Matrix.unitaryGroup ι ℂ ∧
      (∀ k, ‖μ k‖ = 1) ∧
      W = Q * Matrix.diagonal (fun k => (w k : ℂ)) * Qᴴ ∧
      V = Q * Matrix.diagonal μ * Qᴴ := by
  -- Diagonalize `W = U * diag(w) * Uᴴ`, then `V' = Uᴴ * V * U` is block-diagonal in `W`'s eigenspaces.
  -- Even simpler: diagonalize `V` via `unitary_diagonalization`? No, `V` commutes with `W`,
  -- so `H = (V + Vᴴ)/2` and `K = -i(V - Vᴴ)/2` commute with `W` and with each other.
  -- Here we directly diagonalize `V' = Uᴴ V U` inside each `W`-eigenspace by applying
  -- `unitary_diagonalization` to `V` restricted to each eigenspace, OR just prove the
  -- 3-operator simultaneous orthonormal eigenbasis lemma!
  -- Let's use the 3-operator induction on `n = finrank E` (reusing `toEuclideanLin_isSymmetric`).
  have hV1 : V * Vᴴ = 1 := unitary_mul_conjTranspose hV
  have hV2 : Vᴴ * V = 1 := unitary_conjTranspose_mul hV
  have hcomm_H : Vᴴ * W = W * Vᴴ := by
    calc Vᴴ * W = Vᴴ * (W * (V * Vᴴ)) := by rw [hV1, Matrix.mul_one]
      _ = Vᴴ * ((W * V) * Vᴴ) := by simp only [Matrix.mul_assoc]
      _ = Vᴴ * ((V * W) * Vᴴ) := by rw [← hcomm]
      _ = (Vᴴ * V) * W * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = W * Vᴴ := by rw [hV2, Matrix.one_mul]
  let H : Matrix ι ι ℂ := (1 / 2 : ℂ) • (V + Vᴴ)
  let K : Matrix ι ι ℂ := (-(Complex.I / 2)) • (V - Vᴴ)
  have hH : H.IsHermitian := by
    ext i j
    simp only [H, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      star_mul, star_add, star_div₀, star_one, star_ofNat, star_star]; ring
  have hK : K.IsHermitian := by
    ext i j
    simp only [K, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      star_mul, star_sub, star_neg, star_div₀, Complex.star_def, Complex.conj_I, map_ofNat,
      Complex.conj_conj]; ring
  have hWH : W * H = H * W := by
    simp only [H, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hcomm, hcomm_H]
  have hWK : W * K = K * W := by
    simp only [K, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hcomm, hcomm_H]
  have hHK : H * K = K * H := by
    have h1 : (V + Vᴴ) * (V - Vᴴ) = (V - Vᴴ) * (V + Vᴴ) := by
      rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
        Matrix.mul_add, hV1, hV2]; abel
    simp only [H, K, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h1]; rw [mul_comm]
  have hV_eq : V = H + Complex.I • K := by
    ext i j
    simp only [H, K, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.conjTranspose_apply]
    linear_combination (1 / 2 : ℂ) * (V i j - star (V j i)) * Complex.I_sq
  -- 3-operator simultaneous orthonormal eigenbasis by strong induction on `finrank`
  have h3 : ∀ (n : ℕ) (E : Type _) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [FiniteDimensional ℂ E], Module.finrank ℂ E = n →
      ∀ (f g h : E →ₗ[ℂ] E), f.IsSymmetric → g.IsSymmetric → h.IsSymmetric →
      f ∘ₗ g = g ∘ₗ f → f ∘ₗ h = h ∘ₗ f → g ∘ₗ h = h ∘ₗ g →
      ∃ (v : Fin n → E) (a b c : Fin n → ℝ), Orthonormal ℂ v ∧
        (∀ i, f (v i) = (a i : ℂ) • v i) ∧
        (∀ i, g (v i) = (b i : ℂ) • v i) ∧
        (∀ i, h (v i) = (c i : ℂ) • v i) := by
    intro n
    induction n with
    | zero =>
      intro E _ _ _ _ _ _ _ _ _ _ _ _ _
      exact ⟨Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
        by rw [orthonormal_iff_ite]; intro i; exact Fin.elim0 i,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ n ih =>
      intro E _ _ _ hfin f g h hf hg hh hfg hfh hgh
      haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hfin]; omega)
      -- Common eigenvector of `(f, g, h)`: first eigenspace `S1` of `f`, then eigenspace `S2 ⊆ S1`
      -- of `g|_{S1}`, then eigenvector of `h|_{S2}`!
      let bf := hf.eigenvectorBasis hfin
      let μ₁ : ℝ := hf.eigenvalues hfin ⟨0, Nat.zero_lt_succ n⟩
      let S₁ : Submodule ℂ E := Module.End.eigenspace f (μ₁ : ℂ)
      have hS₁_nt : Nontrivial S₁ := by
        refine ⟨⟨bf ⟨0, Nat.zero_lt_succ n⟩, ?_⟩, 0, ?_⟩
        · rw [Module.End.mem_eigenspace_iff]
          exact hf.apply_eigenvectorBasis hfin ⟨0, Nat.zero_lt_succ n⟩
        · intro heq
          have h0 : bf ⟨0, Nat.zero_lt_succ n⟩ = 0 := congrArg Subtype.val heq
          have hnorm := bf.orthonormal.1 ⟨0, Nat.zero_lt_succ n⟩
          rw [h0, norm_zero] at hnorm; norm_num at hnorm
      have hS₁_pos : 0 < Module.finrank ℂ S₁ := Module.finrank_pos
      have hg_inv1 : ∀ x ∈ S₁, g x ∈ S₁ := fun x hx => by
        rw [Module.End.mem_eigenspace_iff] at hx ⊢
        calc f (g x) = (f ∘ₗ g) x := rfl
          _ = (g ∘ₗ f) x := by rw [hfg]
          _ = g (f x) := rfl
          _ = g ((μ₁ : ℂ) • x) := by rw [hx]
          _ = (μ₁ : ℂ) • g x := map_smul g _ _
      have hh_inv1 : ∀ x ∈ S₁, h x ∈ S₁ := fun x hx => by
        rw [Module.End.mem_eigenspace_iff] at hx ⊢
        calc f (h x) = (f ∘ₗ h) x := rfl
          _ = (h ∘ₗ f) x := by rw [hfh]
          _ = h (f x) := rfl
          _ = h ((μ₁ : ℂ) • x) := by rw [hx]
          _ = (μ₁ : ℂ) • h x := map_smul h _ _
      let g₁ : S₁ →ₗ[ℂ] S₁ := g.restrict hg_inv1
      let h₁ : S₁ →ₗ[ℂ] S₁ := h.restrict hh_inv1
      have hg₁_sym : g₁.IsSymmetric := fun x y => hg x.1 y.1
      have hh₁_sym : h₁.IsSymmetric := fun x y => hh x.1 y.1
      have hgh₁ : g₁ ∘ₗ h₁ = h₁ ∘ₗ g₁ := by
        ext x; exact congrArg (fun T : E →ₗ[ℂ] E => T x.1) hgh
      let bg₁ := hg₁_sym.eigenvectorBasis (rfl : Module.finrank ℂ S₁ = Module.finrank ℂ S₁)
      let μ₂ : ℝ := hg₁_sym.eigenvalues rfl ⟨0, hS₁_pos⟩
      let S₂ : Submodule ℂ S₁ := Module.End.eigenspace g₁ (μ₂ : ℂ)
      have hS₂_nt : Nontrivial S₂ := by
        refine ⟨⟨bg₁ ⟨0, hS₁_pos⟩, ?_⟩, 0, ?_⟩
        · rw [Module.End.mem_eigenspace_iff]
          exact hg₁_sym.apply_eigenvectorBasis rfl ⟨0, hS₁_pos⟩
        · intro heq
          have h0 : bg₁ ⟨0, hS₁_pos⟩ = 0 := congrArg Subtype.val heq
          have hnorm := bg₁.orthonormal.1 ⟨0, hS₁_pos⟩
          rw [h0, norm_zero] at hnorm; norm_num at hnorm
      have hS₂_pos : 0 < Module.finrank ℂ S₂ := Module.finrank_pos
      have hh_inv2 : ∀ x ∈ S₂, h₁ x ∈ S₂ := fun x hx => by
        rw [Module.End.mem_eigenspace_iff] at hx ⊢
        calc g₁ (h₁ x) = (g₁ ∘ₗ h₁) x := rfl
          _ = (h₁ ∘ₗ g₁) x := by rw [hgh₁]
          _ = h₁ (g₁ x) := rfl
          _ = h₁ ((μ₂ : ℂ) • x) := by rw [hx]
          _ = (μ₂ : ℂ) • h₁ x := map_smul h₁ _ _
      let h₂ : S₂ →ₗ[ℂ] S₂ := h₁.restrict hh_inv2
      have hh₂_sym : @LinearMap.IsSymmetric ℂ S₂ _ _ _ h₂ := fun x y => hh₁_sym x.1 y.1
      let bh₂ := hh₂_sym.eigenvectorBasis (rfl : Module.finrank ℂ S₂ = Module.finrank ℂ S₂)
      let μ₃ : ℝ := hh₂_sym.eigenvalues rfl ⟨0, hS₂_pos⟩
      let e0_2 : S₂ := bh₂ ⟨0, hS₂_pos⟩
      let e0 : E := e0_2.1.1
      have he0_norm : ‖e0‖ = 1 := bh₂.orthonormal.1 ⟨0, hS₂_pos⟩
      have he0_f : f e0 = (μ₁ : ℂ) • e0 := (Module.End.mem_eigenspace_iff.mp e0_2.1.2)
      have he0_g : g e0 = (μ₂ : ℂ) • e0 :=
        congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp e0_2.2)
      have he0_h : h e0 = (μ₃ : ℂ) • e0 :=
        congrArg (fun z : S₂ => z.1.1) (hh₂_sym.apply_eigenvectorBasis rfl ⟨0, hS₂_pos⟩)
      -- Orthogonal complement `K_sub = (span {e0})ᗮ`
      let K_sub : Submodule ℂ E := (Submodule.span ℂ ({e0} : Set E))ᗮ
      have hspan_dim : Module.finrank ℂ (Submodule.span ℂ ({e0} : Set E)) = 1 := by
        have he0_ne : e0 ≠ 0 := by intro h0; rw [h0, norm_zero] at he0_norm; norm_num at he0_norm
        exact finrank_span_singleton he0_ne
      have hK_dim : Module.finrank ℂ K_sub = n := by
        have := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℂ ({e0} : Set E))
        dsimp only [K_sub]
        rw [hspan_dim, hfin] at this
        omega
      have hinvK : ∀ (T : E →ₗ[ℂ] E) (lam0 : ℝ), T.IsSymmetric → T e0 = (lam0 : ℂ) • e0 →
          ∀ x ∈ K_sub, T x ∈ K_sub := by
        intro T lam0 hT hTe0 x hx
        rw [Submodule.mem_orthogonal] at hx ⊢
        intro y hy
        rw [Submodule.mem_span_singleton] at hy
        rcases hy with ⟨c, rfl⟩
        rw [inner_smul_left, ← hT, hTe0, inner_smul_left]
        have hx0 : inner ℂ e0 x = 0 := hx e0 (Submodule.subset_span rfl)
        rw [hx0, mul_zero, mul_zero]
      let fK : K_sub →ₗ[ℂ] K_sub := f.restrict (hinvK f μ₁ hf he0_f)
      let gK : K_sub →ₗ[ℂ] K_sub := g.restrict (hinvK g μ₂ hg he0_g)
      let hK_lin : K_sub →ₗ[ℂ] K_sub := h.restrict (hinvK h μ₃ hh he0_h)
      obtain ⟨vK, aK, bK, cK, hvK_on, hvK_f, hvK_g, hvK_h⟩ :=
        ih K_sub hK_dim fK gK hK_lin
          (fun x y => hf x.1 y.1) (fun x y => hg x.1 y.1) (fun x y => hh x.1 y.1)
          (by ext x; exact congrArg (fun T : E →ₗ[ℂ] E => T x.1) hfg)
          (by ext x; exact congrArg (fun T : E →ₗ[ℂ] E => T x.1) hfh)
          (by ext x; exact congrArg (fun T : E →ₗ[ℂ] E => T x.1) hgh)
      let v : Fin (n + 1) → E := Fin.cons e0 (fun i => (vK i : E))
      let a : Fin (n + 1) → ℝ := Fin.cons μ₁ aK
      let b : Fin (n + 1) → ℝ := Fin.cons μ₂ bK
      let c : Fin (n + 1) → ℝ := Fin.cons μ₃ cK
      refine ⟨v, a, b, c, ?_, ?_, ?_, ?_⟩
      · rw [orthonormal_iff_ite]
        intro i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · simp [v, inner_self_eq_norm_sq_to_K, he0_norm]
        · simp only [v, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero _).symm, ↓reduceIte]
          exact (Submodule.mem_orthogonal _ _).mp (vK j').2 e0 (Submodule.subset_span rfl)
        · simp only [v, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, ↓reduceIte]
          rw [← inner_conj_symm,
            (Submodule.mem_orthogonal _ _).mp (vK i').2 e0 (Submodule.subset_span rfl), map_zero]
        · simp only [v, Fin.cons_succ, Fin.succ_inj]
          exact (orthonormal_iff_ite.mp hvK_on) i' j'
      · intro i; refine Fin.cases he0_f (fun i' => congrArg Subtype.val (hvK_f i')) i
      · intro i; refine Fin.cases he0_g (fun i' => congrArg Subtype.val (hvK_g i')) i
      · intro i; refine Fin.cases he0_h (fun i' => congrArg Subtype.val (hvK_h i')) i
  -- Apply `h3` to `W, H, K` on `EuclideanSpace ℂ ι`
  let E := EuclideanSpace ℂ ι
  have hfin : Module.finrank ℂ E = Fintype.card ι := finrank_euclideanSpace
  obtain ⟨v, a, b, c, hv_on, hv_W, hv_H, hv_K⟩ := h3 (Fintype.card ι) E hfin
    (Matrix.toEuclideanLin W) (Matrix.toEuclideanLin H) (Matrix.toEuclideanLin K)
    (toEuclideanLin_isSymmetric hW) (toEuclideanLin_isSymmetric hH) (toEuclideanLin_isSymmetric hK)
    (by ext x i; change (W.mulVec (H.mulVec x.ofLp)) i = (H.mulVec (W.mulVec x.ofLp)) i
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hWH])
    (by ext x i; change (W.mulVec (K.mulVec x.ofLp)) i = (K.mulVec (W.mulVec x.ofLp)) i
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hWK])
    (by ext x i; change (H.mulVec (K.mulVec x.ofLp)) i = (K.mulVec (H.mulVec x.ofLp)) i
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hHK])
  let e := Fintype.equivFin ι
  let Q : Matrix ι ι ℂ := Matrix.of fun p q => (v (e q)).ofLp p
  have hQ_mem : Q ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext p q
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Q, Matrix.of_apply, Matrix.one_apply]
    have hinner : ∑ r : ι, star ((v (e p)).ofLp r) * (v (e q)).ofLp r = inner ℂ (v (e p)) (v (e q)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun r _ => mul_comm _ _
    rw [hinner, (orthonormal_iff_ite.mp hv_on) (e p) (e q)]
    simp [e.injective.eq_iff]
  let w : ι → ℝ := fun k => a (e k)
  let μ : ι → ℂ := fun k => (b (e k) : ℂ) + Complex.I * (c (e k) : ℂ)
  have hQQ : Q * Qᴴ = 1 := unitary_mul_conjTranspose hQ_mem
  have hdiag_mat : ∀ (M : Matrix ι ι ℂ) (d : ι → ℂ),
      (∀ k, (Matrix.toEuclideanLin M) (v (e k)) = d k • v (e k)) →
      M = Q * Matrix.diagonal d * Qᴴ := by
    intro M d hMd
    have hMQ : M * Q = Q * Matrix.diagonal d := by
      ext p q
      have h1 : (M * Q) p q = (M.mulVec (v (e q)).ofLp) p := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Q]
      have h2 : (M.mulVec (v (e q)).ofLp) p = (d q • v (e q)).ofLp p :=
        congrArg (fun z : E => z.ofLp p) (hMd q)
      rw [h1, h2]
      change d q * (v (e q)).ofLp p = _
      simp [Matrix.mul_apply, Matrix.diagonal_apply, Q, mul_comm]
    calc M = M * (Q * Qᴴ) := by rw [hQQ, Matrix.mul_one]
      _ = (M * Q) * Qᴴ := by rw [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal d * Qᴴ := by rw [hMQ]
  have hW_spec : W = Q * Matrix.diagonal (fun k => (w k : ℂ)) * Qᴴ :=
    hdiag_mat W (fun k => (w k : ℂ)) (fun k => hv_W (e k))
  have hV_spec : V = Q * Matrix.diagonal μ * Qᴴ := by
    refine hdiag_mat V μ fun k => ?_
    have h1 : (Matrix.toEuclideanLin V) (v (e k)) =
        (Matrix.toEuclideanLin H) (v (e k)) + Complex.I • (Matrix.toEuclideanLin K) (v (e k)) := by
      ext p
      change (V.mulVec (v (e k)).ofLp) p =
        (H.mulVec (v (e k)).ofLp) p + Complex.I * (K.mulVec (v (e k)).ofLp) p
      rw [hV_eq, Matrix.add_mulVec, Pi.add_apply]
      congr 1
      simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    rw [h1, hv_H (e k), hv_K (e k), smul_smul, ← add_smul]
  have hμ_norm : ∀ k, ‖μ k‖ = 1 := by
    intro k
    have hQ1 : Qᴴ * Q = 1 := unitary_conjTranspose_mul hQ_mem
    have h1 : (Q * Matrix.diagonal μ * Qᴴ)ᴴ * (Q * Matrix.diagonal μ * Qᴴ) = 1 := by
      rw [← hV_spec]; exact hV2
    have h2 : Matrix.diagonal (fun j => star (μ j) * μ j) = (1 : Matrix ι ι ℂ) := by
      have hconj : (Q * Matrix.diagonal μ * Qᴴ)ᴴ = Q * Matrix.diagonal (star μ) * Qᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
      calc Matrix.diagonal (fun j => star (μ j) * μ j)
          = Matrix.diagonal (star μ) * Matrix.diagonal μ := by
              rw [Matrix.diagonal_mul_diagonal]; rfl
        _ = 1 * Matrix.diagonal (star μ) * 1 * Matrix.diagonal μ * 1 := by
              simp only [Matrix.one_mul, Matrix.mul_one]
        _ = (Qᴴ * Q) * Matrix.diagonal (star μ) * (Qᴴ * Q) * Matrix.diagonal μ * (Qᴴ * Q) := by
              rw [hQ1]
        _ = Qᴴ * ((Q * Matrix.diagonal (star μ) * Qᴴ) * (Q * Matrix.diagonal μ * Qᴴ)) * Q := by
              simp only [Matrix.mul_assoc]
        _ = Qᴴ * ((Q * Matrix.diagonal μ * Qᴴ)ᴴ * (Q * Matrix.diagonal μ * Qᴴ)) * Q := by
              rw [← hconj]
        _ = 1 := by rw [h1, Matrix.mul_one, hQ1]
    have hk := congr_fun (congr_fun h2 k) k
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Complex.star_def] at hk
    have hnormSq : Complex.normSq (μ k) = 1 := by
      have := congrArg Complex.re hk
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.one_re] at this
      exact this
    rw [Complex.norm_def, hnormSq, Real.sqrt_one]
  exact ⟨Q, w, μ, hQ_mem, hμ_norm, hW_spec, hV_spec⟩

/-- **Step 2a of Theorem 4 (Commutant Continuation):**
    If `X` locally minimizes `λ_min(Y^Γ)` on its orbit with unit ground eigenvector `v` of `X^Γ`
    (`X^Γ v = t v`) and `W = (|v⟩⟨v|)^Γ`, then for EVERY `V ∈ C(W)` (unitary commuting with `W`),
    `(V X Vᴴ)^Γ v = t • v`. -/
lemma step2_commutant_continuation {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {X : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hX : X.IsHermitian)
    (hloc : IsOrbitLocalMin hm hn X hX)
    (v : Fin m × Fin n → ℂ) (hv_norm : ∑ p, ‖v p‖ ^ 2 = 1)
    (hv_eig : (partialTranspose X).mulVec v =
      (@lambdaMin (Fin m × Fin n) _ _ ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩ _ (partialTranspose_isHermitian hX) : ℂ) • v)
    {V : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ)
    (hV_comm : V * partialTranspose (ketbra v) = partialTranspose (ketbra v) * V) :
    (partialTranspose (V * X * Vᴴ)).mulVec v =
      (@lambdaMin (Fin m × Fin n) _ _ ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩ _ (partialTranspose_isHermitian hX) : ℂ) • v := by
  haveI : Nonempty (Fin m × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  let t : ℝ := lambdaMin (partialTranspose_isHermitian hX)
  let W : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ := partialTranspose (ketbra v)
  have hW : W.IsHermitian := partialTranspose_isHermitian (ketbra_isHermitian v)
  obtain ⟨ε, hε, hmin⟩ := hloc
  obtain ⟨Q, w, μ, hQ_mem, hμ_norm, hW_spec, hV_spec⟩ :=
    exists_simultaneous_diag_hermitian_unitary hW hV hV_comm
  let θ : Fin m × Fin n → ℝ := fun k => Complex.arg (μ k)
  have hμ_exp : ∀ k, Complex.exp (Complex.I * (θ k : ℂ)) = μ k := by
    intro k
    have h1 := Complex.norm_mul_exp_arg_mul_I (μ k)
    rw [hμ_norm k, Complex.ofReal_one, one_mul, mul_comm] at h1
    exact h1
  let Vu : ℝ → Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ := fun u =>
    Q * Matrix.diagonal (fun k => Complex.exp (Complex.I * ((θ k * u : ℝ) : ℂ))) * Qᴴ
  have hVu_unit : ∀ u : ℝ, Vu u ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ := by
    intro u
    rw [Matrix.mem_unitaryGroup_iff]
    have hQQ : Qᴴ * Q = 1 := unitary_conjTranspose_mul hQ_mem
    have hQQ' : Q * Qᴴ = 1 := unitary_mul_conjTranspose hQ_mem
    have hD1 : Matrix.diagonal (fun k => Complex.exp (Complex.I * ((θ k * u : ℝ) : ℂ))) *
        (Matrix.diagonal (fun k => Complex.exp (Complex.I * ((θ k * u : ℝ) : ℂ))))ᴴ = 1 := by
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      ext a b; by_cases h : a = b
      · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply,
          Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
          ← Complex.exp_add]
        have : Complex.I * ↑(θ a * u) + -Complex.I * ↑(θ a * u) = 0 := by ring
        rw [this, Complex.exp_zero]
      · simp [h]
    calc Vu u * (Vu u)ᴴ
        = Q * Matrix.diagonal (fun k => Complex.exp (Complex.I * ((θ k * u : ℝ) : ℂ))) * (Qᴴ * Q) *
            (Matrix.diagonal (fun k => Complex.exp (Complex.I * ((θ k * u : ℝ) : ℂ))))ᴴ * Qᴴ := by
              simp only [Vu, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal (fun k => Complex.exp (Complex.I * ((θ k * u : ℝ) : ℂ))) *
            (Matrix.diagonal (fun k => Complex.exp (Complex.I * ((θ k * u : ℝ) : ℂ))))ᴴ) * Qᴴ := by
              rw [hQQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hD1, Matrix.mul_one, hQQ']
  have hVu_comm : ∀ u : ℝ, Vu u * W = W * Vu u := by
    intro u
    have hQQ : Qᴴ * Q = 1 := unitary_conjTranspose_mul hQ_mem
    rw [hW_spec]
    calc Vu u * (Q * Matrix.diagonal (fun k => (w k : ℂ)) * Qᴴ)
        = Q * Matrix.diagonal (fun k => Complex.exp (Complex.I * ((θ k * u : ℝ) : ℂ))) *
            (Qᴴ * Q) * Matrix.diagonal (fun k => (w k : ℂ)) * Qᴴ := by simp only [Vu, Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal (fun k => Complex.exp (Complex.I * ((θ k * u : ℝ) : ℂ))) *
            Matrix.diagonal (fun k => (w k : ℂ))) * Qᴴ := by
              rw [hQQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal (fun k => (w k : ℂ)) *
            Matrix.diagonal (fun k => Complex.exp (Complex.I * ((θ k * u : ℝ) : ℂ)))) * Qᴴ := by
              rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
              have hfun : (fun k => Complex.exp (Complex.I * ((θ k * u : ℝ) : ℂ)) * (w k : ℂ)) =
                  (fun k => (w k : ℂ) * Complex.exp (Complex.I * ((θ k * u : ℝ) : ℂ))) :=
                funext fun k => mul_comm _ _
              rw [hfun]
      _ = Q * Matrix.diagonal (fun k => (w k : ℂ)) * (Qᴴ * Q) *
            Matrix.diagonal (fun k => Complex.exp (Complex.I * ((θ k * u : ℝ) : ℂ))) * Qᴴ := by
              rw [hQQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Q * Matrix.diagonal (fun k => (w k : ℂ)) * Qᴴ) * Vu u := by simp only [Vu, Matrix.mul_assoc]
  -- Continuity of `Vu` at `0`: `‖exp(i θ_k u) - 1‖ ≤ |θ_k| * |u| ≤ π * |u|`
  have hD_pos : (0 : ℝ) < (Fintype.card (Fin m × Fin n) : ℝ) ^ 2 := by positivity
  let M_θ : ℝ := Real.pi + 1
  have hM_pos : 0 < M_θ := by dsimp [M_θ]; linarith [Real.pi_pos]
  let δ : ℝ := ε / (2 * (Fintype.card (Fin m × Fin n) : ℝ) ^ 2 * M_θ)
  have hδ_pos : 0 < δ := by positivity
  have hVu_local_eig : ∀ u : ℝ, |u| < δ →
      (partialTranspose (Vu u * X * (Vu u)ᴴ)).mulVec v = (t : ℂ) • v := by
    intro u hu
    have hclose : ∀ p q, ‖Vu u p q - (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) p q‖ < ε := by
      intro p q
      have hdiag_bd : ∀ a b, ‖Matrix.diagonal (fun k => Complex.exp (Complex.I * ((θ k * u : ℝ) : ℂ))) a b -
          (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) a b‖ ≤ M_θ * |u| := by
        intro a b
        by_cases hab : a = b
        · subst hab
          simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
          have h1 : ‖Complex.exp (Complex.I * ((θ a * u : ℝ) : ℂ)) - 1‖ ≤ |θ a * u| := by
            have hre_im : Complex.exp (Complex.I * ((θ a * u : ℝ) : ℂ)) - 1 =
                ⟨Real.cos (θ a * u) - 1, Real.sin (θ a * u)⟩ := by
              rw [mul_comm, Complex.exp_mul_I]
              apply Complex.ext
              · simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
                  Complex.one_re, Complex.cos_ofReal_re, Complex.sin_ofReal_im, mul_zero, sub_zero]
                ring
              · simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
                  Complex.one_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re, mul_zero, mul_one,
                  zero_add, sub_zero]
                ring
            have hnorm_sq : ‖Complex.exp (Complex.I * ((θ a * u : ℝ) : ℂ)) - 1‖ ^ 2 =
                (Real.cos (θ a * u) - 1) ^ 2 + Real.sin (θ a * u) ^ 2 := by
              rw [← Complex.normSq_eq_norm_sq, hre_im, Complex.normSq_apply]; ring
            have htrig : (Real.cos (θ a * u) - 1) ^ 2 + Real.sin (θ a * u) ^ 2 =
                4 * Real.sin (θ a * u / 2) ^ 2 := by
              have h2 := Real.cos_two_mul' (θ a * u / 2)
              have hs := Real.sin_sq_add_cos_sq (θ a * u / 2)
              have hs2 := Real.sin_sq_add_cos_sq (θ a * u)
              rw [show 2 * (θ a * u / 2) = θ a * u by ring] at h2
              nlinarith
            have hsin_le : |Real.sin (θ a * u / 2)| ≤ |θ a * u / 2| := abs_sin_le_abs' (θ a * u / 2)
            have hle_sq : 4 * Real.sin (θ a * u / 2) ^ 2 ≤ |θ a * u| ^ 2 := by
              rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin_le
              rw [← sq_abs (Real.sin (θ a * u / 2))]
              nlinarith [abs_nonneg (Real.sin (θ a * u / 2)), abs_nonneg (θ a * u)]
            nlinarith [norm_nonneg (Complex.exp (Complex.I * ((θ a * u : ℝ) : ℂ)) - 1),
              abs_nonneg (θ a * u)]
          have hθ_le : |θ a| ≤ M_θ := by
            have := Complex.abs_arg_le_pi (μ a)
            dsimp [θ, M_θ]; linarith
          rw [abs_mul] at h1
          exact le_trans h1 (mul_le_mul_of_nonneg_right hθ_le (abs_nonneg u))
        · simp [hab]; positivity
      have hbd := conj_unitary_close hQ_mem (by positivity) hdiag_bd p q
      have hlt : (Fintype.card (Fin m × Fin n) : ℝ) ^ 2 * (M_θ * |u|) < ε / 2 := by
        have h1 := mul_lt_mul_of_pos_left hu (by positivity : (0 : ℝ) < (Fintype.card (Fin m × Fin n) : ℝ) ^ 2 * M_θ)
        have heq : (Fintype.card (Fin m × Fin n) : ℝ) ^ 2 * M_θ * δ = ε / 2 := by
          dsimp [δ]; field_simp [hD_pos.ne', hM_pos.ne']
        linarith
      linarith
    have hlam_ge : t ≤ lambdaMin (partialTranspose_isHermitian (isHermitian_conj_unitary' hX (Vu u))) :=
      hmin (Vu u) (hVu_unit u) hclose
    let A := partialTranspose (Vu u * X * (Vu u)ᴴ) - (t : ℂ) • 1
    have hA_H : A.IsHermitian := by
      have h1 := partialTranspose_isHermitian (isHermitian_conj_unitary' hX (Vu u))
      ext p q
      simp only [A, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, star_sub, star_mul, Complex.star_def, Complex.conj_ofReal]
      have h1' := congr_fun (congr_fun h1.eq p) q
      simp only [Matrix.conjTranspose_apply, Complex.star_def] at h1'
      rw [h1']
      by_cases hpq : p = q <;> simp [hpq, Ne.symm]
    have hA_psd : A.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hA_H, fun z => ?_⟩
      rw [Complex.le_def]
      refine ⟨?_, (isHermitian_quad_im_zero hA_H z).symm⟩
      have hray := lambdaMin_le_rayleigh (partialTranspose_isHermitian (isHermitian_conj_unitary' hX (Vu u))) z
      have hsub : (star z ⬝ᵥ A.mulVec z).re =
          (star z ⬝ᵥ (partialTranspose (Vu u * X * (Vu u)ᴴ)).mulVec z).re - t * ∑ p, ‖z p‖ ^ 2 := by
        simp only [A, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
          dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, ← sum_norm_sq_eq_dotProduct]
      rw [hsub]
      have hmul : t * ∑ p, ‖z p‖ ^ 2 ≤
          lambdaMin (partialTranspose_isHermitian (isHermitian_conj_unitary' hX (Vu u))) * ∑ p, ‖z p‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hlam_ge (Finset.sum_nonneg fun p _ => sq_nonneg _)
      have hray' : lambdaMin (partialTranspose_isHermitian (isHermitian_conj_unitary' hX (Vu u))) *
          ∑ p, ‖z p‖ ^ 2 ≤ (star z ⬝ᵥ (partialTranspose (Vu u * X * (Vu u)ᴴ)).mulVec z).re := hray
      simp only [Complex.zero_re]
      linarith [hmul, hray']
    have hquad0 : (star v ⬝ᵥ A.mulVec v).re = 0 := by
      have h1 : (star v ⬝ᵥ (partialTranspose (Vu u * X * (Vu u)ᴴ)).mulVec v).re =
          (W * (Vu u * X * (Vu u)ᴴ)).trace.re := by
        rw [← trace_mul_ketbra, ← trace_mul_partialTranspose, Matrix.trace_mul_comm]
      have h2 : (W * (Vu u * X * (Vu u)ᴴ)).trace = (W * X).trace := by
        have hU1 : (Vu u)ᴴ * Vu u = 1 := unitary_conjTranspose_mul (hVu_unit u)
        calc (W * (Vu u * X * (Vu u)ᴴ)).trace
            = ((W * Vu u) * X * (Vu u)ᴴ).trace := by simp only [Matrix.mul_assoc]
          _ = ((Vu u * W) * X * (Vu u)ᴴ).trace := by rw [← hVu_comm u]
          _ = (Vu u * (W * X * (Vu u)ᴴ)).trace := by simp only [Matrix.mul_assoc]
          _ = ((W * X * (Vu u)ᴴ) * Vu u).trace := Matrix.trace_mul_comm (Vu u) _
          _ = (W * X * ((Vu u)ᴴ * Vu u)).trace := by simp only [Matrix.mul_assoc]
          _ = (W * X).trace := by rw [hU1, Matrix.mul_one]
      have h3 : (W * X).trace.re = t := by
        rw [Matrix.trace_mul_comm, trace_mul_partialTranspose, trace_mul_ketbra, hv_eig]
        simp only [dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, ← sum_norm_sq_eq_dotProduct, hv_norm, mul_one]
        rfl
      have hsub : (star v ⬝ᵥ A.mulVec v).re =
          (star v ⬝ᵥ (partialTranspose (Vu u * X * (Vu u)ᴴ)).mulVec v).re - t * ∑ p, ‖v p‖ ^ 2 := by
        simp only [A, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
          dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, ← sum_norm_sq_eq_dotProduct]
      rw [hsub, h1, h2, h3, hv_norm, mul_one, sub_self]
    have hAv0 := posSemidef_mulVec_eq_zero_of_quad_eq_zero hA_psd v hquad0
    have hsub0 : (partialTranspose (Vu u * X * (Vu u)ᴴ)).mulVec v - (t : ℂ) • v = 0 := by
      simpa [A, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hAv0
    exact sub_eq_zero.mp hsub0
  -- Analytic continuation from `(-δ, δ)` to `u = 1` via `exp_sum_eq_zero_of_nhds`
  have hVu1 : Vu 1 = V := by
    rw [hV_spec]
    dsimp only [Vu]
    have hfun : (fun k => Complex.exp (Complex.I * ((θ k * 1 : ℝ) : ℂ))) = μ :=
      funext fun k => by rw [mul_one, hμ_exp k]
    rw [hfun]
  rw [← hVu1]
  ext ⟨i, a⟩
  -- Express `((Vu u * X * (Vu u)ᴴ)^Γ *ᵥ v - t • v) (i, a)` as a finite exponential sum in `u`
  let X' := Qᴴ * X * Q
  have hVuX : ∀ u : ℝ, Vu u * X * (Vu u)ᴴ =
      Q * Matrix.of (fun r s =>
        Complex.exp (Complex.I * (((θ r - θ s) * u : ℝ) : ℂ)) * X' r s) * Qᴴ := by
    intro u
    have hQQ : Qᴴ * Q = 1 := unitary_conjTranspose_mul hQ_mem
    have hVuH : (Vu u)ᴴ =
        Q * Matrix.diagonal (fun k => Complex.exp (-(Complex.I * ((θ k * u : ℝ) : ℂ)))) * Qᴴ := by
      simp only [Vu, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
      have hfun : (star fun k => Complex.exp (Complex.I * ((θ k * u : ℝ) : ℂ))) =
          (fun k => Complex.exp (-(Complex.I * ((θ k * u : ℝ) : ℂ)))) := by
        ext k
        simp only [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
          Complex.conj_ofReal, neg_mul]
      rw [hfun]
    rw [hVuH]
    have hmid : Matrix.diagonal (fun k => Complex.exp (Complex.I * ((θ k * u : ℝ) : ℂ))) * X' *
        Matrix.diagonal (fun k => Complex.exp (-(Complex.I * ((θ k * u : ℝ) : ℂ)))) =
        Matrix.of (fun r s => Complex.exp (Complex.I * (((θ r - θ s) * u : ℝ) : ℂ)) * X' r s) := by
      ext r s
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply, mul_ite, mul_zero,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [mul_assoc, mul_comm (X' r s), ← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    calc Vu u * X * (Q * Matrix.diagonal (fun k => Complex.exp (-(Complex.I * ((θ k * u : ℝ) : ℂ)))) * Qᴴ)
        = Q * (Matrix.diagonal (fun k => Complex.exp (Complex.I * ((θ k * u : ℝ) : ℂ))) *
            (Qᴴ * X * Q) *
            Matrix.diagonal (fun k => Complex.exp (-(Complex.I * ((θ k * u : ℝ) : ℂ))))) * Qᴴ := by
              simp only [Vu, Matrix.mul_assoc]
      _ = Q * Matrix.of (fun r s => Complex.exp (Complex.I * (((θ r - θ s) * u : ℝ) : ℂ)) * X' r s) * Qᴴ := by
              rw [hmid]
  let coeff : (Fin m × Fin n) × (Fin m × Fin n) → ℂ := fun ⟨r, s⟩ =>
    ∑ j : Fin m, ∑ b : Fin n, Q (i, b) r * X' r s * star (Q (j, a) s) * v (j, b)
  have hexp_coord : ∀ u : ℝ,
      ((partialTranspose (Vu u * X * (Vu u)ᴴ)).mulVec v - (t : ℂ) • v) (i, a) =
      (∑ rs : (Fin m × Fin n) × (Fin m × Fin n),
        coeff rs * Complex.exp (Complex.I * (((θ rs.1 - θ rs.2) * u : ℝ) : ℂ))) -
      (t : ℂ) * v (i, a) := by
    intro u
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_left_inj]
    rw [hVuX u]
    simp only [partialTranspose, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, coeff, Finset.sum_mul, Finset.mul_sum]
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    have hswap : ∀ (f : Fin m → Fin n → (Fin m × Fin n) → (Fin m × Fin n) → ℂ),
        ∑ j : Fin m, ∑ b : Fin n, ∑ s : Fin m × Fin n, ∑ r : Fin m × Fin n, f j b r s =
        ∑ r : Fin m × Fin n, ∑ s : Fin m × Fin n, ∑ j : Fin m, ∑ b : Fin n, f j b r s := by
      intro f
      have h1 : ∀ j b, ∑ s, ∑ r, f j b r s = ∑ r, ∑ s, f j b r s := fun _ _ => Finset.sum_comm
      simp_rw [h1]
      have h2 : ∀ j, ∑ b, ∑ r, ∑ s, f j b r s = ∑ r, ∑ s, ∑ b, f j b r s := by
        intro j; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
      simp_rw [h2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring
  let S : Finset ℝ :=
    (Finset.univ.image (fun rs : (Fin m × Fin n) × (Fin m × Fin n) => θ rs.1 - θ rs.2)) ∪ {0}
  let c : ℝ → ℂ := fun ω =>
    (∑ rs ∈ Finset.univ.filter (fun rs : (Fin m × Fin n) × (Fin m × Fin n) => θ rs.1 - θ rs.2 = ω),
      coeff rs) - (if ω = 0 then (t : ℂ) * v (i, a) else 0)
  have hgroup : ∀ u : ℝ,
      ((partialTranspose (Vu u * X * (Vu u)ᴴ)).mulVec v - (t : ℂ) • v) (i, a) =
      ∑ ω ∈ S, c ω * Complex.exp (Complex.I * ((ω * u : ℝ) : ℂ)) := by
    intro u
    rw [hexp_coord u]
    have h1 : ∑ ω ∈ S, (∑ rs ∈ Finset.univ.filter (fun rs : (Fin m × Fin n) × (Fin m × Fin n) =>
        θ rs.1 - θ rs.2 = ω), coeff rs) * Complex.exp (Complex.I * ((ω * u : ℝ) : ℂ)) =
        ∑ rs : (Fin m × Fin n) × (Fin m × Fin n),
          coeff rs * Complex.exp (Complex.I * (((θ rs.1 - θ rs.2) * u : ℝ) : ℂ)) := by
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset ((Fin m × Fin n) × (Fin m × Fin n)))) (t := S)
        (g := fun rs => θ rs.1 - θ rs.2)
        (f := fun rs => coeff rs * Complex.exp (Complex.I * (((θ rs.1 - θ rs.2) * u : ℝ) : ℂ)))
        (fun rs _ => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ rs)))
      rw [← hfib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun rs hrs => ?_
      rw [(Finset.mem_filter.mp hrs).2]
    have h2 : ∑ ω ∈ S, (if ω = 0 then (t : ℂ) * v (i, a) else 0) *
        Complex.exp (Complex.I * ((ω * u : ℝ) : ℂ)) = (t : ℂ) * v (i, a) := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro ω _ hω; simp [hω]
      · intro h; exact absurd (Finset.mem_union_right _ (Finset.mem_singleton_self 0)) h
    symm
    dsimp only [c]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [h1, h2]
    refine congrArg (· - _) (Finset.sum_congr rfl fun rs _ => by rw [sub_mul])
  have hc_zero : ∀ ω ∈ S, c ω = 0 := by
    refine exp_sum_eq_zero_of_nhds S c hδ_pos fun u hu => ?_
    rw [← hgroup u]
    have h := congr_fun (hVu_local_eig u hu) (i, a)
    simpa [Pi.sub_apply] using sub_eq_zero.mpr h
  have h1 := hgroup 1
  have hsum0 : ∑ ω ∈ S, c ω * Complex.exp (Complex.I * ((ω * 1 : ℝ) : ℂ)) = 0 :=
    Finset.sum_eq_zero fun ω hω => by rw [hc_zero ω hω, zero_mul]
  rw [hsum0] at h1
  exact sub_eq_zero.mp h1

end CommutantContinuation

section FourPointPhaseAverage

/-- **Step 3 Building Block (4-Point Finite Phase Average):**
    For `i < j < m ≤ n`, `c ≥ 0`, `si > 0`, `sj > 0`, averaging `|x(ω) ⊗ y(ω)⟩⟨x(ω) ⊗ y(ω)|`
    over `ω ∈ {1, i, -1, -i}` produces a separable matrix equal to
    `c * ((sj/si) |ii⟩⟨ii| + (si/sj) |jj⟩⟨jj| - |ii⟩⟨jj| - |jj⟩⟨ii| + |ij⟩⟨ij| + |ji⟩⟨ji|)`. -/
lemma four_point_phase_avg_sep {m n : ℕ} (hmn : m ≤ n)
    {i j : Fin m} (hij : i ≠ j) {c si sj : ℝ} (hc : 0 ≤ c) (hsi : 0 < si) (hsj : 0 < sj) :
    let ii : Fin m × Fin n := (i, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩)
    let jj : Fin m × Fin n := (j, ⟨j.1, lt_of_lt_of_le j.2 hmn⟩)
    let ij : Fin m × Fin n := (i, ⟨j.1, lt_of_lt_of_le j.2 hmn⟩)
    let ji : Fin m × Fin n := (j, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩)
    let M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
      ((c * (sj / si) : ℝ) : ℂ) • ketbra (stdBasis ii) +
      ((c * (si / sj) : ℝ) : ℂ) • ketbra (stdBasis jj) -
      (c : ℂ) • vecOuter (stdBasis ii) (stdBasis jj) -
      (c : ℂ) • vecOuter (stdBasis jj) (stdBasis ii) +
      (c : ℂ) • ketbra (stdBasis ij) +
      (c : ℂ) • ketbra (stdBasis ji)
    IsSeparable M := by
  intro ii jj ij ji M
  let α : ℝ := Real.sqrt (Real.sqrt (c * (sj / si)))
  let β : ℝ := Real.sqrt (Real.sqrt (c * (si / sj)))
  have hα2 : α ^ 2 = Real.sqrt (c * (sj / si)) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hβ2 : β ^ 2 = Real.sqrt (c * (si / sj)) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hα4 : α ^ 4 = c * (sj / si) := by
    rw [show α ^ 4 = (α ^ 2) ^ 2 by ring, hα2, Real.sq_sqrt (by positivity)]
  have hβ4 : β ^ 4 = c * (si / sj) := by
    rw [show β ^ 4 = (β ^ 2) ^ 2 by ring, hβ2, Real.sq_sqrt (by positivity)]
  have hα2β2 : α ^ 2 * β ^ 2 = c := by
    rw [hα2, hβ2, ← Real.sqrt_mul (by positivity)]
    have hprod : c * (sj / si) * (c * (si / sj)) = c ^ 2 := by
      field_simp [hsi.ne', hsj.ne']
    rw [hprod, Real.sqrt_sq hc]
  let ω : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]
  let x : Fin 4 → Fin m → ℂ := fun k r =>
    ((1 / 2 : ℝ) : ℂ) * ((α : ℂ) * stdBasis i r - ω k * (β : ℂ) * stdBasis j r)
  let y : Fin 4 → Fin n → ℂ := fun k a =>
    (α : ℂ) * stdBasis ⟨i.1, lt_of_lt_of_le i.2 hmn⟩ a +
    star (ω k) * (β : ℂ) * stdBasis ⟨j.1, lt_of_lt_of_le j.2 hmn⟩ a
  refine ⟨4, x, y, ?_⟩
  have hω_norm : ∀ k : Fin 4, ω k * star (ω k) = 1 := by
    intro k; fin_cases k <;> simp [ω, Complex.star_def]
  have hω_sum1 : ∑ k : Fin 4, ω k = 0 := by
    simp [Fin.sum_univ_four, ω]
  have hω_sum1' : ∑ k : Fin 4, star (ω k) = 0 := by
    simp [Fin.sum_univ_four, ω, Complex.star_def]
  have hω_sum2 : ∑ k : Fin 4, ω k ^ 2 = 0 := by
    simp [Fin.sum_univ_four, ω, sq]
  have hω_sum2' : ∑ k : Fin 4, star (ω k) ^ 2 = 0 := by
    simp [Fin.sum_univ_four, ω, sq, Complex.star_def]
  -- Expand `tensorVec (x k) (y k)` explicitly
  have hxy : ∀ k : Fin 4, tensorVec (x k) (y k) =
      fun p => ((1 / 2 : ℝ) : ℂ) * (
        ((α ^ 2 : ℝ) : ℂ) * stdBasis ii p -
        ((β ^ 2 : ℝ) : ℂ) * stdBasis jj p +
        star (ω k) * ((α * β : ℝ) : ℂ) * stdBasis ij p -
        ω k * ((α * β : ℝ) : ℂ) * stdBasis ji p) := by
    intro k
    ext ⟨r, a⟩
    have hi_ne_j : (⟨i.1, lt_of_lt_of_le i.2 hmn⟩ : Fin n) ≠ ⟨j.1, lt_of_lt_of_le j.2 hmn⟩ :=
      fun h => hij (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
    simp only [tensorVec, x, y, stdBasis, ii, jj, ij, ji, Prod.mk.injEq]
    by_cases hri : r = i
    · subst hri
      have hne_ij : r ≠ j := hij
      by_cases hai : a = ⟨r.1, lt_of_lt_of_le r.2 hmn⟩
      · subst hai
        simp only [hne_ij, hi_ne_j, ↓reduceIte, and_self, and_false, false_and, mul_one, mul_zero,
          add_zero, zero_add, sub_zero, zero_sub, Complex.ofReal_pow, Complex.ofReal_mul]; ring
      · by_cases haj : a = ⟨j.1, lt_of_lt_of_le j.2 hmn⟩
        · subst haj
          simp only [hne_ij, hai, ↓reduceIte, and_self, and_false, false_and, mul_one, mul_zero,
            add_zero, zero_add, sub_zero, zero_sub, Complex.ofReal_pow, Complex.ofReal_mul]; ring
        · simp [hne_ij, hai, haj]
    · by_cases hrj : r = j
      · subst hrj
        by_cases hai : a = ⟨i.1, lt_of_lt_of_le i.2 hmn⟩
        · subst hai
          simp only [hri, hi_ne_j, ↓reduceIte, and_self, and_false, false_and, mul_one, mul_zero,
            add_zero, zero_add, sub_zero, zero_sub, Complex.ofReal_pow, Complex.ofReal_mul]; ring
        · by_cases haj : a = ⟨r.1, lt_of_lt_of_le r.2 hmn⟩
          · subst haj
            simp only [hri, hai, ↓reduceIte, and_self, and_false, false_and, mul_one, mul_zero,
              add_zero, zero_add, sub_zero, zero_sub, Complex.ofReal_pow, Complex.ofReal_mul]
            linear_combination -((1 / 2 : ℝ) : ℂ) * ((β : ℂ) ^ 2) * hω_norm k
          · simp [hri, hai, haj]
      · simp [hri, hrj]
  ext p q
  simp only [Matrix.sum_apply, ketbra, vecOuter, Matrix.of_apply, hxy,
    M, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  -- Expand the 4-term sum using `hω_sum1, hω_sum1', hω_sum2, hω_sum2', hω_norm`
  let A : ℂ := ((α ^ 2 : ℝ) : ℂ) * stdBasis ii p - ((β ^ 2 : ℝ) : ℂ) * stdBasis jj p
  let A' : ℂ := ((α ^ 2 : ℝ) : ℂ) * stdBasis ii q - ((β ^ 2 : ℝ) : ℂ) * stdBasis jj q
  let B : ℂ := ((α * β : ℝ) : ℂ) * stdBasis ij p
  let B' : ℂ := ((α * β : ℝ) : ℂ) * stdBasis ij q
  let C : ℂ := ((α * β : ℝ) : ℂ) * stdBasis ji p
  let C' : ℂ := ((α * β : ℝ) : ℂ) * stdBasis ji q
  have hstar_std : ∀ r s : Fin m × Fin n, star (stdBasis r s) = stdBasis r s := by
    intro r s; by_cases h : s = r <;> simp [stdBasis, h]
  have hsum_expand : ∑ k : Fin 4,
      (((1 / 2 : ℝ) : ℂ) * (A + star (ω k) * B - ω k * C)) *
      star (((1 / 2 : ℝ) : ℂ) * (A' + star (ω k) * B' - ω k * C')) =
      A * star A' + B * star B' + C * star C' := by
    have hterm : ∀ k : Fin 4,
        (((1 / 2 : ℝ) : ℂ) * (A + star (ω k) * B - ω k * C)) *
        star (((1 / 2 : ℝ) : ℂ) * (A' + star (ω k) * B' - ω k * C')) =
        (1 / 4 : ℂ) * (A * star A' + B * star B' + C * star C') +
        (1 / 4 : ℂ) * (B * star A' - A * star C') * star (ω k) +
        (1 / 4 : ℂ) * (A * star B' - C * star A') * ω k -
        (1 / 4 : ℂ) * (C * star B') * ω k ^ 2 -
        (1 / 4 : ℂ) * (B * star C') * star (ω k) ^ 2 := by
      intro k
      simp only [star_mul, star_add, star_sub, star_star]
      simp only [Complex.star_def, Complex.conj_ofReal]
      push_cast
      have hwk := hω_norm k
      simp only [Complex.star_def] at hwk
      linear_combination (1 / 4 : ℂ) * (B * (starRingEnd ℂ) B' + C * (starRingEnd ℂ) C') * hwk
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [hω_sum1, hω_sum1', hω_sum2, hω_sum2']
    simp; ring
  have hlhs : ∑ k : Fin 4,
      ((1 / 2 : ℝ) : ℂ) * (((α ^ 2 : ℝ) : ℂ) * stdBasis ii p - ((β ^ 2 : ℝ) : ℂ) * stdBasis jj p +
        star (ω k) * ((α * β : ℝ) : ℂ) * stdBasis ij p - ω k * ((α * β : ℝ) : ℂ) * stdBasis ji p) *
      star (((1 / 2 : ℝ) : ℂ) * (((α ^ 2 : ℝ) : ℂ) * stdBasis ii q - ((β ^ 2 : ℝ) : ℂ) * stdBasis jj q +
        star (ω k) * ((α * β : ℝ) : ℂ) * stdBasis ij q - ω k * ((α * β : ℝ) : ℂ) * stdBasis ji q)) =
      A * star A' + B * star B' + C * star C' := by
    rw [← hsum_expand]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [A, A', B, B', C, C']
    have hL : ((1 / 2 : ℝ) : ℂ) * (((α ^ 2 : ℝ) : ℂ) * stdBasis ii p - ((β ^ 2 : ℝ) : ℂ) * stdBasis jj p +
        star (ω k) * ((α * β : ℝ) : ℂ) * stdBasis ij p - ω k * ((α * β : ℝ) : ℂ) * stdBasis ji p) =
        ((1 / 2 : ℝ) : ℂ) * (((α ^ 2 : ℝ) : ℂ) * stdBasis ii p - ((β ^ 2 : ℝ) : ℂ) * stdBasis jj p +
        star (ω k) * (((α * β : ℝ) : ℂ) * stdBasis ij p) - ω k * (((α * β : ℝ) : ℂ) * stdBasis ji p)) := by ring
    have hR : ((1 / 2 : ℝ) : ℂ) * (((α ^ 2 : ℝ) : ℂ) * stdBasis ii q - ((β ^ 2 : ℝ) : ℂ) * stdBasis jj q +
        star (ω k) * ((α * β : ℝ) : ℂ) * stdBasis ij q - ω k * ((α * β : ℝ) : ℂ) * stdBasis ji q) =
        ((1 / 2 : ℝ) : ℂ) * (((α ^ 2 : ℝ) : ℂ) * stdBasis ii q - ((β ^ 2 : ℝ) : ℂ) * stdBasis jj q +
        star (ω k) * (((α * β : ℝ) : ℂ) * stdBasis ij q) - ω k * (((α * β : ℝ) : ℂ) * stdBasis ji q)) := by ring
    rw [hL, hR]
  rw [hlhs]
  dsimp only [A, A', B, B', C, C']
  simp only [star_sub, star_mul, hstar_std]
  have hstar_real : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r => by simp [Complex.star_def]
  simp only [hstar_real]
  have h1 : ((α ^ 2 : ℝ) : ℂ) * ((α ^ 2 : ℝ) : ℂ) = ((c * (sj / si) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, ← pow_mul, hα4]
  have h2 : ((β ^ 2 : ℝ) : ℂ) * ((β ^ 2 : ℝ) : ℂ) = ((c * (si / sj) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, ← pow_mul, hβ4]
  have h3 : ((α ^ 2 : ℝ) : ℂ) * ((β ^ 2 : ℝ) : ℂ) = (c : ℂ) := by
    rw [← Complex.ofReal_mul, hα2β2]
  have h4 : ((α * β : ℝ) : ℂ) * ((α * β : ℝ) : ℂ) = (c : ℂ) := by
    rw [← Complex.ofReal_mul, show α * β * (α * β) = α ^ 2 * β ^ 2 by ring, hα2β2]
  linear_combination
    -(stdBasis ii p * stdBasis ii q) * h1 -
    (stdBasis jj p * stdBasis jj q) * h2 +
    (stdBasis ii p * stdBasis jj q + stdBasis jj p * stdBasis ii q) * h3 -
    (stdBasis ij p * stdBasis ij q + stdBasis ji p * stdBasis ji q) * h4

end FourPointPhaseAverage

section ComplementAndTheorem4

/-- Any PSD matrix on `Fin m × Fin 1` is separable. -/
private lemma posSemidef_separable_of_right_one {m : ℕ}
    {B : Matrix (Fin m × Fin 1) (Fin m × Fin 1) ℂ} (hB : B.PosSemidef) :
    IsSeparable B := by
  have hH := hB.isHermitian
  obtain ⟨U, hU_mem, hU_eq⟩ : ∃ U : Matrix (Fin m × Fin 1) (Fin m × Fin 1) ℂ,
      U ∈ Matrix.unitaryGroup (Fin m × Fin 1) ℂ ∧
      U = (hH.eigenvectorUnitary : Matrix _ _ ℂ) :=
    ⟨hH.eigenvectorUnitary, hH.eigenvectorUnitary.2, rfl⟩
  have hspec : B = U * Matrix.diagonal (fun p => (hH.eigenvalues p : ℂ)) * Uᴴ := by
    rw [hU_eq]; simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hH.spectral_theorem
  have hsum : B = ∑ r : Fin m × Fin 1,
      ketbra (tensorVec (fun i => (Real.sqrt (hH.eigenvalues r) : ℂ) * U (i, 0) r) (fun _ => 1)) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    have ha : a = 0 := Subsingleton.elim a 0
    have hb : b = 0 := Subsingleton.elim b 0
    subst ha hb
    conv_lhs => rw [hspec]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, Matrix.sum_apply,
      ketbra, vecOuter, tensorVec, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, mul_one, star_mul, Complex.star_def, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hsq : (Real.sqrt (hH.eigenvalues r) : ℂ) * (Real.sqrt (hH.eigenvalues r) : ℂ) =
        (hH.eigenvalues r : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (hB.eigenvalues_nonneg r)
    linear_combination -(U (i, 0) r * (starRingEnd ℂ) (U (j, 0) r)) * hsq
  let e := Fintype.equivFin (Fin m × Fin 1)
  refine ⟨Fintype.card (Fin m × Fin 1),
    fun k i => (Real.sqrt (hH.eigenvalues (e.symm k)) : ℂ) * U (i, 0) (e.symm k),
    fun _ _ => 1, ?_⟩
  conv_lhs => rw [hsum]
  exact (Fintype.sum_equiv e.symm _ _ fun _ => rfl).symm

/-- Swap-factors isomorphism: `B` on `Fin m × Fin d` is separable iff its factor-swap on
    `Fin d × Fin m` is separable. -/
private lemma isSeparable_swap_factors {m d : ℕ}
    {B : Matrix (Fin m × Fin d) (Fin m × Fin d) ℂ}
    (hB : IsSeparable (Matrix.of fun (p q : Fin d × Fin m) => B (p.2, p.1) (q.2, q.1))) :
    IsSeparable B := by
  rcases hB with ⟨k, x, y, hEq⟩
  refine ⟨k, y, x, ?_⟩
  ext ⟨i, a⟩ ⟨j, b⟩
  have h := congr_fun (congr_fun hEq (a, i)) (b, j)
  simp only [Matrix.of_apply, Matrix.sum_apply, ketbra, vecOuter, tensorVec, star_mul] at h ⊢
  rw [h]
  refine Finset.sum_congr rfl fun r _ => by ring

/-- **Step 4 Building Block:** If `B ⪰ 0` on `Fin m × Fin d` (`m ≥ 2`, `d ≥ 1`) has extreme
    eigenvalues `0 < p ≤ q` with `p + q ≥ min(m, d) * (q - p)`, then `B ∈ SEP_{m,d}`. -/
private lemma complement_psd_separable_of_ratio {m d : ℕ} (hm : 2 ≤ m) (hd : 1 ≤ d)
    {B : Matrix (Fin m × Fin d) (Fin m × Fin d) ℂ} (hB : B.PosSemidef)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hle : ∀ r, p ≤ hB.isHermitian.eigenvalues r ∧ hB.isHermitian.eigenvalues r ≤ q)
    (hratio : (min m d : ℝ) * (q - p) ≤ p + q) :
    IsSeparable B := by
  by_cases hd1 : d = 1
  · subst hd1; exact posSemidef_separable_of_right_one hB
  · have hd2 : 2 ≤ d := by omega
    have htr_pos : 0 < B.trace.re := by
      rw [trace_re_eq_sum_eigenvalues hB.isHermitian]
      haveI : Nonempty (Fin m × Fin d) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
      have : ∑ r : Fin m × Fin d, p ≤ ∑ r : Fin m × Fin d, hB.isHermitian.eigenvalues r :=
        Finset.sum_le_sum fun r _ => (hle r).1
      have hcard : (0 : ℝ) < (Fintype.card (Fin m × Fin d) : ℝ) := by positivity
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      nlinarith
    have htr_im : B.trace.im = 0 := by
      have h := hB.isHermitian.trace_eq_sum_eigenvalues
      rw [h, Complex.im_sum]; simp
    have htr_eq : B.trace = (B.trace.re : ℂ) := Complex.ext rfl htr_im
    -- Normalize `ρ = (Tr B)⁻¹ • B` and apply Corollary 1 (`cas_ratio_isAbsSeparable`)
    have hcas_gen : ∀ {m' n' : ℕ}, 2 ≤ m' → m' ≤ n' →
        ∀ (C : Matrix (Fin m' × Fin n') (Fin m' × Fin n') ℂ) (hC : C.PosSemidef),
        0 < C.trace.re →
        (∀ r, p ≤ hC.isHermitian.eigenvalues r ∧ hC.isHermitian.eigenvalues r ≤ q) →
        (m' : ℝ) * (q - p) ≤ p + q → IsSeparable C := by
      intro m' n' hm' hmn' C hC hCtr_pos hCle hCrat
      have hCtr_im : C.trace.im = 0 := by
        rw [hC.isHermitian.trace_eq_sum_eigenvalues, Complex.im_sum]; simp
      let ρ : Matrix (Fin m' × Fin n') (Fin m' × Fin n') ℂ := ((C.trace.re)⁻¹ : ℂ) • C
      have hρ_psd : ρ.PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨by
          ext a b
          simp only [ρ, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul,
            star_inv₀, Complex.star_def, Complex.conj_ofReal]
          have := congr_fun (congr_fun hC.isHermitian.eq a) b
          simp only [Matrix.conjTranspose_apply, Complex.star_def] at this
          rw [this, mul_comm], fun z => ?_⟩
        simp only [ρ, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        have hz := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC).2 z
        rw [Complex.le_def] at hz ⊢
        refine ⟨?_, ?_⟩
        · simp only [Complex.mul_re, Complex.inv_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.inv_im, zero_mul, neg_zero, zero_div, sub_zero, Complex.normSq_ofReal]
          have : (C.trace.re / (C.trace.re * C.trace.re)) = (C.trace.re)⁻¹ := by
            field_simp [hCtr_pos.ne']
          rw [this]
          exact mul_nonneg (inv_nonneg.mpr hCtr_pos.le) hz.1
        · simp only [Complex.zero_im, Complex.mul_im, Complex.inv_re, Complex.inv_im,
            Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_div, zero_mul, add_zero, ← hz.2,
            mul_zero]
      have hρ_dm : IsDensityMatrix ρ := ⟨hρ_psd, by
        have hCtr_eq : C.trace = (C.trace.re : ℂ) := Complex.ext rfl hCtr_im
        rw [Matrix.trace_smul, smul_eq_mul, hCtr_eq]
        exact_mod_cast inv_mul_cancel₀ hCtr_pos.ne'⟩
      have hspecC : C = (hC.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) *
          Matrix.diagonal (fun r => (hC.isHermitian.eigenvalues r : ℂ)) *
          (hC.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ := by
        simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hC.isHermitian.spectral_theorem
      have hspecρ : ρ = (hC.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) *
          Matrix.diagonal (fun r => (((C.trace.re)⁻¹ * hC.isHermitian.eigenvalues r : ℝ) : ℂ)) *
          (hC.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ := by
        calc ρ = ((C.trace.re)⁻¹ : ℂ) • ((hC.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) *
              Matrix.diagonal (fun r => (hC.isHermitian.eigenvalues r : ℂ)) *
              (hC.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ) := by dsimp [ρ]; rw [← hspecC]
          _ = (hC.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) *
              (((C.trace.re)⁻¹ : ℂ) • Matrix.diagonal (fun r => (hC.isHermitian.eigenvalues r : ℂ))) *
              (hC.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ := by
                rw [← Matrix.smul_mul, ← Matrix.mul_smul]
          _ = _ := by
                congr 2; ext a b; by_cases h : a = b <;> simp [h, Complex.ofReal_mul, Complex.ofReal_inv]
      have hsort := eigAsc_eq_sort_of_unitary_diag hρ_dm.1.isHermitian
        hC.isHermitian.eigenvectorUnitary.2
        (fun r => (C.trace.re)⁻¹ * hC.isHermitian.eigenvalues r) hspecρ
      have hD_pos : 0 < Fintype.card (Fin m' × Fin n') := by
        simp only [Fintype.card_prod, Fintype.card_fin]; nlinarith
      have hmax_le : eigDesc hρ_dm.1.isHermitian ⟨0, hD_pos⟩ ≤ (C.trace.re)⁻¹ * q := by
        unfold eigDesc; rw [hsort]
        exact mul_le_mul_of_nonneg_left (hCle _).2 (inv_nonneg.mpr hCtr_pos.le)
      have hmin_ge : (C.trace.re)⁻¹ * p ≤
          eigDesc hρ_dm.1.isHermitian ⟨Fintype.card (Fin m' × Fin n') - 1, Nat.sub_lt hD_pos Nat.one_pos⟩ := by
        unfold eigDesc; rw [hsort]
        exact mul_le_mul_of_nonneg_left (hCle _).1 (inv_nonneg.mpr hCtr_pos.le)
      have hm'1_pos : (0 : ℝ) < (m' : ℝ) - 1 := by
        have : (2 : ℝ) ≤ m' := by exact_mod_cast hm'
        linarith
      have hq_le : q ≤ ((m' : ℝ) + 1) / ((m' : ℝ) - 1) * p := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hm'1_pos]; linarith
      have hρ_ratio : eigDesc hρ_dm.1.isHermitian ⟨0, hD_pos⟩ ≤
          ((m' : ℝ) + 1) / ((m' : ℝ) - 1) *
          eigDesc hρ_dm.1.isHermitian ⟨Fintype.card (Fin m' × Fin n') - 1, Nat.sub_lt hD_pos Nat.one_pos⟩ := by
        calc eigDesc hρ_dm.1.isHermitian ⟨0, hD_pos⟩
            ≤ (C.trace.re)⁻¹ * q := hmax_le
          _ ≤ (C.trace.re)⁻¹ * (((m' : ℝ) + 1) / ((m' : ℝ) - 1) * p) :=
                mul_le_mul_of_nonneg_left hq_le (inv_nonneg.mpr hCtr_pos.le)
          _ = ((m' : ℝ) + 1) / ((m' : ℝ) - 1) * ((C.trace.re)⁻¹ * p) := by ring
          _ ≤ ((m' : ℝ) + 1) / ((m' : ℝ) - 1) *
                eigDesc hρ_dm.1.isHermitian ⟨Fintype.card (Fin m' × Fin n') - 1, Nat.sub_lt hD_pos Nat.one_pos⟩ :=
                mul_le_mul_of_nonneg_left hmin_ge (div_nonneg (by positivity) hm'1_pos.le)
      have hρ_as := cas_ratio_isAbsSeparable hm' hmn' hρ_dm hρ_ratio
      have hρ_sep : IsSeparable ρ := by
        have := hρ_as 1 (Submonoid.one_mem _)
        simpa using this
      have hC_eq : C = C.trace.re • ρ := by
        dsimp [ρ]
        ext a b
        simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hCtr_pos.ne'), one_mul]
      rw [hC_eq]
      exact isSeparable_smul_real hCtr_pos.le hρ_sep
    by_cases hmd : m ≤ d
    · have hmin_eq : (min m d : ℝ) = (m : ℝ) := min_eq_left (by exact_mod_cast hmd)
      rw [hmin_eq] at hratio
      exact hcas_gen hm hmd B hB htr_pos hle hratio
    · have hdm : d ≤ m := by omega
      have hmin_eq : (min m d : ℝ) = (d : ℝ) := min_eq_right (by exact_mod_cast hdm)
      rw [hmin_eq] at hratio
      let Bswap : Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ :=
        Matrix.of fun r s => B (r.2, r.1) (s.2, s.1)
      have hBswap_psd : Bswap.PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨by
          ext ⟨a, i⟩ ⟨b, j⟩
          simp only [Bswap, Matrix.conjTranspose_apply, Matrix.of_apply]
          have := congr_fun (congr_fun hB.isHermitian.eq (i, a)) (j, b)
          simpa [Matrix.conjTranspose_apply] using this, fun z => ?_⟩
        have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB).2 (fun x => z (x.2, x.1))
        convert h1 using 1
        simp only [dotProduct, Matrix.mulVec, Bswap, Matrix.of_apply, Pi.star_apply,
          Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
        congr 1; rw [Finset.sum_comm]
      have hBswap_tr : Bswap.trace.re = B.trace.re := by
        simp only [Matrix.trace, Matrix.diag, Bswap, Matrix.of_apply, Fintype.sum_prod_type,
          Complex.re_sum]
        rw [Finset.sum_comm]
      have hBswap_eigs : ∀ r, p ≤ hBswap_psd.isHermitian.eigenvalues r ∧
          hBswap_psd.isHermitian.eigenvalues r ≤ q := by
        intro r
        have hray_lo : p ≤ (star (fun x => (hBswap_psd.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) x r) ⬝ᵥ
            Bswap.mulVec (fun x => (hBswap_psd.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) x r)).re := by
          let v : Fin d × Fin m → ℂ := fun x => (hBswap_psd.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) x r
          let v' : Fin m × Fin d → ℂ := fun x => v (x.2, x.1)
          have hv_norm : ∑ x : Fin d × Fin m, ‖v x‖ ^ 2 = 1 := by
            have h1 := congr_fun (congr_fun (unitary_conjTranspose_mul hBswap_psd.isHermitian.eigenvectorUnitary.2) r) r
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
            have hre := congrArg Complex.re h1
            rw [Complex.re_sum, Complex.one_re] at hre
            rw [← hre]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
          have hv'_norm : ∑ x : Fin m × Fin d, ‖v' x‖ ^ 2 = 1 := by
            rw [← hv_norm]; simp only [v', Fintype.sum_prod_type]; exact Finset.sum_comm
          have hq_eq : star v ⬝ᵥ Bswap.mulVec v = star v' ⬝ᵥ B.mulVec v' := by
            simp only [dotProduct, Matrix.mulVec, Bswap, Matrix.of_apply, Pi.star_apply, v',
              Fintype.sum_prod_type]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
            congr 1; rw [Finset.sum_comm]
          rw [hq_eq]
          haveI : Nonempty (Fin m × Fin d) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
          have hlam_ge : p ≤ lambdaMin hB.isHermitian := by
            unfold lambdaMin; rw [Finset.le_inf'_iff]; intro k _; exact (hle k).1
          have := lambdaMin_le_rayleigh hB.isHermitian v'
          rw [hv'_norm, mul_one] at this; linarith
        have hray_hi : (star (fun x => (hBswap_psd.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) x r) ⬝ᵥ
            Bswap.mulVec (fun x => (hBswap_psd.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) x r)).re ≤ q := by
          let v : Fin d × Fin m → ℂ := fun x => (hBswap_psd.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) x r
          let v' : Fin m × Fin d → ℂ := fun x => v (x.2, x.1)
          have hv_norm : ∑ x : Fin d × Fin m, ‖v x‖ ^ 2 = 1 := by
            have h1 := congr_fun (congr_fun (unitary_conjTranspose_mul hBswap_psd.isHermitian.eigenvectorUnitary.2) r) r
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
            have hre := congrArg Complex.re h1
            rw [Complex.re_sum, Complex.one_re] at hre
            rw [← hre]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
          have hv'_norm : ∑ x : Fin m × Fin d, ‖v' x‖ ^ 2 = 1 := by
            rw [← hv_norm]; simp only [v', Fintype.sum_prod_type]; exact Finset.sum_comm
          have hq_eq : star v ⬝ᵥ Bswap.mulVec v = star v' ⬝ᵥ B.mulVec v' := by
            simp only [dotProduct, Matrix.mulVec, Bswap, Matrix.of_apply, Pi.star_apply, v',
              Fintype.sum_prod_type]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
            congr 1; rw [Finset.sum_comm]
          rw [hq_eq]
          haveI : Nonempty (Fin m × Fin d) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
          have hlam_le : lambdaMax hB.isHermitian ≤ q := by
            unfold lambdaMax; rw [Finset.sup'_le_iff]; intro k _; exact (hle k).2
          have := rayleigh_le_lambdaMax hB.isHermitian v'
          rw [hv'_norm, mul_one] at this; linarith
        have heig_eq : hBswap_psd.isHermitian.eigenvalues r =
            (star (fun x => (hBswap_psd.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) x r) ⬝ᵥ
              Bswap.mulVec (fun x => (hBswap_psd.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) x r)).re := by
          obtain ⟨U, hU_mem, hU_eq⟩ : ∃ U : Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ,
              U ∈ Matrix.unitaryGroup (Fin d × Fin m) ℂ ∧
              U = (hBswap_psd.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) :=
            ⟨hBswap_psd.isHermitian.eigenvectorUnitary, hBswap_psd.isHermitian.eigenvectorUnitary.2, rfl⟩
          rw [← hU_eq]
          have hspec : Bswap = U * Matrix.diagonal (fun k => (hBswap_psd.isHermitian.eigenvalues k : ℂ)) * Uᴴ := by
            rw [hU_eq]; simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hBswap_psd.isHermitian.spectral_theorem
          have hBU : Bswap * U = U * Matrix.diagonal (fun k => (hBswap_psd.isHermitian.eigenvalues k : ℂ)) := by
            calc Bswap * U = U * Matrix.diagonal (fun k => (hBswap_psd.isHermitian.eigenvalues k : ℂ)) * (Uᴴ * U) := by
                    conv_lhs => rw [hspec]; rw [Matrix.mul_assoc]
              _ = _ := by rw [unitary_conjTranspose_mul hU_mem, Matrix.mul_one]
          have hmv : Bswap.mulVec (fun x => U x r) = (hBswap_psd.isHermitian.eigenvalues r : ℂ) • (fun x => U x r) := by
            ext x
            have hx := congr_fun (congr_fun hBU x) r
            simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, mul_comm] using hx
          rw [hmv, dotProduct_smul, smul_eq_mul]
          have h1 := congr_fun (congr_fun (unitary_conjTranspose_mul hU_mem) r) r
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
          have hdot : star (fun x => U x r) ⬝ᵥ (fun x => U x r) = 1 := h1
          rw [hdot, mul_one, Complex.ofReal_re]
        rw [heig_eq]; exact ⟨hray_lo, hray_hi⟩
      exact isSeparable_swap_factors (hcas_gen hd2 hdm Bswap hBswap_psd (hBswap_tr.symm ▸ htr_pos) hBswap_eigs hratio)

private lemma lambdaMin_conj_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    {Q : Matrix ι ι ℂ} (hQ : Q ∈ Matrix.unitaryGroup ι ℂ) :
    lambdaMin (isHermitian_conj_unitary' hA Q) = lambdaMin hA := by
  obtain ⟨U, hU_mem, hU_eq⟩ : ∃ U : Matrix ι ι ℂ, U ∈ Matrix.unitaryGroup ι ℂ ∧
      U = (hA.eigenvectorUnitary : Matrix ι ι ℂ) :=
    ⟨hA.eigenvectorUnitary, hA.eigenvectorUnitary.2, rfl⟩
  have hspecA : A = U * Matrix.diagonal (fun p => (hA.eigenvalues p : ℂ)) * Uᴴ := by
    rw [hU_eq]; simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hA.spectral_theorem
  have hspecQA : Q * A * Qᴴ = (Q * U) * Matrix.diagonal (fun p => (hA.eigenvalues p : ℂ)) * (Q * U)ᴴ := by
    conv_lhs => rw [hspecA]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hsort := eigAsc_eq_sort_of_unitary_diag (isHermitian_conj_unitary' hA Q)
    (Submonoid.mul_mem _ hQ hU_mem) hA.eigenvalues hspecQA
  have h0_eq : ∀ {B : Matrix ι ι ℂ} (hB : B.IsHermitian),
      lambdaMin hB = eigAsc hB ⟨0, Fintype.card_pos⟩ := by
    intro B hB
    refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ _)) ?_
    unfold lambdaMin; rw [Finset.le_inf'_iff]; intro p _
    let e := Fintype.equivFin ι
    let k := (Tuple.sort (hB.eigenvalues ∘ e.symm)).symm (e p)
    have : hB.eigenvalues p = eigAsc hB k := by simp [eigAsc, e, k]
    rw [this]; exact eigAsc_monotone hB (Nat.zero_le k.1)
  rw [h0_eq, h0_eq, hsort]; rfl

/-- Action of `(ketbra (UW · p))^Γ *ᵥ schmidtVec s` for each column `p` of `pureStatePTUnitary m n`. -/
private lemma pureStatePTUnitary_ketbra_pt_mulVec {m n : ℕ} (hmn : m ≤ n)
    (s : Fin m → ℝ) (p : Fin m × Fin n) :
    (partialTranspose (ketbra (fun x => pureStatePTUnitary m n x p))).mulVec (schmidtVec s) =
    if ha : p.2.1 < m then
      if p.1.1 = p.2.1 then (s p.1 : ℂ) • stdBasis (p.1, p.2)
      else if p.1.1 < p.2.1 then
        ((1 / 2 : ℝ) : ℂ) • ((s ⟨p.2.1, ha⟩ : ℂ) • stdBasis (p.1, ⟨p.1.1, lt_of_lt_of_le p.1.2 hmn⟩) +
          (s p.1 : ℂ) • stdBasis (⟨p.2.1, ha⟩, p.2))
      else
        (-((1 / 2 : ℝ) : ℂ)) • ((s ⟨p.2.1, ha⟩ : ℂ) • stdBasis (p.1, ⟨p.1.1, lt_of_lt_of_le p.1.2 hmn⟩) +
          (s p.1 : ℂ) • stdBasis (⟨p.2.1, ha⟩, p.2))
    else 0 := by
  rcases p with ⟨i, a⟩
  have h2inv : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hstar_r : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r => by simp [Complex.star_def]
  ext ⟨k, c⟩
  simp only [partialTranspose, Matrix.mulVec, dotProduct, Matrix.of_apply, ketbra, vecOuter,
    schmidtVec, Fintype.sum_prod_type]
  by_cases ha : a.1 < m
  · by_cases heq : i.1 = a.1
    · simp only [ha, heq, ↓reduceDIte, ↓reduceIte, Pi.smul_apply, smul_eq_mul, stdBasis]
      have hcol : ∀ r : Fin m, ∀ b : Fin n,
          pureStatePTUnitary m n (r, b) (i, a) = if r = i ∧ b = a then 1 else 0 := by
        intro r b
        simp only [pureStatePTUnitary, Matrix.of_apply, ha, heq, ↓reduceDIte, ↓reduceIte]
        by_cases h1 : r = i ∧ b = a
        · rcases h1 with ⟨rfl, rfl⟩; simp
        · have hne : ¬(r.1 = i.1 ∧ b.1 = i.1) := fun ⟨h3, h4⟩ =>
            h1 ⟨Fin.ext h3, Fin.ext (h4.trans heq)⟩
          simp [h1, hne]
      simp_rw [hcol]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single a]
        · by_cases hkc : (k, c) = (i, a)
          · rcases Prod.mk.inj hkc with ⟨rfl, rfl⟩; simp [heq]
          · by_cases hki : k = i
            · subst hki; have hca : c ≠ a := fun h => hkc (Prod.ext rfl h)
              simp [hca, hkc]
            · simp [hki, hkc]
        · intro b _ hba; simp [hba]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro r _ hri; refine Finset.sum_eq_zero fun b _ => by simp [hri]
      · intro h; exact absurd (Finset.mem_univ _) h
    · let j : Fin m := ⟨a.1, ha⟩
      let ai : Fin n := ⟨i.1, lt_of_lt_of_le i.2 hmn⟩
      have hij : i ≠ j := fun h => heq (congrArg Fin.val h)
      have ha_ne_ai : a ≠ ai := fun h => heq (congrArg Fin.val h).symm
      by_cases hlt : i.1 < a.1
      · simp only [ha, heq, hlt, ↓reduceDIte, ↓reduceIte, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul, stdBasis]
        have hcol : ∀ r : Fin m, ∀ b : Fin n, pureStatePTUnitary m n (r, b) (i, a) =
            if (r = i ∧ b = a) ∨ (r = j ∧ b = ai) then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0 := by
          intro r b
          simp only [pureStatePTUnitary, Matrix.of_apply, ha, heq, hlt, ↓reduceDIte, ↓reduceIte,
            Prod.mk.injEq]
          by_cases h1 : (r = i ∧ b = a) ∨ (r = j ∧ b = ai)
          · rcases h1 with ⟨hr, hb⟩ | ⟨hr, hb⟩
            · subst r; subst b; simp
            · subst r; subst b
              have hne : ¬(j = i ∧ ai = a) := fun ⟨h3, _⟩ => hij h3.symm
              have hja : j.1 = a.1 ∧ ai.1 = i.1 := ⟨rfl, rfl⟩
              simp [hne, hja]
          · have hne1 : ¬(r = i ∧ b = a) := fun h => h1 (Or.inl h)
            have hne2 : ¬(r.1 = a.1 ∧ b.1 = i.1) := fun ⟨h3, h4⟩ => h1 (Or.inr ⟨Fin.ext h3, Fin.ext h4⟩)
            have hne3 : ¬(r = j ∧ b = ai) := fun h => h1 (Or.inr h)
            simp [h1, hne1, hne2, hne3]
        simp_rw [hcol]
        rw [← Finset.sum_subset (s₁ := ({i, j} : Finset (Fin m))) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hij]
          have hsum_i : ∑ b : Fin n,
              (if (k = i ∧ b = a) ∨ (k = j ∧ b = ai) then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) *
              star (if (i = i ∧ c = a) ∨ (i = j ∧ c = ai) then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) *
              (if i.1 = b.1 then (s i : ℂ) else 0) =
              if k = j ∧ c = a then ((1 / 2 : ℝ) : ℂ) * (s i : ℂ) else 0 := by
            rw [Finset.sum_eq_single ai]
            · have hiai : i.1 = ai.1 := rfl
              by_cases hkj : k = j <;> by_cases hca : c = a <;>
                simp [hiai, hkj, hca, hstar_r, h2inv, ha_ne_ai, ha_ne_ai.symm, hij, hij.symm]
            · intro b _ hbai
              have hne : i.1 ≠ b.1 := fun h => hbai (Fin.ext h.symm)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hsum_j : ∑ b : Fin n,
              (if (k = i ∧ b = a) ∨ (k = j ∧ b = ai) then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) *
              star (if (j = i ∧ c = a) ∨ (j = j ∧ c = ai) then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) *
              (if j.1 = b.1 then (s j : ℂ) else 0) =
              if k = i ∧ c = ai then ((1 / 2 : ℝ) : ℂ) * (s j : ℂ) else 0 := by
            rw [Finset.sum_eq_single a]
            · have hja : j.1 = a.1 := rfl
              by_cases hki : k = i <;> by_cases hci : c = ai <;>
                simp [hja, hki, hci, hstar_r, h2inv, ha_ne_ai, ha_ne_ai.symm, hij, hij.symm]
            · intro b _ hba
              have hne : j.1 ≠ b.1 := fun h => hba (Fin.ext h.symm)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum_i, hsum_j]
          by_cases hki : k = i
          · subst hki
            by_cases hci : c = ai
            · subst hci; simp [hij, Prod.mk.injEq, j, ai]
            · simp [hij, hci, Prod.mk.injEq, j, ai]
          · by_cases hkj : k = j
            · subst hkj
              by_cases hca : c = a
              · subst hca; simp [hij.symm, Prod.mk.injEq, j, ai]
              · simp [hij.symm, hca, Prod.mk.injEq, j, ai]
            · simp [hki, hkj, Prod.mk.injEq, j, ai]
        · intro r _ hr
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          refine Finset.sum_eq_zero fun b _ => by simp [hr.1, hr.2]
      · simp only [ha, heq, hlt, ↓reduceDIte, ↓reduceIte, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul, stdBasis]
        have hcol : ∀ r : Fin m, ∀ b : Fin n, pureStatePTUnitary m n (r, b) (i, a) =
            if r = i ∧ b = a then ((1 / Real.sqrt 2 : ℝ) : ℂ)
            else if r = j ∧ b = ai then -((1 / Real.sqrt 2 : ℝ) : ℂ)
            else 0 := by
          intro r b
          simp only [pureStatePTUnitary, Matrix.of_apply, ha, heq, hlt, ↓reduceDIte, ↓reduceIte,
            Prod.mk.injEq]
          by_cases h1 : r = i ∧ b = a
          · rcases h1 with ⟨hr, hb⟩; subst r; subst b
            simp
          · by_cases h2' : r = j ∧ b = ai
            · rcases h2' with ⟨hr, hb⟩; subst r; subst b
              have hja : j.1 = a.1 ∧ ai.1 = i.1 := ⟨rfl, rfl⟩
              simp [h1, hja]
            · have hne1 : ¬(r.1 = a.1 ∧ b.1 = i.1) := fun ⟨h3, h4⟩ => h2' ⟨Fin.ext h3, Fin.ext h4⟩
              simp [h1, h2', hne1]
        simp_rw [hcol]
        rw [← Finset.sum_subset (s₁ := ({i, j} : Finset (Fin m))) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hij]
          have hsum_i : ∑ b : Fin n,
              (if k = i ∧ b = a then ((1 / Real.sqrt 2 : ℝ) : ℂ)
                else if k = j ∧ b = ai then -((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) *
              star (if i = i ∧ c = a then ((1 / Real.sqrt 2 : ℝ) : ℂ)
                else if i = j ∧ c = ai then -((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) *
              (if i.1 = b.1 then (s i : ℂ) else 0) =
              if k = j ∧ c = a then -((1 / 2 : ℝ) : ℂ) * (s i : ℂ) else 0 := by
            rw [Finset.sum_eq_single ai]
            · have hiai : i.1 = ai.1 := rfl
              by_cases hkj : k = j <;> by_cases hca : c = a <;>
                simp [hiai, hkj, hca, hstar_r, h2inv, ha_ne_ai, ha_ne_ai.symm, hij, hij.symm]
            · intro b _ hbai
              have hne : i.1 ≠ b.1 := fun h => hbai (Fin.ext h.symm)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hsum_j : ∑ b : Fin n,
              (if k = i ∧ b = a then ((1 / Real.sqrt 2 : ℝ) : ℂ)
                else if k = j ∧ b = ai then -((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) *
              star (if j = i ∧ c = a then ((1 / Real.sqrt 2 : ℝ) : ℂ)
                else if j = j ∧ c = ai then -((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) *
              (if j.1 = b.1 then (s j : ℂ) else 0) =
              if k = i ∧ c = ai then -((1 / 2 : ℝ) : ℂ) * (s j : ℂ) else 0 := by
            rw [Finset.sum_eq_single a]
            · have hja : j.1 = a.1 := rfl
              by_cases hki : k = i <;> by_cases hci : c = ai <;>
                simp [hja, hki, hci, hstar_r, h2inv, ha_ne_ai, ha_ne_ai.symm, hij, hij.symm]
            · intro b _ hba
              have hne : j.1 ≠ b.1 := fun h => hba (Fin.ext h.symm)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum_i, hsum_j]
          by_cases hki : k = i
          · subst hki
            by_cases hci : c = ai
            · subst hci; simp [hij, Prod.mk.injEq, j, ai]
            · simp [hij, hci, Prod.mk.injEq, j, ai]
          · by_cases hkj : k = j
            · subst hkj
              by_cases hca : c = a
              · subst hca; simp [hij.symm, Prod.mk.injEq, j, ai]
              · simp [hij.symm, hca, Prod.mk.injEq, j, ai]
            · simp [hki, hkj, Prod.mk.injEq, j, ai]
        · intro r _ hr
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          refine Finset.sum_eq_zero fun b _ => by simp [hr.1, hr.2]
  · simp only [ha, ↓reduceDIte, Pi.zero_apply]
    have hcol : ∀ r : Fin m, ∀ b : Fin n,
        pureStatePTUnitary m n (r, b) (i, a) = if r = i ∧ b = a then 1 else 0 := by
      intro r b
      simp only [pureStatePTUnitary, Matrix.of_apply, ha, ↓reduceDIte]
      by_cases h1 : r = i ∧ b = a
      · rcases h1 with ⟨rfl, rfl⟩; simp
      · have hne : ¬(r.1 = i.1 ∧ b.1 = a.1) := fun ⟨h3, h4⟩ => h1 ⟨Fin.ext h3, Fin.ext h4⟩
        simp [h1, hne]
    simp_rw [hcol]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases hba : b = a
    · subst hba
      have hne : r.1 ≠ b.1 := by omega
      simp [hne]
    · simp [hba]

/-- Distinct standard `W`-eigenbasis vectors in the same NONZERO `W`-eigenspace have distinct
    images under `P ↦ P^Γ *ᵥ schmidtVec s`. -/
private lemma pureStatePTUnitary_distinct_nonzero {m n : ℕ} (hmn : m ≤ n)
    {s : Fin m → ℝ} (hs0 : ∀ i, 0 ≤ s i)
    {p q : Fin m × Fin n} (hpq : p ≠ q)
    (hweq : pureStatePTEigVal s p = pureStatePTEigVal s q)
    (hwne : pureStatePTEigVal s p ≠ 0) :
    (partialTranspose (ketbra (fun x => pureStatePTUnitary m n x p))).mulVec (schmidtVec s) ≠
    (partialTranspose (ketbra (fun x => pureStatePTUnitary m n x q))).mulVec (schmidtVec s) := by
  intro heq
  rcases p with ⟨i, a⟩
  rcases q with ⟨j, b⟩
  have ha : a.1 < m := by
    by_contra h; simp [pureStatePTEigVal, h] at hwne
  have hb : b.1 < m := by
    by_contra h; rw [hweq] at hwne; simp [pureStatePTEigVal, h] at hwne
  have hsi_pos : 0 < s i := by
    by_contra hle
    have h0 : s i = 0 := le_antisymm (not_lt.mp hle) (hs0 i)
    simp [pureStatePTEigVal, ha, h0] at hwne
  have hsa_pos : 0 < s ⟨a.1, ha⟩ := by
    by_contra hle
    have h0 : s ⟨a.1, ha⟩ = 0 := le_antisymm (not_lt.mp hle) (hs0 _)
    by_cases hia : i.1 = a.1
    · have : s i = 0 := by convert h0 using 1; exact congrArg s (Fin.ext hia)
      linarith
    · simp [pureStatePTEigVal, ha, hia, h0] at hwne
  have hwne_q : pureStatePTEigVal s (j, b) ≠ 0 := hweq ▸ hwne
  have hsj_pos : 0 < s j := by
    by_contra hle
    have h0 : s j = 0 := le_antisymm (not_lt.mp hle) (hs0 j)
    simp [pureStatePTEigVal, hb, h0] at hwne_q
  have hsb_pos : 0 < s ⟨b.1, hb⟩ := by
    by_contra hle
    have h0 : s ⟨b.1, hb⟩ = 0 := le_antisymm (not_lt.mp hle) (hs0 _)
    by_cases hjb : j.1 = b.1
    · have : s j = 0 := by convert h0 using 1; exact congrArg s (Fin.ext hjb)
      linarith
    · simp [pureStatePTEigVal, hb, hjb, h0] at hwne_q
  rw [pureStatePTUnitary_ketbra_pt_mulVec hmn s (i, a),
      pureStatePTUnitary_ketbra_pt_mulVec hmn s (j, b)] at heq
  simp only [ha, hb, ↓reduceDIte] at heq
  have heval : ∀ k : Fin m,
      (if i.1 = a.1 then (s i : ℂ) • stdBasis (i, a)
        else if i.1 < a.1 then ((1 / 2 : ℝ) : ℂ) • ((s ⟨a.1, ha⟩ : ℂ) • stdBasis (i, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩) +
            (s i : ℂ) • stdBasis (⟨a.1, ha⟩, a))
        else (-((1 / 2 : ℝ) : ℂ)) • ((s ⟨a.1, ha⟩ : ℂ) • stdBasis (i, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩) +
            (s i : ℂ) • stdBasis (⟨a.1, ha⟩, a))) (k, ⟨k.1, lt_of_lt_of_le k.2 hmn⟩) =
      (if j.1 = b.1 then (s j : ℂ) • stdBasis (j, b)
        else if j.1 < b.1 then ((1 / 2 : ℝ) : ℂ) • ((s ⟨b.1, hb⟩ : ℂ) • stdBasis (j, ⟨j.1, lt_of_lt_of_le j.2 hmn⟩) +
            (s j : ℂ) • stdBasis (⟨b.1, hb⟩, b))
        else (-((1 / 2 : ℝ) : ℂ)) • ((s ⟨b.1, hb⟩ : ℂ) • stdBasis (j, ⟨j.1, lt_of_lt_of_le j.2 hmn⟩) +
            (s j : ℂ) • stdBasis (⟨b.1, hb⟩, b))) (k, ⟨k.1, lt_of_lt_of_le k.2 hmn⟩) :=
    fun k => congr_fun heq (k, ⟨k.1, lt_of_lt_of_le k.2 hmn⟩)
  by_cases hia : i.1 = a.1 <;> by_cases hjb : j.1 = b.1
  · have hij : i ≠ j := fun h =>
      hpq (Prod.ext h (Fin.ext (hia.symm.trans ((congrArg Fin.val h).trans hjb))))
    have hk := heval i
    simp only [hia, hjb, ↓reduceIte, Pi.smul_apply, smul_eq_mul, stdBasis, Prod.mk.injEq,
      hij, false_and, mul_zero] at hk
    have ha_eq : (⟨i.1, lt_of_lt_of_le i.2 hmn⟩ : Fin n) = a := Fin.ext hia
    simp only [ha_eq, true_and, ↓reduceIte, mul_one] at hk
    have : s i = 0 := by exact_mod_cast hk
    linarith
  · have hne_jb : j ≠ ⟨b.1, hb⟩ := fun h => hjb (congrArg Fin.val h)
    have hchoose : ∃ k : Fin m, (k = j ∨ k = ⟨b.1, hb⟩) ∧ k ≠ i := by
      by_cases h : j = i
      · exact ⟨⟨b.1, hb⟩, Or.inr rfl, h ▸ hne_jb.symm⟩
      · exact ⟨j, Or.inl rfl, h⟩
    rcases hchoose with ⟨k, hk1, hki⟩
    have hk := heval k
    simp only [hia, hjb, ↓reduceIte] at hk
    split_ifs at hk with hlt
    · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, stdBasis, Prod.mk.injEq, hki,
        false_and, ↓reduceIte, mul_zero] at hk
      rcases hk1 with rfl | rfl
      · simp only [true_and, hne_jb, false_and, ↓reduceIte, mul_one, mul_zero, add_zero] at hk
        have : (1 / 2 : ℝ) * s ⟨b.1, hb⟩ = 0 := by exact_mod_cast hk.symm
        linarith
      · simp only [hne_jb.symm, false_and, true_and, ↓reduceIte, mul_one, mul_zero, zero_add] at hk
        have : (1 / 2 : ℝ) * s j = 0 := by exact_mod_cast hk.symm
        linarith
    · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, stdBasis, Prod.mk.injEq, hki,
        false_and, ↓reduceIte, mul_zero] at hk
      rcases hk1 with rfl | rfl
      · simp only [true_and, hne_jb, false_and, ↓reduceIte, mul_one, mul_zero, add_zero] at hk
        have : -(1 / 2 : ℝ) * s ⟨b.1, hb⟩ = 0 := by exact_mod_cast hk.symm
        linarith
      · simp only [hne_jb.symm, false_and, true_and, ↓reduceIte, mul_one, mul_zero, zero_add] at hk
        have : -(1 / 2 : ℝ) * s j = 0 := by exact_mod_cast hk.symm
        linarith
  · have hne_ia : i ≠ ⟨a.1, ha⟩ := fun h => hia (congrArg Fin.val h)
    have hchoose : ∃ k : Fin m, (k = i ∨ k = ⟨a.1, ha⟩) ∧ k ≠ j := by
      by_cases h : i = j
      · exact ⟨⟨a.1, ha⟩, Or.inr rfl, h ▸ hne_ia.symm⟩
      · exact ⟨i, Or.inl rfl, h⟩
    rcases hchoose with ⟨k, hk1, hkj⟩
    have hk := heval k
    simp only [hia, hjb, ↓reduceIte] at hk
    split_ifs at hk with hlt
    · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, stdBasis, Prod.mk.injEq, hkj,
        false_and, ↓reduceIte, mul_zero] at hk
      rcases hk1 with rfl | rfl
      · simp only [true_and, hne_ia, false_and, ↓reduceIte, mul_one, mul_zero, add_zero] at hk
        have : (1 / 2 : ℝ) * s ⟨a.1, ha⟩ = 0 := by exact_mod_cast hk
        linarith
      · simp only [hne_ia.symm, false_and, true_and, ↓reduceIte, mul_one, mul_zero, zero_add] at hk
        have : (1 / 2 : ℝ) * s i = 0 := by exact_mod_cast hk
        linarith
    · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, stdBasis, Prod.mk.injEq, hkj,
        false_and, ↓reduceIte, mul_zero] at hk
      rcases hk1 with rfl | rfl
      · simp only [true_and, hne_ia, false_and, ↓reduceIte, mul_one, mul_zero, add_zero] at hk
        have : -(1 / 2 : ℝ) * s ⟨a.1, ha⟩ = 0 := by exact_mod_cast hk
        linarith
      · simp only [hne_ia.symm, false_and, true_and, ↓reduceIte, mul_one, mul_zero, zero_add] at hk
        have : -(1 / 2 : ℝ) * s i = 0 := by exact_mod_cast hk
        linarith
  · have hsign_same : (i.1 < a.1) ↔ (j.1 < b.1) := by
      simp only [pureStatePTEigVal, ha, hb, hia, hjb, ↓reduceDIte, ↓reduceIte] at hweq
      by_cases h1 : i.1 < a.1 <;> by_cases h2 : j.1 < b.1
      · exact ⟨fun _ => h2, fun _ => h1⟩
      · simp only [h1, h2, ↓reduceIte] at hweq; nlinarith [mul_pos hsi_pos hsa_pos, mul_pos hsj_pos hsb_pos]
      · simp only [h1, h2, ↓reduceIte] at hweq; nlinarith [mul_pos hsi_pos hsa_pos, mul_pos hsj_pos hsb_pos]
      · exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    have hset_ne : ¬((i = j ∧ a.1 = b.1) ∨ (i.1 = b.1 ∧ a.1 = j.1)) := by
      intro hor
      rcases hor with ⟨rfl, hab⟩ | ⟨hib, haj⟩
      · exact hpq (Prod.ext rfl (Fin.ext hab))
      · have := hsign_same.mp; omega
    have hne_ia : i ≠ ⟨a.1, ha⟩ := fun h => hia (congrArg Fin.val h)
    have hchoose : ∃ k : Fin m, (k = i ∨ k = ⟨a.1, ha⟩) ∧ k ≠ j ∧ k ≠ ⟨b.1, hb⟩ := by
      by_cases h1 : i ≠ j ∧ i ≠ ⟨b.1, hb⟩
      · exact ⟨i, Or.inl rfl, h1.1, h1.2⟩
      · refine ⟨⟨a.1, ha⟩, Or.inr rfl, ?_, ?_⟩
        · intro h; push Not at h1
          by_cases hij : i = j
          · exact hne_ia (hij.trans h.symm)
          · exact hset_ne (Or.inr ⟨congrArg Fin.val (h1 hij), congrArg Fin.val h⟩)
        · intro h; push Not at h1
          by_cases hij : i = j
          · exact hset_ne (Or.inl ⟨hij, congrArg (Fin.val : Fin m → ℕ) h⟩)
          · exact hne_ia ((h1 hij).trans h.symm)
    rcases hchoose with ⟨k, hk1, hkj, hkb⟩
    have hk := heval k
    simp only [hia, hjb, ↓reduceIte] at hk
    by_cases h1 : i.1 < a.1
    · have h2 : j.1 < b.1 := hsign_same.mp h1
      simp only [h1, h2, ↓reduceIte, Pi.smul_apply, Pi.add_apply, smul_eq_mul, stdBasis,
        Prod.mk.injEq, hkj, hkb, false_and, mul_zero, add_zero] at hk
      rcases hk1 with rfl | rfl
      · simp only [true_and, hne_ia, false_and, ↓reduceIte, mul_one, mul_zero, add_zero] at hk
        have : (1 / 2 : ℝ) * s ⟨a.1, ha⟩ = 0 := by exact_mod_cast hk
        linarith
      · simp only [hne_ia.symm, false_and, true_and, ↓reduceIte, mul_one, mul_zero, zero_add] at hk
        have : (1 / 2 : ℝ) * s i = 0 := by exact_mod_cast hk
        linarith
    · have h2 : ¬(j.1 < b.1) := fun h => h1 (hsign_same.mpr h)
      simp only [h1, h2, ↓reduceIte, Pi.smul_apply, Pi.add_apply, smul_eq_mul, stdBasis,
        Prod.mk.injEq, hkj, hkb, false_and, mul_zero, add_zero] at hk
      rcases hk1 with rfl | rfl
      · simp only [true_and, hne_ia, false_and, ↓reduceIte, mul_one, mul_zero, add_zero] at hk
        have : -(1 / 2 : ℝ) * s ⟨a.1, ha⟩ = 0 := by exact_mod_cast hk
        linarith
      · simp only [hne_ia.symm, false_and, true_and, ↓reduceIte, mul_one, mul_zero, zero_add] at hk
        have : -(1 / 2 : ℝ) * s i = 0 := by exact_mod_cast hk
        linarith

private lemma dotProduct_stdBasis_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (p : ι) :
    star (stdBasis p) ⬝ᵥ A.mulVec (stdBasis p) = A p p := by
  simp only [dotProduct, Matrix.mulVec]
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single p]
    · simp [stdBasis]
    · intro r _ hr; simp [stdBasis, hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro r _ hr; simp [stdBasis, hr]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Helper for `step2_scalar_eigenspace`: conjugating a matrix `M0` (block-diagonal wrt `w_eig` and
    diagonal on `{w_eig = lam}`) by `permMat (Equiv.swap p0 q0)` changes only the `(p0, p0)` and
    `(q0, q0)` entries. -/
private lemma swap_conj_diff_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w_eig : ι → ℝ} {lam : ℝ} {p0 q0 : ι} (hp0 : w_eig p0 = lam) (hq0 : w_eig q0 = lam)
    (hpq : p0 ≠ q0) {M0 : Matrix ι ι ℂ} {da db : ℝ}
    (hdiag : ∀ x y : ι, w_eig x = lam → w_eig y = lam → x ≠ y → M0 x y = 0)
    (hzero : ∀ x y : ι, w_eig x ≠ w_eig y → M0 x y = 0)
    (hp0_val : M0 p0 p0 = (da : ℂ)) (hq0_val : M0 q0 q0 = (db : ℂ)) :
    permMat (Equiv.swap p0 q0) * M0 * (permMat (Equiv.swap p0 q0))ᴴ - M0 =
    ((db - da : ℝ) : ℂ) • (ketbra (stdBasis p0) - ketbra (stdBasis q0)) := by
  have hP_entry : ∀ x y : ι,
      (permMat (Equiv.swap p0 q0) * M0 * (permMat (Equiv.swap p0 q0))ᴴ) x y =
      M0 (Equiv.swap p0 q0 x) (Equiv.swap p0 q0 y) := by
    intro x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permMat, Matrix.of_apply]
    have hf1 : ∀ z, (if x = Equiv.swap p0 q0 z then (1 : ℂ) else 0) =
        if z = Equiv.swap p0 q0 x then 1 else 0 := fun z => by
      by_cases h : z = Equiv.swap p0 q0 x
      · subst h; simp
      · have h' : x ≠ Equiv.swap p0 q0 z := fun heq => h (by rw [heq, Equiv.swap_apply_self])
        simp [h, h']
    have hf2 : ∀ z, (if y = Equiv.swap p0 q0 z then (1 : ℂ) else 0) =
        if z = Equiv.swap p0 q0 y then 1 else 0 := fun z => by
      by_cases h : z = Equiv.swap p0 q0 y
      · subst h; simp
      · have h' : y ≠ Equiv.swap p0 q0 z := fun heq => h (by rw [heq, Equiv.swap_apply_self])
        simp [h, h']
    simp_rw [hf1, hf2]
    rw [Finset.sum_eq_single (Equiv.swap p0 q0 y)]
    · rw [Finset.sum_eq_single (Equiv.swap p0 q0 x)]
      · simp
      · intro z _ hz; simp [hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  ext x y
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ketbra, vecOuter,
    Matrix.of_apply, stdBasis, hP_entry]
  by_cases hx : x = p0 ∨ x = q0
  · by_cases hy : y = p0 ∨ y = q0
    · rcases hx with hx | hx <;> rcases hy with hy | hy
      · subst x; subst y; rw [Equiv.swap_apply_left, hq0_val, hp0_val]; simp [hpq]
      · subst x; subst y; rw [Equiv.swap_apply_left, Equiv.swap_apply_right,
          hdiag q0 p0 hq0 hp0 hpq.symm, hdiag p0 q0 hp0 hq0 hpq]; simp [hpq, hpq.symm]
      · subst x; subst y; rw [Equiv.swap_apply_right, Equiv.swap_apply_left,
          hdiag p0 q0 hp0 hq0 hpq, hdiag q0 p0 hq0 hp0 hpq.symm]; simp [hpq, hpq.symm]
      · subst x; subst y; rw [Equiv.swap_apply_right, hp0_val, hq0_val]; simp [hpq.symm]
    · push Not at hy
      rw [Equiv.swap_apply_of_ne_of_ne hy.1 hy.2]
      by_cases hwy : w_eig y = lam
      · rcases hx with hx | hx <;> subst x
        · rw [Equiv.swap_apply_left, hdiag q0 y hq0 hwy hy.2.symm, hdiag p0 y hp0 hwy hy.1.symm]
          simp [hy.1, hy.2]
        · rw [Equiv.swap_apply_right, hdiag p0 y hp0 hwy hy.1.symm, hdiag q0 y hq0 hwy hy.2.symm]
          simp [hy.1, hy.2]
      · rcases hx with hx | hx <;> subst x
        · rw [Equiv.swap_apply_left, hzero q0 y (hq0.symm ▸ Ne.symm hwy),
            hzero p0 y (hp0.symm ▸ Ne.symm hwy)]
          simp [hy.1, hy.2]
        · rw [Equiv.swap_apply_right, hzero p0 y (hp0.symm ▸ Ne.symm hwy),
            hzero q0 y (hq0.symm ▸ Ne.symm hwy)]
          simp [hy.1, hy.2]
  · push Not at hx
    rw [Equiv.swap_apply_of_ne_of_ne hx.1 hx.2]
    by_cases hy : y = p0 ∨ y = q0
    · by_cases hwx : w_eig x = lam
      · rcases hy with hy | hy <;> subst y
        · rw [Equiv.swap_apply_left, hdiag x q0 hwx hq0 hx.2, hdiag x p0 hwx hp0 hx.1]
          simp [hx.1, hx.2]
        · rw [Equiv.swap_apply_right, hdiag x p0 hwx hp0 hx.1, hdiag x q0 hwx hq0 hx.2]
          simp [hx.1, hx.2]
      · rcases hy with hy | hy <;> subst y
        · rw [Equiv.swap_apply_left, hzero x q0 (hq0.symm ▸ hwx), hzero x p0 (hp0.symm ▸ hwx)]
          simp [hx.1, hx.2]
        · rw [Equiv.swap_apply_right, hzero x p0 (hp0.symm ▸ hwx), hzero x q0 (hq0.symm ▸ hwx)]
          simp [hx.1, hx.2]
    · push Not at hy
      rw [Equiv.swap_apply_of_ne_of_ne hy.1 hy.2]
      simp [hx.1, hx.2, hy.1, hy.2]

/-- **Unified Eigenspace Scalarity Lemma (Steps 2b & 4a):**
    Let `R` be Hermitian, commuting with `W = (|v⟩⟨v|)^Γ = UW * diag(w_eig) * UWᴴ`, and satisfying
    `(V R Vᴴ)^Γ *ᵥ v = 0` for all `V ∈ C(W)`. For any `lam : ℝ` such that whenever `|E_lam| ≥ 2`
    there exists a distinguishing pair `p0 ≠ q0` in `E_lam` with `(P_{p0})^Γ v ≠ (P_{q0})^Γ v`,
    the matrix `R' = UWᴴ R UW` is a real scalar multiple of the identity on `E_lam`. -/
private lemma step2_scalar_eigenspace {m n : ℕ} (hmn : m ≤ n)
    (s : Fin m → ℝ)
    {R : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hR_H : R.IsHermitian)
    (hRW : R * partialTranspose (ketbra (schmidtVec s)) = partialTranspose (ketbra (schmidtVec s)) * R)
    (hcomm_R : ∀ V : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ,
      V ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ →
      V * partialTranspose (ketbra (schmidtVec s)) = partialTranspose (ketbra (schmidtVec s)) * V →
      (partialTranspose (V * R * Vᴴ)).mulVec (schmidtVec s) = 0)
    (lam : ℝ)
    (hpair : ∀ (_h2 : 2 ≤ Fintype.card {p : Fin m × Fin n // pureStatePTEigVal s p = lam}),
      ∃ p0 q0 : {p : Fin m × Fin n // pureStatePTEigVal s p = lam}, p0 ≠ q0 ∧
        (partialTranspose (ketbra (fun x => pureStatePTUnitary m n x p0.1))).mulVec (schmidtVec s) ≠
        (partialTranspose (ketbra (fun x => pureStatePTUnitary m n x q0.1))).mulVec (schmidtVec s)) :
    ∃ c : ℝ, ∀ p q : Fin m × Fin n,
      pureStatePTEigVal s p = lam → pureStatePTEigVal s q = lam →
      ((pureStatePTUnitary m n)ᴴ * R * pureStatePTUnitary m n) p q =
        if p = q then (c : ℂ) else 0 := by
  let UW := pureStatePTUnitary m n
  have hUW : UW ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ := pureStatePTUnitary_mem_unitaryGroup m n hmn
  have hUW1 : UWᴴ * UW = 1 := unitary_conjTranspose_mul hUW
  have hUW2 : UW * UWᴴ = 1 := unitary_mul_conjTranspose hUW
  have hUW' : UWᴴ ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact hUW1
  let w_eig : Fin m × Fin n → ℝ := pureStatePTEigVal s
  let W : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ := partialTranspose (ketbra (schmidtVec s))
  have hW_diag : W = UW * Matrix.diagonal (fun p => (w_eig p : ℂ)) * UWᴴ :=
    pureStatePT_diagonalization hmn s
  let R' : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ := UWᴴ * R * UW
  have hR'_H : R'.IsHermitian := by
    have := isHermitian_conj_unitary' hR_H UWᴴ
    simpa [R', Matrix.conjTranspose_conjTranspose] using this
  let S_idx := {p : Fin m × Fin n // w_eig p = lam}
  -- Case split on `Fintype.card S_idx`: 0, 1, or ≥ 2
  by_cases hcard0 : Fintype.card S_idx = 0
  · refine ⟨0, fun p _ hp _ => ?_⟩
    haveI : IsEmpty S_idx := Fintype.card_eq_zero_iff.mp hcard0
    exact IsEmpty.elim inferInstance (⟨p, hp⟩ : S_idx)
  · by_cases hcard1 : Fintype.card S_idx = 1
    · obtain ⟨p0⟩ : Nonempty S_idx := Fintype.card_pos_iff.mp (by omega)
      haveI : Subsingleton S_idx := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      refine ⟨(R' p0.1 p0.1).re, fun p q hp hq => ?_⟩
      have hp_eq : p = p0.1 := congrArg Subtype.val (Subsingleton.elim (⟨p, hp⟩ : S_idx) p0)
      have hq_eq : q = p0.1 := congrArg Subtype.val (Subsingleton.elim (⟨q, hq⟩ : S_idx) p0)
      subst hp_eq; subst hq_eq
      simp only [↓reduceIte]
      have him : (R' p0.1 p0.1).im = 0 := by
        have := congrArg Complex.im (congr_fun (congr_fun hR'_H.eq p0.1) p0.1)
        simp [Matrix.conjTranspose_apply] at this; linarith
      exact Complex.ext rfl him
    · have hcard2 : 2 ≤ Fintype.card S_idx := by omega
      obtain ⟨p0, q0, hp0q0, hdist⟩ := hpair hcard2
      let R_blk : Matrix S_idx S_idx ℂ := Matrix.of fun p q => R' p.1 q.1
      have hR_blk_H : R_blk.IsHermitian := by
        ext p q; simp only [R_blk, Matrix.conjTranspose_apply, Matrix.of_apply]
        have := congr_fun (congr_fun hR'_H.eq p.1) q.1
        simpa [Matrix.conjTranspose_apply] using this
      obtain ⟨U_blk, hU_blk_mem, hU_blk_eq⟩ : ∃ U_blk : Matrix S_idx S_idx ℂ,
          U_blk ∈ Matrix.unitaryGroup S_idx ℂ ∧
          U_blk = (hR_blk_H.eigenvectorUnitary : Matrix S_idx S_idx ℂ) :=
        ⟨hR_blk_H.eigenvectorUnitary, hR_blk_H.eigenvectorUnitary.2, rfl⟩
      let d_blk : S_idx → ℝ := hR_blk_H.eigenvalues
      have hR_blk_spec : R_blk = U_blk * Matrix.diagonal (fun k => (d_blk k : ℂ)) * U_blkᴴ := by
        rw [hU_blk_eq]
        simpa [d_blk, Matrix.star_eq_conjTranspose, Function.comp_def] using hR_blk_H.spectral_theorem
      -- Helper: any unitary `Q_blk` on `S_idx` embeds into `C(W)` via `UW * embed(Q_blk) * UWᴴ`
      have hembed : ∀ (Q_blk : Matrix S_idx S_idx ℂ), Q_blk ∈ Matrix.unitaryGroup S_idx ℂ →
          let V_diag : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
            Matrix.of fun a b =>
              if ha : w_eig a = lam then
                if hb : w_eig b = lam then Q_blk ⟨a, ha⟩ ⟨b, hb⟩ else 0
              else if a = b then 1 else 0
          V_diag ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ ∧
          (UW * V_diag * UWᴴ) ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ ∧
          (UW * V_diag * UWᴴ) * W = W * (UW * V_diag * UWᴴ) := by
        intro Q_blk hQ_blk V_diag
        have hVd_mem : V_diag ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ := by
          rw [Matrix.mem_unitaryGroup_iff]
          ext a b
          simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
            Matrix.one_apply]
          by_cases ha : w_eig a = lam
          · by_cases hb : w_eig b = lam
            · have hsum : ∑ c : Fin m × Fin n, V_diag a c * star (V_diag b c) =
                  ∑ c : S_idx, Q_blk ⟨a, ha⟩ c * star (Q_blk ⟨b, hb⟩ c) := by
                rw [← Finset.sum_subset (Finset.filter_subset (fun c => w_eig c = lam) Finset.univ)]
                · symm
                  refine Finset.sum_nbij (fun c : S_idx => c.1)
                    (fun c _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩)
                    (fun c1 _ c2 _ h => Subtype.ext h)
                    (fun c hc => ⟨⟨c, (Finset.mem_filter.mp hc).2⟩, Finset.mem_univ _, rfl⟩)
                    (fun c _ => by simp [V_diag, ha, hb, c.2])
                · intro c _ hc
                  have hc' : w_eig c ≠ lam := by simpa using hc
                  simp [V_diag, ha, hc']
              rw [hsum]
              have hQQ := congr_fun (congr_fun (unitary_mul_conjTranspose hQ_blk) ⟨a, ha⟩) ⟨b, hb⟩
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hQQ
              rw [hQQ]
              by_cases hab : a = b
              · subst hab; simp
              · have : (⟨a, ha⟩ : S_idx) ≠ ⟨b, hb⟩ := fun h => hab (congrArg Subtype.val h)
                simp [hab, this]
            · have hab : a ≠ b := fun h => hb (h ▸ ha)
              simp only [hab, ↓reduceIte]
              refine Finset.sum_eq_zero fun c _ => ?_
              by_cases hc : w_eig c = lam
              · have hbc : b ≠ c := fun h => hb (h ▸ hc)
                simp [V_diag, ha, hb, hc, hbc]
              · simp [V_diag, ha, hc]
          · by_cases hb : w_eig b = lam
            · have hab : a ≠ b := fun h => ha (h ▸ hb)
              simp only [hab, ↓reduceIte]
              refine Finset.sum_eq_zero fun c _ => ?_
              by_cases hc : w_eig c = lam
              · have hac : a ≠ c := fun h => ha (h ▸ hc)
                simp [V_diag, ha, hb, hc, hac]
              · simp [V_diag, hb, hc]
            · rw [Finset.sum_eq_single a]
              · simp only [V_diag, Matrix.of_apply, ha, hb, ↓reduceDIte]
                by_cases hab : a = b <;> simp [hab, Ne.symm]
              · intro c _ hca; simp [V_diag, ha, Ne.symm hca]
              · intro h; exact absurd (Finset.mem_univ _) h
        have hV_mem : UW * V_diag * UWᴴ ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ :=
          Submonoid.mul_mem _ (Submonoid.mul_mem _ hUW hVd_mem) hUW'
        have hV_comm : (UW * V_diag * UWᴴ) * W = W * (UW * V_diag * UWᴴ) := by
          have hD : V_diag * Matrix.diagonal (fun k => (w_eig k : ℂ)) =
              Matrix.diagonal (fun k => (w_eig k : ℂ)) * V_diag := by
            ext a b
            simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul,
              zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            by_cases ha : w_eig a = lam
            · by_cases hb : w_eig b = lam
              · simp [V_diag, ha, hb, mul_comm]
              · simp [V_diag, ha, hb]
            · by_cases hab : a = b
              · subst hab; simp [V_diag, ha, mul_comm]
              · simp [V_diag, ha, hab]
          rw [hW_diag]
          calc (UW * V_diag * UWᴴ) * (UW * Matrix.diagonal (fun k => (w_eig k : ℂ)) * UWᴴ)
              = UW * (V_diag * (UWᴴ * UW) * Matrix.diagonal (fun k => (w_eig k : ℂ))) * UWᴴ := by
                  simp only [Matrix.mul_assoc]
            _ = UW * (Matrix.diagonal (fun k => (w_eig k : ℂ)) * (UWᴴ * UW) * V_diag) * UWᴴ := by
                  congr 2; rw [hUW1, Matrix.mul_one, Matrix.mul_one, hD]
            _ = (UW * Matrix.diagonal (fun k => (w_eig k : ℂ)) * UWᴴ) * (UW * V_diag * UWᴴ) := by
                  simp only [Matrix.mul_assoc]
        exact ⟨hVd_mem, hV_mem, hV_comm⟩
      -- Show all eigenvalues `d_blk` are equal!
      have hall_eq : ∀ a b : S_idx, d_blk a = d_blk b := by
        intro a b
        by_contra hne_d
        have hab : a ≠ b := fun h => hne_d (congrArg d_blk h)
        -- Construct bijection `π : S_idx ≃ S_idx` with `π p0 = a` and `π q0 = b`
        let π1 : S_idx ≃ S_idx := Equiv.swap p0 a
        let π : S_idx ≃ S_idx := π1.trans (Equiv.swap (π1 q0) b)
        have hπ_p0 : π p0 = a := by
          have hp0_ne : π1 q0 ≠ a := fun h => hp0q0 (π1.injective (h.trans (Equiv.swap_apply_left p0 a).symm)).symm
          dsimp [π, π1]
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm hp0_ne) hab]
        have hπ_q0 : π q0 = b := by
          dsimp [π]; exact Equiv.swap_apply_left (π1 q0) b
        -- Conjugate `R` by `V1 = UW * embed(permMat π⁻¹ * U_blkᴴ) * UWᴴ ∈ C(W)`
        have hU_blk' : U_blkᴴ ∈ Matrix.unitaryGroup S_idx ℂ := by
          rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
          exact unitary_conjTranspose_mul hU_blk_mem
        let Q_blk : Matrix S_idx S_idx ℂ := permMat π.symm * U_blkᴴ
        have hQ_blk : Q_blk ∈ Matrix.unitaryGroup S_idx ℂ :=
          Submonoid.mul_mem _ (permMat_mem_unitaryGroup π.symm) hU_blk'
        obtain ⟨hVd_mem, hV1_mem, hV1_comm⟩ := hembed Q_blk hQ_blk
        let V_diag : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
          Matrix.of fun x y =>
            if hx : w_eig x = lam then
              if hy : w_eig y = lam then Q_blk ⟨x, hx⟩ ⟨y, hy⟩ else 0
            else if x = y then 1 else 0
        let V1 := UW * V_diag * UWᴴ
        let R0 := V1 * R * V1ᴴ
        -- On `S_idx`, `UWᴴ * R0 * UW` is diagonal with entries `d_blk (π k)`!
        have hR0_diag : ∀ x y : Fin m × Fin n, ∀ hx : w_eig x = lam, ∀ hy : w_eig y = lam,
            (UWᴴ * R0 * UW) x y = if x = y then (d_blk (π ⟨x, hx⟩) : ℂ) else 0 := by
          intro x y hx hy
          have hconj : UWᴴ * R0 * UW = V_diag * R' * V_diagᴴ := by
            calc UWᴴ * R0 * UW
                = (UWᴴ * UW) * V_diag * (UWᴴ * R * UW) * V_diagᴴ * (UWᴴ * UW) := by
                    simp only [R0, V1, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                      Matrix.mul_assoc]
              _ = V_diag * R' * V_diagᴴ := by rw [hUW1, Matrix.one_mul, Matrix.mul_one]
          rw [hconj]
          have hsub : (V_diag * R' * V_diagᴴ) x y = (Q_blk * R_blk * Q_blkᴴ) ⟨x, hx⟩ ⟨y, hy⟩ := by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
            have hinner : ∀ c : Fin m × Fin n,
                (∑ r : Fin m × Fin n, V_diag x r * R' r c) * star (V_diag y c) =
                if hc : w_eig c = lam then
                  (∑ r : S_idx, Q_blk ⟨x, hx⟩ r * R_blk r ⟨c, hc⟩) * star (Q_blk ⟨y, hy⟩ ⟨c, hc⟩)
                else 0 := by
              intro c
              by_cases hc : w_eig c = lam
              · simp only [hc, ↓reduceDIte]
                congr 1
                · rw [← Finset.sum_subset (Finset.filter_subset (fun r => w_eig r = lam) Finset.univ)]
                  · symm
                    refine Finset.sum_nbij (fun r : S_idx => r.1)
                      (fun r _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩)
                      (fun r1 _ r2 _ h => Subtype.ext h)
                      (fun r hr => ⟨⟨r, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩)
                      (fun r _ => by simp [V_diag, R_blk, hx, r.2])
                  · intro r _ hr
                    have hr' : w_eig r ≠ lam := by simpa using hr
                    simp [V_diag, hx, hr']
                · simp [V_diag, hy, hc]
              · simp [V_diag, hy, hc]
            simp_rw [hinner]
            rw [← Finset.sum_subset (Finset.filter_subset (fun c => w_eig c = lam) Finset.univ)]
            · symm
              refine Finset.sum_nbij (fun c : S_idx => c.1)
                (fun c _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩)
                (fun c1 _ c2 _ h => Subtype.ext h)
                (fun c hc => ⟨⟨c, (Finset.mem_filter.mp hc).2⟩, Finset.mem_univ _, rfl⟩)
                (fun c _ => by simp [c.2])
            · intro c _ hc
              have hc' : w_eig c ≠ lam := by simpa using hc
              simp [hc']
          rw [hsub]
          have hQRQ : Q_blk * R_blk * Q_blkᴴ = Matrix.diagonal (fun k : S_idx => (d_blk (π k) : ℂ)) := by
            have h1 : U_blkᴴ * R_blk * U_blk = Matrix.diagonal (fun k : S_idx => (d_blk k : ℂ)) := by
              rw [hR_blk_spec]
              calc U_blkᴴ * (U_blk * Matrix.diagonal (fun k => (d_blk k : ℂ)) * U_blkᴴ) * U_blk
                  = (U_blkᴴ * U_blk) * Matrix.diagonal (fun k => (d_blk k : ℂ)) * (U_blkᴴ * U_blk) := by
                      simp only [Matrix.mul_assoc]
                _ = Matrix.diagonal (fun k => (d_blk k : ℂ)) := by
                      rw [unitary_conjTranspose_mul hU_blk_mem, Matrix.one_mul, Matrix.mul_one]
            calc Q_blk * R_blk * Q_blkᴴ
                = permMat π.symm * (U_blkᴴ * R_blk * U_blk) * (permMat π.symm)ᴴ := by
                    simp only [Q_blk, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                      Matrix.mul_assoc]
              _ = permMat π.symm * Matrix.diagonal (fun k : S_idx => (d_blk k : ℂ)) * (permMat π.symm)ᴴ := by
                    rw [h1]
              _ = Matrix.diagonal (fun k : S_idx => (d_blk (π k) : ℂ)) := by
                    ext u v
                    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permMat,
                      Matrix.of_apply, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
                      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
                    by_cases huv : u = v
                    · subst huv
                      rw [Finset.sum_eq_single (π u)]
                      · simp
                      · intro r _ hr
                        have : u ≠ π.symm r := fun h => hr (by rw [h, Equiv.apply_symm_apply])
                        simp [this]
                      · intro h; exact absurd (Finset.mem_univ _) h
                    · simp only [huv, ↓reduceIte]
                      refine Finset.sum_eq_zero fun r _ => ?_
                      by_cases h1 : u = π.symm r
                      · have h2 : v ≠ π.symm r := fun h => huv (h1.trans h.symm)
                        simp [h2]
                      · simp [h1]
          rw [hQRQ, Matrix.diagonal_apply]
          by_cases hxy : x = y
          · subst hxy; simp
          · have : (⟨x, hx⟩ : S_idx) ≠ ⟨y, hy⟩ := fun h => hxy (congrArg Subtype.val h)
            simp [hxy, this]
        -- Now apply swap `S = UW * permMat (Equiv.swap p0.1 q0.1) * UWᴴ ∈ C(W)` to `R0`!
        have hp0q0_val : p0.1 ≠ q0.1 := fun h => hp0q0 (Subtype.ext h)
        let S_blk : Matrix S_idx S_idx ℂ := permMat (Equiv.swap p0 q0)
        obtain ⟨_, hS_mem, hS_comm⟩ := hembed S_blk (permMat_mem_unitaryGroup (Equiv.swap p0 q0))
        let S_diag : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
          Matrix.of fun x y =>
            if hx : w_eig x = lam then
              if hy : w_eig y = lam then S_blk ⟨x, hx⟩ ⟨y, hy⟩ else 0
            else if x = y then 1 else 0
        have hS_diag_eq : S_diag = permMat (Equiv.swap p0.1 q0.1) := by
          ext x y
          simp only [S_diag, S_blk, permMat, Matrix.of_apply]
          by_cases hx : w_eig x = lam
          · by_cases hy : w_eig y = lam
            · simp only [hx, hy, ↓reduceDIte]
              have hiff : (⟨x, hx⟩ : S_idx) = Equiv.swap p0 q0 ⟨y, hy⟩ ↔ x = Equiv.swap p0.1 q0.1 y := by
                by_cases h1 : y = p0.1
                · subst h1
                  have : (⟨p0.1, hy⟩ : S_idx) = p0 := Subtype.ext rfl
                  rw [this, Equiv.swap_apply_left, Equiv.swap_apply_left]
                  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
                · by_cases h2 : y = q0.1
                  · subst h2
                    have : (⟨q0.1, hy⟩ : S_idx) = q0 := Subtype.ext rfl
                    rw [this, Equiv.swap_apply_right, Equiv.swap_apply_right]
                    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
                  · have h1' : (⟨y, hy⟩ : S_idx) ≠ p0 := fun h => h1 (congrArg Subtype.val h)
                    have h2' : (⟨y, hy⟩ : S_idx) ≠ q0 := fun h => h2 (congrArg Subtype.val h)
                    rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2]
                    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
              simp [hiff]
            · simp only [hx, hy, ↓reduceDIte]
              have hne : x ≠ Equiv.swap p0.1 q0.1 y := by
                intro heq
                have hy_ne_p0 : y ≠ p0.1 := fun h => hy (h ▸ p0.2)
                have hy_ne_q0 : y ≠ q0.1 := fun h => hy (h ▸ q0.2)
                rw [Equiv.swap_apply_of_ne_of_ne hy_ne_p0 hy_ne_q0] at heq
                exact hy (heq ▸ hx)
              simp [hne]
          · simp only [hx, ↓reduceDIte]
            by_cases hy : y = p0.1
            · subst hy
              have hx1 : x ≠ p0.1 := fun h => hx (h ▸ p0.2)
              have hx2 : x ≠ q0.1 := fun h => hx (h ▸ q0.2)
              rw [Equiv.swap_apply_left]; simp [hx1, hx2]
            · by_cases hy2 : y = q0.1
              · subst hy2
                have hx1 : x ≠ p0.1 := fun h => hx (h ▸ p0.2)
                have hx2 : x ≠ q0.1 := fun h => hx (h ▸ q0.2)
                rw [Equiv.swap_apply_right]; simp [hx1, hx2]
              · rw [Equiv.swap_apply_of_ne_of_ne hy hy2]
        let S := UW * S_diag * UWᴴ
        have h1 := hcomm_R V1 hV1_mem hV1_comm
        have hSV1_mem : S * V1 ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ :=
          Submonoid.mul_mem _ hS_mem hV1_mem
        have hSV1_comm : (S * V1) * W = W * (S * V1) := by
          calc S * V1 * W = S * (V1 * W) := Matrix.mul_assoc _ _ _
            _ = S * (W * V1) := by rw [hV1_comm]
            _ = (S * W) * V1 := (Matrix.mul_assoc _ _ _).symm
            _ = (W * S) * V1 := by rw [hS_comm]
            _ = W * (S * V1) := Matrix.mul_assoc _ _ _
        have h2 := hcomm_R (S * V1) hSV1_mem hSV1_comm
        have hSR0 : (S * V1) * R * (S * V1)ᴴ = S * R0 * Sᴴ := by
          simp only [R0, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [hSR0] at h2
        have hR0_zero_diff : ∀ x y : Fin m × Fin n, w_eig x ≠ w_eig y → (UWᴴ * R0 * UW) x y = 0 := by
          have hR0_W : R0 * W = W * R0 := by
            have hV1H_W : V1ᴴ * W = W * V1ᴴ := by
              have hV11 : V1 * V1ᴴ = 1 := unitary_mul_conjTranspose hV1_mem
              have hV12 : V1ᴴ * V1 = 1 := unitary_conjTranspose_mul hV1_mem
              calc V1ᴴ * W = V1ᴴ * (W * (V1 * V1ᴴ)) := by rw [hV11, Matrix.mul_one]
                _ = V1ᴴ * ((W * V1) * V1ᴴ) := by simp only [Matrix.mul_assoc]
                _ = V1ᴴ * ((V1 * W) * V1ᴴ) := by rw [← hV1_comm]
                _ = (V1ᴴ * V1) * (W * V1ᴴ) := by simp only [Matrix.mul_assoc]
                _ = W * V1ᴴ := by rw [hV12, Matrix.one_mul]
            calc R0 * W = V1 * R * (V1ᴴ * W) := by simp only [R0, Matrix.mul_assoc]
              _ = V1 * (R * W) * V1ᴴ := by rw [hV1H_W]; simp only [Matrix.mul_assoc]
              _ = V1 * (W * R) * V1ᴴ := by rw [hRW]
              _ = (V1 * W) * R * V1ᴴ := by simp only [Matrix.mul_assoc]
              _ = (W * V1) * R * V1ᴴ := by rw [hV1_comm]
              _ = W * R0 := by simp only [R0, Matrix.mul_assoc]
          have hcomm_D : (UWᴴ * R0 * UW) * Matrix.diagonal (fun k => (w_eig k : ℂ)) =
              Matrix.diagonal (fun k => (w_eig k : ℂ)) * (UWᴴ * R0 * UW) := by
            calc (UWᴴ * R0 * UW) * Matrix.diagonal (fun k => (w_eig k : ℂ))
                = UWᴴ * R0 * ((UW * Matrix.diagonal (fun k => (w_eig k : ℂ))) * (UWᴴ * UW)) := by
                    rw [hUW1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
              _ = UWᴴ * (R0 * (UW * Matrix.diagonal (fun k => (w_eig k : ℂ)) * UWᴴ)) * UW := by
                    simp only [Matrix.mul_assoc]
              _ = UWᴴ * (R0 * W) * UW := by rw [← hW_diag]
              _ = UWᴴ * (W * R0) * UW := by rw [hR0_W]
              _ = (UWᴴ * UW) * Matrix.diagonal (fun k => (w_eig k : ℂ)) * (UWᴴ * R0 * UW) := by
                    rw [hW_diag]; simp only [Matrix.mul_assoc]
              _ = Matrix.diagonal (fun k => (w_eig k : ℂ)) * (UWᴴ * R0 * UW) := by
                    rw [hUW1, Matrix.one_mul]
          intro x y hxy
          have h := congr_fun (congr_fun hcomm_D x) y
          simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
            Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
          have hne : (w_eig y : ℂ) - (w_eig x : ℂ) ≠ 0 := by
            exact_mod_cast sub_ne_zero.mpr (Ne.symm hxy)
          exact (mul_eq_zero.mp (by
            have h' : (UWᴴ * R0 * UW) x y * (w_eig y : ℂ) = (w_eig x : ℂ) * (UWᴴ * R0 * UW) x y := h
            linear_combination h')).resolve_left hne
        have hdiff_mat : S * R0 * Sᴴ - R0 =
            ((d_blk b - d_blk a : ℝ) : ℂ) •
              (ketbra (fun x => UW x p0.1) - ketbra (fun x => UW x q0.1)) := by
          obtain ⟨R0', hR0'_eq⟩ : ∃ R0' : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ, R0' = R0 := ⟨_, rfl⟩
          obtain ⟨S', hS'_eq⟩ : ∃ S' : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ, S' = S := ⟨_, rfl⟩
          obtain ⟨UW', hUW'_eq⟩ : ∃ UW' : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ, UW' = UW := ⟨_, rfl⟩
          obtain ⟨M0, hM0_eq⟩ : ∃ M0 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ, M0 = UW'ᴴ * R0' * UW' := ⟨_, rfl⟩
          have hUW'1 : UW'ᴴ * UW' = 1 := hUW'_eq ▸ hUW1
          have hUW'2 : UW' * UW'ᴴ = 1 := hUW'_eq ▸ hUW2
          have hS'_diag : S' = UW' * permMat (Equiv.swap p0.1 q0.1) * UW'ᴴ := by
            rw [hS'_eq, hUW'_eq]; dsimp only [S]; rw [hS_diag_eq]
          rw [← hR0'_eq, ← hS'_eq, ← hUW'_eq]
          have hconj_diff : UW'ᴴ * (S' * R0' * S'ᴴ - R0') * UW' =
              ((d_blk b - d_blk a : ℝ) : ℂ) • (ketbra (stdBasis p0.1) - ketbra (stdBasis q0.1)) := by
            have hL1 : UW'ᴴ * (S' * R0' * S'ᴴ) * UW' =
                permMat (Equiv.swap p0.1 q0.1) * M0 * (permMat (Equiv.swap p0.1 q0.1))ᴴ := by
              calc UW'ᴴ * (S' * R0' * S'ᴴ) * UW'
                  = (UW'ᴴ * UW') * permMat (Equiv.swap p0.1 q0.1) * (UW'ᴴ * R0' * UW') *
                      (permMat (Equiv.swap p0.1 q0.1))ᴴ * (UW'ᴴ * UW') := by
                      rw [hS'_diag]
                      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                        Matrix.mul_assoc]
                _ = permMat (Equiv.swap p0.1 q0.1) * M0 * (permMat (Equiv.swap p0.1 q0.1))ᴴ := by
                      rw [hUW'1, Matrix.one_mul, Matrix.mul_one, hM0_eq]
            have hL : UW'ᴴ * (S' * R0' * S'ᴴ - R0') * UW' =
                permMat (Equiv.swap p0.1 q0.1) * M0 * (permMat (Equiv.swap p0.1 q0.1))ᴴ - M0 := by
              rw [Matrix.mul_sub, Matrix.sub_mul, hL1, hM0_eq]
            rw [hL]
            refine swap_conj_diff_eq p0.2 q0.2 hp0q0_val
              (fun x y hx hy hxy => by rw [hM0_eq, hUW'_eq, hR0'_eq, hR0_diag x y hx hy, if_neg hxy])
              (fun x y hxy => by rw [hM0_eq, hUW'_eq, hR0'_eq]; exact hR0_zero_diff x y hxy)
              (by rw [hM0_eq, hUW'_eq, hR0'_eq, hR0_diag p0.1 p0.1 p0.2 p0.2, if_pos rfl, hπ_p0])
              (by rw [hM0_eq, hUW'_eq, hR0'_eq, hR0_diag q0.1 q0.1 q0.2 q0.2, if_pos rfl, hπ_q0])
          calc S' * R0' * S'ᴴ - R0'
              = UW' * (UW'ᴴ * (S' * R0' * S'ᴴ - R0') * UW') * UW'ᴴ := by
                  calc S' * R0' * S'ᴴ - R0' = (UW' * UW'ᴴ) * (S' * R0' * S'ᴴ - R0') * (UW' * UW'ᴴ) := by
                          rw [hUW'2, Matrix.one_mul, Matrix.mul_one]
                    _ = UW' * (UW'ᴴ * (S' * R0' * S'ᴴ - R0') * UW') * UW'ᴴ := by simp only [Matrix.mul_assoc]
            _ = ((d_blk b - d_blk a : ℝ) : ℂ) •
                  (UW' * ketbra (stdBasis p0.1) * UW'ᴴ - UW' * ketbra (stdBasis q0.1) * UW'ᴴ) := by
                  rw [hconj_diff, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]
            _ = ((d_blk b - d_blk a : ℝ) : ℂ) •
                  (ketbra (fun x => UW' x p0.1) - ketbra (fun x => UW' x q0.1)) := by
                  have hcol_ket : ∀ r : Fin m × Fin n,
                      UW' * ketbra (stdBasis r) * UW'ᴴ = ketbra (fun x => UW' x r) := fun r => by
                    rw [ketbra_conj_unitary]
                    congr 1; ext x; simp [Matrix.mulVec, dotProduct, stdBasis]
                  rw [hcol_ket p0.1, hcol_ket q0.1]
        have hpt0 : (partialTranspose (S * R0 * Sᴴ - R0)).mulVec (schmidtVec s) = 0 := by
          have hsub_pt : partialTranspose (S * R0 * Sᴴ - R0) =
              partialTranspose (S * R0 * Sᴴ) - partialTranspose R0 := by
            ext ⟨i, c⟩ ⟨j, d⟩; simp [partialTranspose]
          rw [hsub_pt, Matrix.sub_mulVec, h2, h1, sub_self]
        rw [hdiff_mat] at hpt0
        have hpt_lin : partialTranspose (((d_blk b - d_blk a : ℝ) : ℂ) •
              (ketbra (fun x => UW x p0.1) - ketbra (fun x => UW x q0.1))) =
            ((d_blk b - d_blk a : ℝ) : ℂ) •
              (partialTranspose (ketbra (fun x => UW x p0.1)) -
                partialTranspose (ketbra (fun x => UW x q0.1))) := by
          ext ⟨i, c⟩ ⟨j, d⟩; simp [partialTranspose]
        rw [hpt_lin, Matrix.smul_mulVec, Matrix.sub_mulVec] at hpt0
        have hne_C : ((d_blk b - d_blk a : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast sub_ne_zero.mpr (Ne.symm hne_d)
        have hsub0 : (partialTranspose (ketbra (fun x => UW x p0.1))).mulVec (schmidtVec s) -
            (partialTranspose (ketbra (fun x => UW x q0.1))).mulVec (schmidtVec s) = 0 := by
          ext x
          have hx := congr_fun hpt0 x
          simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hx
          exact (mul_eq_zero.mp hx).resolve_left hne_C
        exact hdist (sub_eq_zero.mp hsub0)
      -- Now `d_blk` is constant `= d_blk p0` on `S_idx`, so `R_blk = d_blk p0 • 1`!
      refine ⟨d_blk p0, fun p q hp hq => ?_⟩
      have hdiag_const : Matrix.diagonal (fun k : S_idx => (d_blk k : ℂ)) = (d_blk p0 : ℂ) • 1 := by
        ext x y; by_cases h : x = y
        · subst h; simp [hall_eq x p0]
        · simp [h]
      have hR_scalar : R_blk = (d_blk p0 : ℂ) • 1 := by
        rw [hR_blk_spec, hdiag_const, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          unitary_mul_conjTranspose hU_blk_mem]
      have h := congr_fun (congr_fun hR_scalar ⟨p, hp⟩) ⟨q, hq⟩
      simp only [R_blk, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
      change R' p q = _
      rw [h]
      by_cases hpq : p = q
      · subst hpq; simp
      · have : (⟨p, hp⟩ : S_idx) ≠ ⟨q, hq⟩ := fun h1 => hpq (congrArg Subtype.val h1)
        simp [hpq, this]
/-- **Step 2c (`R ⪰ 0`):** If `W = (|v⟩⟨v|)^Γ` (`v = schmidtVec s`, `s 0 > 0`) and `Xt` satisfy
    commutation, anti-monotonicity, and `R' = UWᴴ (Xt - t I) UW` is scalar on the `s_0^2`-eigenspace
    of `W`, then `R := Xt - t I` is positive semidefinite. -/
private lemma step2_R_posSemidef {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    {s : Fin m → ℝ} (hs_anti : Antitone s) (hs0 : ∀ i, 0 ≤ s i) (hs0_pos : 0 < s ⟨0, by omega⟩)
    {Xt : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hXt : Xt.IsHermitian)
    {t : ℝ} (ht_le_00 : t ≤ (Xt (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨0, by omega⟩, ⟨0, by omega⟩)).re)
    (hXt_comm : Xt * partialTranspose (ketbra (schmidtVec s)) =
      partialTranspose (ketbra (schmidtVec s)) * Xt)
    (hantimono : ∀ (P : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) (w x : Fin m × Fin n → ℝ),
      P ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ →
      partialTranspose (ketbra (schmidtVec s)) = P * Matrix.diagonal (fun k => (w k : ℂ)) * Pᴴ →
      Xt = P * Matrix.diagonal (fun k => (x k : ℂ)) * Pᴴ →
      ∀ p q, (w p - w q) * (x p - x q) ≤ 0)
    (hR'_zero_diff : ∀ p q : Fin m × Fin n, pureStatePTEigVal s p ≠ pureStatePTEigVal s q →
      ((pureStatePTUnitary m n)ᴴ * (Xt - (t : ℂ) • 1) * pureStatePTUnitary m n) p q = 0)
    (hscalar_max : ∃ c0 : ℝ, ∀ p q : Fin m × Fin n,
      pureStatePTEigVal s p = s ⟨0, by omega⟩ ^ 2 →
      pureStatePTEigVal s q = s ⟨0, by omega⟩ ^ 2 →
      ((pureStatePTUnitary m n)ᴴ * (Xt - (t : ℂ) • 1) * pureStatePTUnitary m n) p q =
        if p = q then (c0 : ℂ) else 0) :
    (Xt - (t : ℂ) • 1).PosSemidef := by
  haveI : Nonempty (Fin m × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  let W : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ := partialTranspose (ketbra (schmidtVec s))
  have hW : W.IsHermitian := partialTranspose_isHermitian (ketbra_isHermitian (schmidtVec s))
  let UW := pureStatePTUnitary m n
  have hUW : UW ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ := pureStatePTUnitary_mem_unitaryGroup m n hmn
  have hUW1 : UWᴴ * UW = 1 := unitary_conjTranspose_mul hUW
  have hUW2 : UW * UWᴴ = 1 := unitary_mul_conjTranspose hUW
  let w_eig : Fin m × Fin n → ℝ := pureStatePTEigVal s
  have hW_diag : W = UW * Matrix.diagonal (fun p => (w_eig p : ℂ)) * UWᴴ :=
    pureStatePT_diagonalization hmn s
  let R : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ := Xt - (t : ℂ) • 1
  let R' : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ := UWᴴ * R * UW
  obtain ⟨P, wP, xP, hP_mem, hW_P, hXt_P⟩ := exists_simultaneous_eigenbasis hW hXt hXt_comm.symm
  have hPP : P * Pᴴ = 1 := unitary_mul_conjTranspose hP_mem
  have hPP' : Pᴴ * P = 1 := unitary_conjTranspose_mul hP_mem
  have hw_max : ∀ k : Fin m × Fin n, wP k ≤ s ⟨0, by omega⟩ ^ 2 := by
    intro k
    have hcol : (star (fun x => P x k) ⬝ᵥ W.mulVec (fun x => P x k)).re = wP k := by
      have hWP : W * P = P * Matrix.diagonal (fun r => (wP r : ℂ)) := by
        calc W * P = P * Matrix.diagonal (fun r => (wP r : ℂ)) * (Pᴴ * P) := by
                rw [hW_P, Matrix.mul_assoc]
          _ = _ := by rw [hPP', Matrix.mul_one]
      have hmv : W.mulVec (fun x => P x k) = (wP k : ℂ) • (fun x => P x k) := by
        ext x; have hx := congr_fun (congr_fun hWP x) k
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, mul_comm] using hx
      rw [hmv, dotProduct_smul, smul_eq_mul]
      have h1 := congr_fun (congr_fun hPP' k) k
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
      have hdot : star (fun x => P x k) ⬝ᵥ (fun x => P x k) = 1 := h1
      rw [hdot, mul_one, Complex.ofReal_re]
    rw [← hcol]
    have hUW_max : ∀ q : Fin m × Fin n, w_eig q ≤ s ⟨0, by omega⟩ ^ 2 := by
      intro ⟨i, a⟩
      simp only [w_eig, pureStatePTEigVal]
      split_ifs with ha heq hlt
      · have hi : s i ≤ s ⟨0, by omega⟩ := hs_anti (show (⟨0, by omega⟩ : Fin m) ≤ i from Nat.zero_le i.1)
        nlinarith [hs0 i, hs0 ⟨0, by omega⟩]
      · have hi : s i ≤ s ⟨0, by omega⟩ := hs_anti (show (⟨0, by omega⟩ : Fin m) ≤ i from Nat.zero_le i.1)
        have ha' : s ⟨a.1, ha⟩ ≤ s ⟨0, by omega⟩ := hs_anti (show (⟨0, by omega⟩ : Fin m) ≤ ⟨a.1, ha⟩ from Nat.zero_le a.1)
        nlinarith [hs0 i, hs0 ⟨a.1, ha⟩, hs0 ⟨0, by omega⟩]
      · nlinarith [hs0 i, hs0 ⟨a.1, ha⟩, hs0 ⟨0, by omega⟩]
      · exact sq_nonneg _
    have hray := rayleigh_le_lambdaMax hW (fun x => P x k)
    have hnorm : ∑ x, ‖P x k‖ ^ 2 = 1 := by
      have h1 := congr_fun (congr_fun hPP' k) k
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
      have hre := congrArg Complex.re h1
      rw [Complex.re_sum, Complex.one_re] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hnorm, mul_one] at hray
    have hlam_le : lambdaMax hW ≤ s ⟨0, by omega⟩ ^ 2 := by
      have hsort := eigAsc_eq_sort_of_unitary_diag hW hUW w_eig hW_diag
      unfold lambdaMax; rw [Finset.sup'_le_iff]; intro q _
      let e := Fintype.equivFin (Fin m × Fin n)
      let r := (Tuple.sort (hW.eigenvalues ∘ e.symm)).symm (e q)
      have hq : hW.eigenvalues q = eigAsc hW r := by simp [eigAsc, e, r]
      rw [hq, hsort]; exact hUW_max _
    linarith
  have hex_max : ∃ k0 : Fin m × Fin n, wP k0 = s ⟨0, by omega⟩ ^ 2 := by
    have hcp1 : W.charpoly = ∏ q : Fin m × Fin n, (Polynomial.X - Polynomial.C (wP q : ℂ)) := by
      rw [hW_P, charpoly_unitary_conj hP_mem, Matrix.charpoly_diagonal]
    have hcp2 : W.charpoly = ∏ q : Fin m × Fin n, (Polynomial.X - Polynomial.C (w_eig q : ℂ)) := by
      rw [hW_diag, charpoly_unitary_conj hUW, Matrix.charpoly_diagonal]
    have heval := congrArg (Polynomial.eval ((s ⟨0, by omega⟩ ^ 2 : ℝ) : ℂ)) (hcp1.symm.trans hcp2)
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at heval
    have hrhs0 : (∏ q : Fin m × Fin n, (((s ⟨0, by omega⟩ ^ 2 : ℝ) : ℂ) - (w_eig q : ℂ))) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩, ⟨0, by omega⟩)) ?_
      simp [w_eig, pureStatePTEigVal, show (0 : ℕ) < m by omega]
    rw [hrhs0, Finset.prod_eq_zero_iff] at heval
    rcases heval with ⟨k0, _, hk0⟩
    exact ⟨k0, by exact_mod_cast (sub_eq_zero.mp hk0).symm⟩
  obtain ⟨k0, hk0⟩ := hex_max
  let p00 : Fin m × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  have hp00_w : w_eig p00 = s ⟨0, by omega⟩ ^ 2 := by
    simp [w_eig, pureStatePTEigVal, p00, show (0 : ℕ) < m by omega]
  obtain ⟨c0, hc0⟩ := hscalar_max
  have hx_max_eq : ∀ k : Fin m × Fin n, wP k = s ⟨0, by omega⟩ ^ 2 → xP k = (Xt p00 p00).re := by
    intro k hk
    have hcol_R : (star (fun x => P x k) ⬝ᵥ R.mulVec (fun x => P x k)).re = xP k - t := by
      have hXtP : Xt * P = P * Matrix.diagonal (fun r => (xP r : ℂ)) := by
        calc Xt * P = P * Matrix.diagonal (fun r => (xP r : ℂ)) * (Pᴴ * P) := by
                rw [hXt_P, Matrix.mul_assoc]
          _ = _ := by rw [hPP', Matrix.mul_one]
      have hmv : Xt.mulVec (fun x => P x k) = (xP k : ℂ) • (fun x => P x k) := by
        ext x; have hx := congr_fun (congr_fun hXtP x) k
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, mul_comm] using hx
      have h1 := congr_fun (congr_fun hPP' k) k
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
      have hdot : star (fun x => P x k) ⬝ᵥ (fun x => P x k) = 1 := h1
      simp only [R, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hmv,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, hdot, mul_one, Complex.sub_re,
        Complex.ofReal_re]
    let u : Fin m × Fin n → ℂ := UWᴴ.mulVec (fun x => P x k)
    have hu_supp : ∀ q, w_eig q ≠ s ⟨0, by omega⟩ ^ 2 → u q = 0 := by
      intro q hq
      have hWP : W * P = P * Matrix.diagonal (fun r => (wP r : ℂ)) := by
        calc W * P = P * Matrix.diagonal (fun r => (wP r : ℂ)) * (Pᴴ * P) := by
                rw [hW_P, Matrix.mul_assoc]
          _ = _ := by rw [hPP', Matrix.mul_one]
      have hmv : W.mulVec (fun x => P x k) = ((s ⟨0, by omega⟩ ^ 2 : ℝ) : ℂ) • (fun x => P x k) := by
        ext x; have hx := congr_fun (congr_fun hWP x) k
        rw [← hk]
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, mul_comm] using hx
      have hdu : (Matrix.diagonal (fun r => (w_eig r : ℂ))).mulVec u =
          ((s ⟨0, by omega⟩ ^ 2 : ℝ) : ℂ) • u := by
        calc (Matrix.diagonal (fun r => (w_eig r : ℂ))).mulVec u
            = (Matrix.diagonal (fun r => (w_eig r : ℂ)) * UWᴴ).mulVec (fun x => P x k) := by
                rw [Matrix.mulVec_mulVec]
          _ = (UWᴴ * W).mulVec (fun x => P x k) := by
                rw [hW_diag, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUW1, Matrix.one_mul]
          _ = UWᴴ.mulVec (W.mulVec (fun x => P x k)) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = _ := by rw [hmv, Matrix.mulVec_smul]
      have hq_eq := congr_fun hdu q
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hq_eq
      have hne : (w_eig q : ℂ) - ((s ⟨0, by omega⟩ ^ 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast sub_ne_zero.mpr hq
      exact (mul_eq_zero.mp (by linear_combination hq_eq)).resolve_left hne
    have hR'_u : R'.mulVec u = (c0 : ℂ) • u := by
      ext q
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      by_cases hq : w_eig q = s ⟨0, by omega⟩ ^ 2
      · rw [Finset.sum_eq_single q]
        · dsimp only [R', R, UW]; rw [hc0 q q hq hq]; simp
        · intro r _ hrq
          by_cases hr : w_eig r = s ⟨0, by omega⟩ ^ 2
          · dsimp only [R', R, UW]; rw [hc0 q r hq hr]; simp [Ne.symm hrq]
          · rw [hu_supp r hr, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [hu_supp q hq, mul_zero]
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hr : w_eig r = s ⟨0, by omega⟩ ^ 2
        · dsimp only [R', R, UW]; rw [hR'_zero_diff q r (fun h => hq (h.trans hr)), zero_mul]
        · rw [hu_supp r hr, mul_zero]
    have hu_norm : star u ⬝ᵥ u = 1 := by
      have hdot_u : star (UWᴴ.mulVec (fun x => P x k)) ⬝ᵥ UWᴴ.mulVec (fun x => P x k) =
          star (fun x => P x k) ⬝ᵥ (UW * UWᴴ).mulVec (fun x => P x k) := by
        calc star (UWᴴ.mulVec (fun x => P x k)) ⬝ᵥ UWᴴ.mulVec (fun x => P x k)
            = (star (fun x => P x k) ᵥ* UW) ⬝ᵥ UWᴴ.mulVec (fun x => P x k) := by
                rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
          _ = star (fun x => P x k) ⬝ᵥ UW.mulVec (UWᴴ.mulVec (fun x => P x k)) :=
                (Matrix.dotProduct_mulVec _ _ _).symm
          _ = star (fun x => P x k) ⬝ᵥ (UW * UWᴴ).mulVec (fun x => P x k) := by
                rw [Matrix.mulVec_mulVec]
      calc star u ⬝ᵥ u
          = star (fun x => P x k) ⬝ᵥ (UW * UWᴴ).mulVec (fun x => P x k) := hdot_u
        _ = star (fun x => P x k) ⬝ᵥ (fun x => P x k) := by rw [hUW2, Matrix.one_mulVec]
        _ = 1 := by
              have h1 := congr_fun (congr_fun hPP' k) k
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct] using h1
    have hquad_u : (star (fun x => P x k) ⬝ᵥ R.mulVec (fun x => P x k)).re = c0 := by
      obtain ⟨M, hM_eq⟩ : ∃ M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ, M = R' := ⟨_, rfl⟩
      have hR_eq : R = UW * M * UWᴴ := by
        rw [hM_eq]
        calc R = (UW * UWᴴ) * R * (UW * UWᴴ) := by rw [hUW2, Matrix.one_mul, Matrix.mul_one]
          _ = UW * R' * UWᴴ := by simp only [R', Matrix.mul_assoc]
      have h1 : star (fun x => P x k) ⬝ᵥ R.mulVec (fun x => P x k) = star u ⬝ᵥ M.mulVec u := by
        conv_lhs => rw [hR_eq]
        symm
        calc star (UWᴴ.mulVec (fun x => P x k)) ⬝ᵥ M.mulVec (UWᴴ.mulVec (fun x => P x k))
            = (star (fun x => P x k) ᵥ* UW) ⬝ᵥ (M * UWᴴ).mulVec (fun x => P x k) := by
                rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec]
          _ = star (fun x => P x k) ⬝ᵥ UW.mulVec ((M * UWᴴ).mulVec (fun x => P x k)) :=
                (Matrix.dotProduct_mulVec _ _ _).symm
          _ = star (fun x => P x k) ⬝ᵥ (UW * M * UWᴴ).mulVec (fun x => P x k) := by
                rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [h1, hM_eq, hR'_u, dotProduct_smul, smul_eq_mul, hu_norm, mul_one, Complex.ofReal_re]
    have hc0_eq : c0 = (Xt p00 p00).re - t := by
      have h1 : R' p00 p00 = (c0 : ℂ) := by
        dsimp only [R', R, UW]; simpa using hc0 p00 p00 hp00_w hp00_w
      have hUW_p00 : ∀ x : Fin m × Fin n, UW x p00 = if x = p00 then 1 else 0 := fun x => by
        rcases x with ⟨i, a⟩
        simp only [UW, pureStatePTUnitary, Matrix.of_apply, p00, show (0 : ℕ) < m by omega,
          ↓reduceIte, Prod.mk.injEq]
      have hR'_p00 : R' p00 p00 = R p00 p00 := by
        simp only [R', Matrix.mul_apply, Matrix.conjTranspose_apply]
        rw [Finset.sum_eq_single p00]
        · rw [Finset.sum_eq_single p00]
          · simp [hUW_p00]
          · intro a _ ha; simp [hUW_p00 a, ha]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b _ hb; simp [hUW_p00 b, hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : (c0 : ℂ) = Xt p00 p00 - (t : ℂ) := by
        rw [← h1, hR'_p00]; simp [R]
      simpa using congrArg Complex.re h2
    linarith
  have hx_ge_t : ∀ k : Fin m × Fin n, t ≤ xP k := by
    intro k
    by_cases hwk : wP k = s ⟨0, by omega⟩ ^ 2
    · rw [hx_max_eq k hwk]; exact ht_le_00
    · have hlt : wP k < wP k0 := lt_of_le_of_ne (hk0.symm ▸ hw_max k) (hk0.symm ▸ hwk)
      have hanti := hantimono P wP xP hP_mem hW_P hXt_P k0 k
      have hle : xP k0 ≤ xP k := by nlinarith
      rw [hx_max_eq k0 hk0] at hle
      linarith
  have hR_spec : R = P * Matrix.diagonal (fun k => ((xP k - t : ℝ) : ℂ)) * Pᴴ := by
    have h1 : (t : ℂ) • (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) =
        P * Matrix.diagonal (fun _ => (t : ℂ)) * Pᴴ := by
      have hd : Matrix.diagonal (fun _ : Fin m × Fin n => (t : ℂ)) = (t : ℂ) • 1 := by
        ext a b; by_cases h : a = b <;> simp [h]
      rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPP]
    change Xt - (t : ℂ) • 1 = _
    rw [hXt_P, h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext a b; by_cases h : a = b <;> simp [h]
  change R.PosSemidef
  rw [hR_spec]
  have hD_psd : (Matrix.diagonal (fun k => ((xP k - t : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro k; rw [Complex.le_def]; simp; linarith [hx_ge_t k]
  simpa [Matrix.mul_assoc] using hD_psd.mul_mul_conjTranspose_same P

/-- Helper: `partialTranspose (ketbra (stdBasis (i, a)))` is separable. -/
private lemma isSeparable_ketbra_stdBasis {m n : ℕ} (i : Fin m) (a : Fin n) :
    IsSeparable (ketbra (stdBasis (i, a))) := by
  refine ⟨1, fun _ => stdBasis i, fun _ => stdBasis a, ?_⟩
  ext ⟨r, c⟩ ⟨r', c'⟩
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ketbra, vecOuter,
    tensorVec, Matrix.of_apply, stdBasis, Prod.mk.injEq]
  by_cases hr : r = i <;> by_cases hc : c = a <;> by_cases hr' : r' = i <;> by_cases hc' : c' = a <;>
    simp [hr, hc, hr', hc']

private lemma partialTranspose_vecOuter_stdBasis {m n : ℕ} (r1 r2 : Fin m) (c1 c2 : Fin n) :
    partialTranspose (vecOuter (stdBasis (r1, c1)) (stdBasis (r2, c2))) =
    vecOuter (stdBasis (r1, c2)) (stdBasis (r2, c1)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [partialTranspose, vecOuter, Matrix.of_apply, stdBasis, Prod.mk.injEq]
  by_cases h1 : i = r1 <;> by_cases h2 : b = c1 <;> by_cases h3 : j = r2 <;> by_cases h4 : a = c2 <;>
    simp [h1, h2, h3, h4]

/-- **Step 3 (`H_act ∈ SEP`):** Given `R_act = UW * diag(R'_act) * UWᴴ` supported on the active
    block `{(i, a) | 0 < s i ∧ 0 < s a}` with real nonnegative diagonal entries `d_i, b_{ij}, a_{ij}`
    satisfying `b_{ij} ≤ a_{ij}` and `(partialTranspose R_act) *ᵥ (schmidtVec s) = 0` on active
    diagonal entries, `partialTranspose R_act` is separable (via the 4-point phase average). -/
private lemma step3_active_block_separable {m n : ℕ} (hmn : m ≤ n)
    {s : Fin m → ℝ} (hs0 : ∀ i, 0 ≤ s i)
    {R'_act : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hdiag : ∀ p q : Fin m × Fin n, R'_act p q =
      if p = q ∧ pureStatePTEigVal s p ≠ 0 then ((R'_act p p).re : ℂ) else 0)
    (hnn : ∀ p : Fin m × Fin n, 0 ≤ (R'_act p p).re)
    (hba : ∀ (i j : Fin m), i < j → 0 < s i → 0 < s j →
      (R'_act (i, ⟨j.1, lt_of_lt_of_le j.2 hmn⟩) (i, ⟨j.1, lt_of_lt_of_le j.2 hmn⟩)).re ≤
      (R'_act (j, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩) (j, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩)).re)
    (hker_diag : ∀ i : Fin m, 0 < s i →
      ((partialTranspose (pureStatePTUnitary m n * R'_act * (pureStatePTUnitary m n)ᴴ)).mulVec
        (schmidtVec s)) (i, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩) = 0) :
    IsSeparable (partialTranspose (pureStatePTUnitary m n * R'_act * (pureStatePTUnitary m n)ᴴ)) ∧
    (∀ i : Fin m, 0 < s i →
      (R'_act (i, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩) (i, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩)).re =
      (∑ j ∈ (Finset.univ.filter (fun j : Fin m => 0 < s j)).filter (fun j => i < j),
        ((R'_act (j, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩) (j, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩)).re -
         (R'_act (i, ⟨j.1, lt_of_lt_of_le j.2 hmn⟩) (i, ⟨j.1, lt_of_lt_of_le j.2 hmn⟩)).re) / 2 *
        (s j / s i)) +
      (∑ j ∈ (Finset.univ.filter (fun j : Fin m => 0 < s j)).filter (fun j => j < i),
        ((R'_act (i, ⟨j.1, lt_of_lt_of_le j.2 hmn⟩) (i, ⟨j.1, lt_of_lt_of_le j.2 hmn⟩)).re -
         (R'_act (j, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩) (j, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩)).re) / 2 *
        (s j / s i))) := by
  let UW := pureStatePTUnitary m n
  let R_act := UW * R'_act * UWᴴ
  let H_act := partialTranspose R_act
  let d : Fin m → ℝ := fun i => (R'_act (i, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩) (i, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩)).re
  let b : Fin m → Fin m → ℝ := fun i j =>
    (R'_act (i, ⟨j.1, lt_of_lt_of_le j.2 hmn⟩) (i, ⟨j.1, lt_of_lt_of_le j.2 hmn⟩)).re
  let a : Fin m → Fin m → ℝ := fun i j =>
    (R'_act (j, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩) (j, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩)).re
  let c : Fin m → Fin m → ℝ := fun i j => (a i j - b i j) / 2
  have hact_iff : ∀ (i : Fin m) (e : Fin n),
      pureStatePTEigVal s (i, e) ≠ 0 ↔ ∃ he : e.1 < m, 0 < s i ∧ 0 < s ⟨e.1, he⟩ := by
    intro i e
    constructor
    · intro hne
      have he : e.1 < m := by by_contra h; simp [pureStatePTEigVal, h] at hne
      refine ⟨he, ?_, ?_⟩
      · by_contra hle; have h0 : s i = 0 := le_antisymm (not_lt.mp hle) (hs0 i)
        simp [pureStatePTEigVal, he, h0] at hne
      · by_contra hle; have h0 : s ⟨e.1, he⟩ = 0 := le_antisymm (not_lt.mp hle) (hs0 _)
        by_cases h : i.1 = e.1
        · have : s i = 0 := by convert h0 using 1; exact congrArg s (Fin.ext h)
          simp [pureStatePTEigVal, he, h, this] at hne
        · simp [pureStatePTEigVal, he, h, h0] at hne
    · rintro ⟨he, hsi, hse⟩
      simp only [pureStatePTEigVal, he, ↓reduceDIte]
      split_ifs with h1 h2
      · exact (sq_pos_of_pos hsi).ne'
      · exact (mul_pos hsi hse).ne'
      · exact neg_ne_zero.mpr (mul_pos hsi hse).ne'
  -- Expand `R_act` as sum of rank-1 terms over `w_eig p ≠ 0`
  have hR_act_sum : R_act =
      ∑ p : Fin m × Fin n, if pureStatePTEigVal s p ≠ 0 then
        ((R'_act p p).re : ℂ) • ketbra (fun x => UW x p) else 0 := by
    ext x y
    simp only [R_act, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, ketbra, vecOuter, Matrix.of_apply]
    have hinner : ∀ q : Fin m × Fin n, (∑ r : Fin m × Fin n, UW x r * R'_act r q) * star (UW y q) =
        if pureStatePTEigVal s q ≠ 0 then ((R'_act q q).re : ℂ) * (UW x q * star (UW y q)) else 0 := by
      intro q
      rw [Finset.sum_eq_single q]
      · by_cases h : pureStatePTEigVal s q ≠ 0
        · rw [hdiag q q]; simp [h]; ring
        · rw [hdiag q q]; simp [h]
      · intro r _ hrq; rw [hdiag r q]; simp [hrq]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    refine Finset.sum_congr rfl fun q _ => by split_ifs <;> simp
  -- Pair expansion for `i < j`: `(b_ij |+⟩⟨+| + a_ij |-⟩⟨-|)^Γ`
  have hpair_pt : ∀ (i j : Fin m), i < j →
      let ii : Fin m × Fin n := (i, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩)
      let jj : Fin m × Fin n := (j, ⟨j.1, lt_of_lt_of_le j.2 hmn⟩)
      let ij : Fin m × Fin n := (i, ⟨j.1, lt_of_lt_of_le j.2 hmn⟩)
      let ji : Fin m × Fin n := (j, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩)
      partialTranspose ((b i j : ℂ) • ketbra (fun x => UW x ij) +
        (a i j : ℂ) • ketbra (fun x => UW x ji)) =
      ((b i j + c i j : ℝ) : ℂ) • (ketbra (stdBasis ij) + ketbra (stdBasis ji)) -
      (c i j : ℂ) • (vecOuter (stdBasis ii) (stdBasis jj) + vecOuter (stdBasis jj) (stdBasis ii)) := by
    intro i j hij ii jj ij ji
    have hlt_ij : i.1 < j.1 := hij
    have h2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    have hstar_r : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r => by simp [Complex.star_def]
    have hvec_ij : ∀ x, UW x ij =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * (stdBasis ij x + stdBasis ji x) := by
      rintro ⟨r, e⟩
      simp only [UW, pureStatePTUnitary, Matrix.of_apply, ij, ji, j.2, show i.1 ≠ j.1 by omega,
        hlt_ij, ↓reduceDIte, ↓reduceIte, stdBasis, Prod.mk.injEq]
      by_cases h1 : r = i ∧ e = ⟨j.1, lt_of_lt_of_le j.2 hmn⟩
      · rcases h1 with ⟨hr, he⟩; subst r; subst e
        have hne : ¬(i = j ∧ (⟨j.1, lt_of_lt_of_le j.2 hmn⟩ : Fin n) = ⟨i.1, lt_of_lt_of_le i.2 hmn⟩) :=
          fun ⟨h, _⟩ => (ne_of_lt hij) h
        have hne' : ¬(i = j ∧ j.1 = i.1) := fun ⟨h, _⟩ => (ne_of_lt hij) h
        simp [hne, hne']
      · by_cases h2' : r = j ∧ e = ⟨i.1, lt_of_lt_of_le i.2 hmn⟩
        · rcases h2' with ⟨hr, he⟩; subst r; subst e
          have hne : ¬(j = i ∧ (⟨i.1, lt_of_lt_of_le i.2 hmn⟩ : Fin n) = ⟨j.1, lt_of_lt_of_le j.2 hmn⟩) :=
            fun ⟨h, _⟩ => (ne_of_lt hij) h.symm
          have hne' : ¬(j = i ∧ i.1 = j.1) := fun ⟨h, _⟩ => (ne_of_lt hij) h.symm
          simp [hne, hne']
        · have hne1 : ¬(r = i ∧ e = ⟨j.1, lt_of_lt_of_le j.2 hmn⟩) := h1
          have hne2 : ¬(r.1 = j.1 ∧ e.1 = i.1) := fun ⟨h3, h4⟩ => h2' ⟨Fin.ext h3, Fin.ext h4⟩
          simp [h1, h2', hne1, hne2]
    have hvec_ji : ∀ x, UW x ji =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * (stdBasis ji x - stdBasis ij x) := by
      rintro ⟨r, e⟩
      have hnot_lt : ¬(j.1 < i.1) := by omega
      simp only [UW, pureStatePTUnitary, Matrix.of_apply, ij, ji, i.2, show j.1 ≠ i.1 by omega,
        hnot_lt, ↓reduceDIte, ↓reduceIte, stdBasis, Prod.mk.injEq]
      by_cases h1 : r = j ∧ e = ⟨i.1, lt_of_lt_of_le i.2 hmn⟩
      · rcases h1 with ⟨hr, he⟩; subst r; subst e
        have hne : ¬(j = i ∧ (⟨i.1, lt_of_lt_of_le i.2 hmn⟩ : Fin n) = ⟨j.1, lt_of_lt_of_le j.2 hmn⟩) :=
          fun ⟨h, _⟩ => (ne_of_lt hij) h.symm
        have hne' : ¬(j = i ∧ i.1 = j.1) := fun ⟨h, _⟩ => (ne_of_lt hij) h.symm
        simp [hne, hne']
      · by_cases h2' : r = i ∧ e = ⟨j.1, lt_of_lt_of_le j.2 hmn⟩
        · rcases h2' with ⟨hr, he⟩; subst r; subst e
          have hne' : ¬(i = j ∧ j.1 = i.1) := fun ⟨h, _⟩ => (ne_of_lt hij) h
          simp [h1, hne']
        · have hne1 : ¬(r.1 = i.1 ∧ e.1 = j.1) := fun ⟨h3, h4⟩ => h2' ⟨Fin.ext h3, Fin.ext h4⟩
          simp [h1, h2', hne1]
    have hmat : (b i j : ℂ) • ketbra (fun x => UW x ij) + (a i j : ℂ) • ketbra (fun x => UW x ji) =
        ((b i j + c i j : ℝ) : ℂ) • (ketbra (stdBasis ij) + ketbra (stdBasis ji)) -
        (c i j : ℂ) • (vecOuter (stdBasis ij) (stdBasis ji) + vecOuter (stdBasis ji) (stdBasis ij)) := by
      ext x y
      simp only [ketbra, vecOuter, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hvec_ij, hvec_ji,
        star_mul, star_add, star_sub, hstar_r, c]
      have h2' : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
        simpa using h2
      push_cast at h2' ⊢
      linear_combination
        ((b i j : ℂ) * (stdBasis ij x + stdBasis ji x) * (star (stdBasis ij y) + star (stdBasis ji y)) +
         (a i j : ℂ) * (stdBasis ji x - stdBasis ij x) * (star (stdBasis ji y) - star (stdBasis ij y))) * h2'
    rw [hmat, partialTranspose_sub, partialTranspose_smul, partialTranspose_smul,
      partialTranspose_add, partialTranspose_add]
    have hpt1 : partialTranspose (ketbra (stdBasis ij)) = ketbra (stdBasis ij) :=
      partialTranspose_vecOuter_stdBasis i i ⟨j.1, lt_of_lt_of_le j.2 hmn⟩ ⟨j.1, lt_of_lt_of_le j.2 hmn⟩
    have hpt2 : partialTranspose (ketbra (stdBasis ji)) = ketbra (stdBasis ji) :=
      partialTranspose_vecOuter_stdBasis j j ⟨i.1, lt_of_lt_of_le i.2 hmn⟩ ⟨i.1, lt_of_lt_of_le i.2 hmn⟩
    have hpt3 : partialTranspose (vecOuter (stdBasis ij) (stdBasis ji)) =
        vecOuter (stdBasis ii) (stdBasis jj) :=
      partialTranspose_vecOuter_stdBasis i j ⟨j.1, lt_of_lt_of_le j.2 hmn⟩ ⟨i.1, lt_of_lt_of_le i.2 hmn⟩
    have hpt4 : partialTranspose (vecOuter (stdBasis ji) (stdBasis ij)) =
        vecOuter (stdBasis jj) (stdBasis ii) :=
      partialTranspose_vecOuter_stdBasis j i ⟨i.1, lt_of_lt_of_le i.2 hmn⟩ ⟨j.1, lt_of_lt_of_le j.2 hmn⟩
    rw [hpt1, hpt2, hpt3, hpt4]
  -- Group `H_act` into diagonal terms `i` (`0 < s i`) and pair terms `i < j` (`0 < s i, 0 < s j`)
  let activeI : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => 0 < s i)
  let activePairs : Finset (Fin m × Fin m) :=
    (activeI ×ˢ activeI).filter (fun p => p.1 < p.2)
  have hH_act_eq : H_act =
      (∑ i ∈ activeI, (d i : ℂ) • ketbra (stdBasis (i, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩))) +
      ∑ p ∈ activePairs,
        (((b p.1 p.2 + c p.1 p.2 : ℝ) : ℂ) •
          (ketbra (stdBasis (p.1, ⟨p.2.1, lt_of_lt_of_le p.2.2 hmn⟩)) +
           ketbra (stdBasis (p.2, ⟨p.1.1, lt_of_lt_of_le p.1.2 hmn⟩))) -
         (c p.1 p.2 : ℂ) •
          (vecOuter (stdBasis (p.1, ⟨p.1.1, lt_of_lt_of_le p.1.2 hmn⟩))
            (stdBasis (p.2, ⟨p.2.1, lt_of_lt_of_le p.2.2 hmn⟩)) +
           vecOuter (stdBasis (p.2, ⟨p.2.1, lt_of_lt_of_le p.2.2 hmn⟩))
            (stdBasis (p.1, ⟨p.1.1, lt_of_lt_of_le p.1.2 hmn⟩)))) := by
    have hdiag_col : ∀ i : Fin m,
        partialTranspose (ketbra (fun x => UW x (i, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩))) =
        ketbra (stdBasis (i, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩)) := by
      intro i
      have hvec : (fun x => UW x (i, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩)) =
          stdBasis (i, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩) := by
        ext ⟨r, e⟩
        simp only [UW, pureStatePTUnitary, Matrix.of_apply, i.2, ↓reduceDIte, ↓reduceIte, stdBasis,
          Prod.mk.injEq]
      rw [hvec]
      exact partialTranspose_vecOuter_stdBasis i i ⟨i.1, lt_of_lt_of_le i.2 hmn⟩ ⟨i.1, lt_of_lt_of_le i.2 hmn⟩
    -- Rewrite `H_act = partialTranspose R_act` using `hR_act_sum`
    have hH_sum : H_act = ∑ i : Fin m, ∑ e : Fin n,
        if pureStatePTEigVal s (i, e) ≠ 0 then
          ((R'_act (i, e) (i, e)).re : ℂ) • partialTranspose (ketbra (fun x => UW x (i, e)))
        else 0 := by
      simp only [H_act, hR_act_sum, partialTranspose_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => ?_
      split_ifs
      · rw [partialTranspose_smul]
      · ext ⟨r1, c1⟩ ⟨r2, c2⟩; simp [partialTranspose]
    -- Restrict the inner `e : Fin n` sum to `j : Fin m` (via `j ↦ ⟨j.1, _⟩`)
    have hH_mm : H_act = ∑ i ∈ activeI, ∑ j ∈ activeI,
        ((R'_act (i, ⟨j.1, lt_of_lt_of_le j.2 hmn⟩) (i, ⟨j.1, lt_of_lt_of_le j.2 hmn⟩)).re : ℂ) •
          partialTranspose (ketbra (fun x => UW x (i, ⟨j.1, lt_of_lt_of_le j.2 hmn⟩))) := by
      rw [hH_sum]
      rw [← Finset.sum_subset (Finset.filter_subset (fun i : Fin m => 0 < s i) Finset.univ)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hsi : 0 < s i := (Finset.mem_filter.mp hi).2
        rw [← Finset.sum_subset (Finset.filter_subset (fun e : Fin n => pureStatePTEigVal s (i, e) ≠ 0) Finset.univ)]
        · symm
          refine Finset.sum_nbij (fun j : Fin m => (⟨j.1, lt_of_lt_of_le j.2 hmn⟩ : Fin n))
            (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (hact_iff i ⟨j.1, lt_of_lt_of_le j.2 hmn⟩).mpr ⟨j.2, hsi, (Finset.mem_filter.mp hj).2⟩⟩)
            (fun j1 _ j2 _ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
            (fun e he => by
              rcases (hact_iff i e).mp (Finset.mem_filter.mp he).2 with ⟨he', _, hse⟩
              exact ⟨⟨e.1, he'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hse⟩, Fin.ext rfl⟩)
            (fun j hj => by
              have hne : pureStatePTEigVal s (i, ⟨j.1, lt_of_lt_of_le j.2 hmn⟩) ≠ 0 :=
                (hact_iff i ⟨j.1, lt_of_lt_of_le j.2 hmn⟩).mpr ⟨j.2, hsi, (Finset.mem_filter.mp hj).2⟩
              simp [hne])
        · intro e _ he
          have h0 : ¬(pureStatePTEigVal s (i, e) ≠ 0) := by simpa using he
          simp [h0]
      · intro i _ hi
        have hsi0 : ¬(0 < s i) := by simpa [activeI] using hi
        refine Finset.sum_eq_zero fun e _ => ?_
        have : ¬(pureStatePTEigVal s (i, e) ≠ 0) := fun h => hsi0 ((hact_iff i e).mp h).2.1
        simp [this]
    -- Split `activeI ×ˢ activeI` into `i = j`, `i < j`, and `j < i`
    rw [hH_mm]
    have hsplit : ∀ (F : Fin m → Fin m → Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ),
        (∑ i ∈ activeI, ∑ j ∈ activeI, F i j) =
        (∑ i ∈ activeI, F i i) + ∑ p ∈ activePairs, (F p.1 p.2 + F p.2 p.1) := by
      intro F
      rw [← Finset.sum_product']
      have hpart : activeI ×ˢ activeI =
          ((activeI ×ˢ activeI).filter (fun p => p.1 = p.2)) ∪
          (activePairs ∪ ((activeI ×ˢ activeI).filter (fun p => p.2 < p.1))) := by
        ext ⟨i, j⟩
        simp only [Finset.mem_union, Finset.mem_filter, activePairs]
        constructor
        · intro h
          rcases lt_trichotomy i j with hlt | heq | hgt
          · exact Or.inr (Or.inl ⟨h, hlt⟩)
          · exact Or.inl ⟨h, heq⟩
          · exact Or.inr (Or.inr ⟨h, hgt⟩)
        · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hdisj1 : Disjoint ((activeI ×ˢ activeI).filter (fun p => p.1 = p.2))
          (activePairs ∪ ((activeI ×ˢ activeI).filter (fun p => p.2 < p.1))) := by
        rw [Finset.disjoint_left]; intro ⟨i, j⟩ h1 h2
        simp only [Finset.mem_filter, Finset.mem_union, activePairs] at h1 h2
        rcases h2 with ⟨_, hlt⟩ | ⟨_, hgt⟩ <;> exact ne_of_lt (by omega) h1.2
      have hdisj2 : Disjoint activePairs ((activeI ×ˢ activeI).filter (fun p => p.2 < p.1)) := by
        rw [Finset.disjoint_left]; intro ⟨i, j⟩ h1 h2
        simp only [Finset.mem_filter, activePairs] at h1 h2; exact lt_asymm h1.2 h2.2
      rw [hpart, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
      congr 1
      · refine Finset.sum_nbij (fun p : Fin m × Fin m => p.1)
          (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
          (fun p1 hp1 p2 hp2 h => Prod.ext h ((Finset.mem_filter.mp hp1).2.symm.trans (h.trans (Finset.mem_filter.mp hp2).2)))
          (fun i hi => ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hi⟩, rfl⟩, rfl⟩)
          (fun p hp => by rw [(Finset.mem_filter.mp hp).2])
      · rw [Finset.sum_add_distrib]; congr 1
        refine Finset.sum_nbij (fun p : Fin m × Fin m => (p.2, p.1))
          (fun p hp => by
            simp only [activePairs, Finset.mem_filter, Finset.mem_product] at hp ⊢
            exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩)
          (fun p1 _ p2 _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
          (fun p hp => by
            dsimp only [activePairs] at hp
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
            exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩)
          (fun _ _ => rfl)
    rw [hsplit]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => by rw [hdiag_col i]
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      rw [← partialTranspose_smul, ← partialTranspose_smul, ← partialTranspose_add]
      exact hpair_pt p.1 p.2 hlt
  -- From `(H_act *ᵥ v) (i, i) = 0`, extract `d i = ∑_{j ∈ activeI, j ≠ i} c_{min,max} * (s j / s i)`
  have hd_eq : ∀ i ∈ activeI,
      d i = (∑ j ∈ activeI.filter (fun j => i < j), c i j * (s j / s i)) +
            (∑ j ∈ activeI.filter (fun j => j < i), c j i * (s j / s i)) := by
    intro i hi
    have hsi : 0 < s i := (Finset.mem_filter.mp hi).2
    have h0 := hker_diag i hsi
    change (H_act.mulVec (schmidtVec s)) (i, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩) = 0 at h0
    let ii : Fin m × Fin n := (i, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩)
    -- Compute `(H_act *ᵥ schmidtVec s) ii` directly from `hH_act_eq`!
    have hmv : (H_act.mulVec (schmidtVec s)) ii =
        (d i : ℂ) * (s i : ℂ) -
        (∑ j ∈ activeI.filter (fun j => i < j), (c i j : ℂ) * (s j : ℂ)) -
        (∑ j ∈ activeI.filter (fun j => j < i), (c j i : ℂ) * (s j : ℂ)) := by
      -- Evaluate `mulVec` on each term of `hH_act_eq`
      have hvec_std : ∀ (r1 r2 : Fin m) (e1 e2 : Fin n),
          ((vecOuter (stdBasis (r1, e1)) (stdBasis (r2, e2))).mulVec (schmidtVec s)) ii =
          if r1 = i ∧ e1 = ⟨i.1, lt_of_lt_of_le i.2 hmn⟩ ∧ r2.1 = e2.1 then (s r2 : ℂ) else 0 := by
        intro r1 r2 e1 e2
        simp only [Matrix.mulVec, dotProduct, vecOuter, Matrix.of_apply, stdBasis, schmidtVec, ii]
        rw [Finset.sum_eq_single (r2, e2)]
        · simp only [↓reduceIte, star_one, mul_one, Prod.mk.injEq]
          by_cases h1 : i = r1 ∧ (⟨i.1, lt_of_lt_of_le i.2 hmn⟩ : Fin n) = e1
          · rcases h1 with ⟨rfl, rfl⟩
            by_cases h2 : r2.1 = e2.1 <;> simp [h2]
          · have h1' : ¬(r1 = i ∧ e1 = ⟨i.1, lt_of_lt_of_le i.2 hmn⟩ ∧ r2.1 = e2.1) :=
              fun ⟨ha, hb, _⟩ => h1 ⟨ha.symm, hb.symm⟩
            simp [h1, h1']
        · intro q _ hq; simp [hq]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hsum_mv : ∀ {ι : Type} (S : Finset ι)
          (f : ι → Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) (w : Fin m × Fin n → ℂ),
          (∑ r ∈ S, f r).mulVec w = ∑ r ∈ S, (f r).mulVec w := by
        intro ι S f w; ext x
        simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
        exact Finset.sum_comm
      let toN : Fin m → Fin n := fun k => ⟨k.1, lt_of_lt_of_le k.2 hmn⟩
      rw [hH_act_eq, Matrix.add_mulVec, Pi.add_apply]
      have hterm1 : ((∑ r ∈ activeI, (d r : ℂ) • ketbra (stdBasis (r, toN r))).mulVec
          (schmidtVec s)) ii = (d i : ℂ) * (s i : ℂ) := by
        rw [hsum_mv activeI (fun r => (d r : ℂ) • ketbra (stdBasis (r, toN r))) (schmidtVec s),
          Finset.sum_apply, Finset.sum_eq_single i]
        · rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ketbra, hvec_std]; simp [toN]
        · intro r _ hri; rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ketbra, hvec_std]; simp [hri]
        · intro h; exact absurd hi h
      have hterm2 : ((∑ p ∈ activePairs,
          (((b p.1 p.2 + c p.1 p.2 : ℝ) : ℂ) •
            (ketbra (stdBasis (p.1, toN p.2)) + ketbra (stdBasis (p.2, toN p.1))) -
           (c p.1 p.2 : ℂ) •
            (vecOuter (stdBasis (p.1, toN p.1)) (stdBasis (p.2, toN p.2)) +
             vecOuter (stdBasis (p.2, toN p.2)) (stdBasis (p.1, toN p.1))))).mulVec (schmidtVec s)) ii =
          -(∑ j ∈ activeI.filter (fun j => i < j), (c i j : ℂ) * (s j : ℂ)) -
           (∑ j ∈ activeI.filter (fun j => j < i), (c j i : ℂ) * (s j : ℂ)) := by
        rw [hsum_mv activePairs _ (schmidtVec s), Finset.sum_apply]
        have heach : ∀ p ∈ activePairs,
            ((((b p.1 p.2 + c p.1 p.2 : ℝ) : ℂ) •
              (ketbra (stdBasis (p.1, toN p.2)) + ketbra (stdBasis (p.2, toN p.1))) -
             (c p.1 p.2 : ℂ) •
              (vecOuter (stdBasis (p.1, toN p.1)) (stdBasis (p.2, toN p.2)) +
               vecOuter (stdBasis (p.2, toN p.2)) (stdBasis (p.1, toN p.1)))).mulVec (schmidtVec s)) ii =
            (if p.1 = i then -((c p.1 p.2 : ℂ) * (s p.2 : ℂ)) else 0) +
            (if p.2 = i then -((c p.1 p.2 : ℂ) * (s p.1 : ℂ)) else 0) := by
          intro p hp
          have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
          have hne1 : p.1.1 ≠ p.2.1 := ne_of_lt hlt
          simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, Pi.sub_apply,
            Pi.smul_apply, Pi.add_apply, smul_eq_mul, ketbra, hvec_std, toN, hne1, hne1.symm,
            and_false, ↓reduceIte, add_zero, mul_zero, zero_sub]
          by_cases h1 : p.1 = i
          · subst h1
            have h2 : p.2 ≠ p.1 := ne_of_gt hlt
            simp [h2]
          · by_cases h2 : p.2 = i
            · subst h2; simp [h1]
            · simp [h1, h2]
        rw [Finset.sum_congr rfl heach, Finset.sum_add_distrib]
        have hsum1 : ∑ p ∈ activePairs, (if p.1 = i then -((c p.1 p.2 : ℂ) * (s p.2 : ℂ)) else 0) =
            -(∑ j ∈ activeI.filter (fun j => i < j), (c i j : ℂ) * (s j : ℂ)) := by
          rw [← Finset.sum_filter, ← Finset.sum_neg_distrib]
          refine Finset.sum_nbij (fun p : Fin m × Fin m => p.2)
            (fun p hp => by
              simp only [Finset.mem_filter, Finset.mem_product, activePairs] at hp ⊢
              exact ⟨hp.1.1.2, hp.2 ▸ hp.1.2⟩)
            (fun p1 hp1 p2 hp2 h => Prod.ext ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm) h)
            (fun j hj => by
              simp only [Finset.mem_coe, Finset.mem_filter] at hj
              exact ⟨(i, j), Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj.1⟩, hj.2⟩, rfl⟩, rfl⟩)
            (fun p hp => by rw [(Finset.mem_filter.mp hp).2])
        have hsum2 : ∑ p ∈ activePairs, (if p.2 = i then -((c p.1 p.2 : ℂ) * (s p.1 : ℂ)) else 0) =
            -(∑ j ∈ activeI.filter (fun j => j < i), (c j i : ℂ) * (s j : ℂ)) := by
          rw [← Finset.sum_filter, ← Finset.sum_neg_distrib]
          refine Finset.sum_nbij (fun p : Fin m × Fin m => p.1)
            (fun p hp => by
              simp only [Finset.mem_filter, Finset.mem_product, activePairs] at hp ⊢
              exact ⟨hp.1.1.1, hp.2 ▸ hp.1.2⟩)
            (fun p1 hp1 p2 hp2 h => Prod.ext h ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm))
            (fun j hj => by
              simp only [Finset.mem_coe, Finset.mem_filter] at hj
              exact ⟨(j, i), Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj.1, hi⟩, hj.2⟩, rfl⟩, rfl⟩)
            (fun p hp => by rw [(Finset.mem_filter.mp hp).2])
        rw [hsum1, hsum2]; ring
      rw [hterm1, hterm2]; ring
    rw [hmv] at h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.re_sum, Complex.zero_re] at hre
    have hmul : d i * s i =
        (∑ j ∈ activeI.filter (fun j => i < j), c i j * s j) +
        (∑ j ∈ activeI.filter (fun j => j < i), c j i * s j) := by linarith
    have hdiv := congrArg (fun x => x / s i) hmul
    rw [mul_div_cancel_right₀ _ hsi.ne', add_div, Finset.sum_div, Finset.sum_div] at hdiv
    rw [hdiv]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => by ring
    · refine Finset.sum_congr rfl fun j _ => by ring
  -- Substitute `hd_eq` into `hH_act_eq` and apply `four_point_phase_avg_sep` to every pair `p ∈ activePairs`!
  have hdiag_redist : (∑ i ∈ activeI, (d i : ℂ) • ketbra (stdBasis (i, (⟨i.1, lt_of_lt_of_le i.2 hmn⟩ : Fin n)))) =
      ∑ p ∈ activePairs,
        (((c p.1 p.2 * (s p.2 / s p.1) : ℝ) : ℂ) • ketbra (stdBasis (p.1, (⟨p.1.1, lt_of_lt_of_le p.1.2 hmn⟩ : Fin n))) +
         ((c p.1 p.2 * (s p.1 / s p.2) : ℝ) : ℂ) • ketbra (stdBasis (p.2, (⟨p.2.1, lt_of_lt_of_le p.2.2 hmn⟩ : Fin n)))) := by
    have h1 : (∑ i ∈ activeI, (d i : ℂ) • ketbra (stdBasis (i, (⟨i.1, lt_of_lt_of_le i.2 hmn⟩ : Fin n)))) =
        (∑ i ∈ activeI, ∑ j ∈ activeI.filter (fun j => i < j),
          ((c i j * (s j / s i) : ℝ) : ℂ) • ketbra (stdBasis (i, (⟨i.1, lt_of_lt_of_le i.2 hmn⟩ : Fin n)))) +
        (∑ i ∈ activeI, ∑ j ∈ activeI.filter (fun j => j < i),
          ((c j i * (s j / s i) : ℝ) : ℂ) • ketbra (stdBasis (i, (⟨i.1, lt_of_lt_of_le i.2 hmn⟩ : Fin n)))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hd_eq i hi, Complex.ofReal_add, add_smul, Complex.ofReal_sum, Complex.ofReal_sum,
        Finset.sum_smul, Finset.sum_smul]
    rw [h1, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_sigma']
      refine Finset.sum_nbij (fun x : Σ _ : Fin m, Fin m => (x.1, x.2))
        (fun x hx => by
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, activePairs] at hx ⊢
          exact ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩)
        (fun x1 _ x2 _ h => Sigma.ext (Prod.mk.inj h).1 (heq_of_eq (Prod.mk.inj h).2))
        (fun p hp => by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, activePairs] at hp
          exact ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ⟨hp.1.1, Finset.mem_filter.mpr ⟨hp.1.2, hp.2⟩⟩, rfl⟩)
        (fun _ _ => rfl)
    · rw [Finset.sum_sigma']
      refine Finset.sum_nbij (fun x : Σ _ : Fin m, Fin m => (x.2, x.1))
        (fun x hx => by
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, activePairs] at hx ⊢
          exact ⟨⟨hx.2.1, hx.1⟩, hx.2.2⟩)
        (fun x1 _ x2 _ h => Sigma.ext (Prod.mk.inj h).2 (heq_of_eq (Prod.mk.inj h).1))
        (fun p hp => by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, activePairs] at hp
          exact ⟨⟨p.2, p.1⟩, Finset.mem_sigma.mpr ⟨hp.1.2, Finset.mem_filter.mpr ⟨hp.1.1, hp.2⟩⟩, rfl⟩)
        (fun _ _ => rfl)
  refine ⟨?_, fun i hsi => hd_eq i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsi⟩)⟩
  change IsSeparable H_act
  rw [hH_act_eq, hdiag_redist, ← Finset.sum_add_distrib]
  refine isSeparable_sum activePairs _ fun p hp => ?_
  simp only [Finset.mem_filter, Finset.mem_product, activePairs, activeI] at hp
  rcases hp with ⟨⟨⟨_, hsp1⟩, ⟨_, hsp2⟩⟩, hlt⟩
  let i := p.1; let j := p.2
  let ii : Fin m × Fin n := (i, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩)
  let jj : Fin m × Fin n := (j, ⟨j.1, lt_of_lt_of_le j.2 hmn⟩)
  let ij : Fin m × Fin n := (i, ⟨j.1, lt_of_lt_of_le j.2 hmn⟩)
  let ji : Fin m × Fin n := (j, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩)
  have hc_nn : 0 ≤ c i j := by dsimp [c]; linarith [hba i j hlt hsp1 hsp2]
  have hb_nn : 0 ≤ b i j := hnn ij
  have h4 := four_point_phase_avg_sep hmn (ne_of_lt hlt) hc_nn hsp1 hsp2
  have hrew :
      (((c i j * (s j / s i) : ℝ) : ℂ) • ketbra (stdBasis ii) +
       ((c i j * (s i / s j) : ℝ) : ℂ) • ketbra (stdBasis jj)) +
      (((b i j + c i j : ℝ) : ℂ) • (ketbra (stdBasis ij) + ketbra (stdBasis ji)) -
       (c i j : ℂ) • (vecOuter (stdBasis ii) (stdBasis jj) + vecOuter (stdBasis jj) (stdBasis ii))) =
      (((c i j * (s j / s i) : ℝ) : ℂ) • ketbra (stdBasis ii) +
       ((c i j * (s i / s j) : ℝ) : ℂ) • ketbra (stdBasis jj) -
       (c i j : ℂ) • vecOuter (stdBasis ii) (stdBasis jj) -
       (c i j : ℂ) • vecOuter (stdBasis jj) (stdBasis ii) +
       (c i j : ℂ) • ketbra (stdBasis ij) +
       (c i j : ℂ) • ketbra (stdBasis ji)) +
      (b i j • ketbra (stdBasis ij) + b i j • ketbra (stdBasis ji)) := by
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    push_cast; ring
  rw [hrew]
  exact isSeparable_add h4 (isSeparable_add
    (isSeparable_smul_real hb_nn (isSeparable_ketbra_stdBasis i ⟨j.1, lt_of_lt_of_le j.2 hmn⟩))
    (isSeparable_smul_real hb_nn (isSeparable_ketbra_stdBasis j ⟨i.1, lt_of_lt_of_le i.2 hmn⟩)))
/-- **Step 4 (`H_ker ∈ SEP`):** The kernel block `R_ker = UW * R'_ker * UWᴴ` has separable partial
    transpose in all three regimes: `∃ i, s i = 0` (scalar on `ker W`), `m = n` with `∀ i, 0 < s i`
    (`ker W = ∅`), and `m < n` with `∀ i, 0 < s i` (Corollary 1 via the AM-GM ratio bound). -/
private lemma step4_kernel_block_separable {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    {s : Fin m → ℝ} (hs0 : ∀ i, 0 ≤ s i) (hs0_pos : 0 < s ⟨0, by omega⟩)
    {R R'_ker : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hR_psd : R.PosSemidef)
    (hRW : R * partialTranspose (ketbra (schmidtVec s)) = partialTranspose (ketbra (schmidtVec s)) * R)
    (hcomm_R : ∀ V : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ,
      V ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ →
      V * partialTranspose (ketbra (schmidtVec s)) = partialTranspose (ketbra (schmidtVec s)) * V →
      (partialTranspose (V * R * Vᴴ)).mulVec (schmidtVec s) = 0)
    (hR'_ker_def : ∀ p q : Fin m × Fin n, R'_ker p q =
      if pureStatePTEigVal s p = 0 ∧ pureStatePTEigVal s q = 0 then
        ((pureStatePTUnitary m n)ᴴ * R * pureStatePTUnitary m n) p q
      else 0)
    (hanti_ker : ∀ (d_k : ℝ),
      (∃ (k : {p : Fin m × Fin n // pureStatePTEigVal s p = 0}),
        d_k = (Matrix.IsHermitian.eigenvalues (A := Matrix.of fun (a b : {p : Fin m × Fin n // pureStatePTEigVal s p = 0}) =>
          ((pureStatePTUnitary m n)ᴴ * R * pureStatePTUnitary m n) a.1 b.1)
          (by
            ext a b
            simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
            have h := congr_fun (congr_fun (isHermitian_conj_unitary' hR_psd.isHermitian (pureStatePTUnitary m n)ᴴ).eq a.1) b.1
            simpa [Matrix.conjTranspose_apply, Matrix.conjTranspose_conjTranspose] using h) k)) →
      (∀ i : Fin m, 0 < s i →
        (((pureStatePTUnitary m n)ᴴ * R * pureStatePTUnitary m n)
          (i, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩) (i, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩)).re ≤ d_k) ∧
      (∀ (i j : Fin m), i < j → 0 < s i → 0 < s j →
        (((pureStatePTUnitary m n)ᴴ * R * pureStatePTUnitary m n)
          (i, ⟨j.1, lt_of_lt_of_le j.2 hmn⟩) (i, ⟨j.1, lt_of_lt_of_le j.2 hmn⟩)).re ≤ d_k ∧
        d_k ≤ (((pureStatePTUnitary m n)ᴴ * R * pureStatePTUnitary m n)
          (j, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩) (j, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩)).re))
    (hd_eq : ∀ i : Fin m, 0 < s i →
      (((pureStatePTUnitary m n)ᴴ * R * pureStatePTUnitary m n)
        (i, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩) (i, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩)).re =
      (∑ j ∈ (Finset.univ.filter (fun j : Fin m => 0 < s j)).filter (fun j => i < j),
        ((((pureStatePTUnitary m n)ᴴ * R * pureStatePTUnitary m n)
            (j, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩) (j, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩)).re -
          (((pureStatePTUnitary m n)ᴴ * R * pureStatePTUnitary m n)
            (i, ⟨j.1, lt_of_lt_of_le j.2 hmn⟩) (i, ⟨j.1, lt_of_lt_of_le j.2 hmn⟩)).re) / 2 *
        (s j / s i)) +
      (∑ j ∈ (Finset.univ.filter (fun j : Fin m => 0 < s j)).filter (fun j => j < i),
        ((((pureStatePTUnitary m n)ᴴ * R * pureStatePTUnitary m n)
            (i, ⟨j.1, lt_of_lt_of_le j.2 hmn⟩) (i, ⟨j.1, lt_of_lt_of_le j.2 hmn⟩)).re -
          (((pureStatePTUnitary m n)ᴴ * R * pureStatePTUnitary m n)
            (j, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩) (j, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩)).re) / 2 *
        (s j / s i))) :
    IsSeparable (partialTranspose (pureStatePTUnitary m n * R'_ker * (pureStatePTUnitary m n)ᴴ)) := by
  let UW := pureStatePTUnitary m n
  have hUW : UW ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ := pureStatePTUnitary_mem_unitaryGroup m n hmn
  let R' := UWᴴ * R * UW
  let R_ker := UW * R'_ker * UWᴴ
  have hR'_psd : R'.PosSemidef := by
    simpa [R', Matrix.conjTranspose_conjTranspose] using hR_psd.conjTranspose_mul_mul_same UW
  by_cases hfull : ∀ i : Fin m, 0 < s i
  · -- Full Schmidt rank `r = m`: either `m = n` (trivial) or `m < n` (Corollary 1)
    by_cases heq_mn : m = n
    · -- Case 4b: `r = m = n` ⇒ `ker W = ∅`, so `R'_ker = 0`!
      have hker0 : R'_ker = 0 := by
        ext p q
        rw [hR'_ker_def p q]
        have hp : pureStatePTEigVal s p ≠ 0 := by
          rcases p with ⟨i, a⟩
          have ha : a.1 < m := by omega
          simp only [pureStatePTEigVal, ha, ↓reduceDIte]
          split_ifs
          · exact (sq_pos_of_pos (hfull i)).ne'
          · exact (mul_pos (hfull i) (hfull ⟨a.1, ha⟩)).ne'
          · exact neg_ne_zero.mpr (mul_pos (hfull i) (hfull ⟨a.1, ha⟩)).ne'
        simp [hp]
      have hzero : partialTranspose R_ker = 0 := by
        ext ⟨i, a⟩ ⟨j, b⟩; simp [R_ker, hker0, partialTranspose]
      rw [show partialTranspose (UW * R'_ker * UWᴴ) = 0 from hzero]
      exact isSeparable_zero
    · -- Case 4c: `r = m < n`! `ker W = {(i, a) | m ≤ a.1}`, where `UW` is the identity!
      have hlt_mn : m < n := lt_of_le_of_ne hmn heq_mn
      let d_dim : ℕ := n - m
      have hd_pos : 1 ≤ d_dim := by omega
      have hker_iff : ∀ p : Fin m × Fin n, pureStatePTEigVal s p = 0 ↔ m ≤ p.2.1 := by
        rintro ⟨i, a⟩
        constructor
        · intro h0
          by_contra hlt
          dsimp only at hlt
          have ha : a.1 < m := by omega
          simp only [pureStatePTEigVal, ha, ↓reduceDIte] at h0
          split_ifs at h0
          · linarith [sq_pos_of_pos (hfull i)]
          · linarith [mul_pos (hfull i) (hfull ⟨a.1, ha⟩)]
          · linarith [mul_pos (hfull i) (hfull ⟨a.1, ha⟩)]
        · intro hge
          dsimp only at hge
          have ha : ¬(a.1 < m) := by omega
          simp [pureStatePTEigVal, ha]
      -- On `m ≤ a.1`, `UW x (i, a) = stdBasis (i, a) x`, so `R_ker = R'_ker`!
      have hUW_ker : ∀ (x : Fin m × Fin n) (p : Fin m × Fin n), m ≤ p.2.1 →
          UW x p = if x = p then 1 else 0 := by
        rintro ⟨r, c⟩ ⟨i, a⟩ hge
        dsimp only at hge
        have ha : ¬(a.1 < m) := by omega
        simp only [UW, pureStatePTUnitary, Matrix.of_apply, ha, ↓reduceDIte, Prod.mk.injEq]
        by_cases h : r = i ∧ c = a
        · rcases h with ⟨rfl, rfl⟩; simp
        · have hne : ¬(r.1 = i.1 ∧ c.1 = a.1) := fun ⟨h1, h2⟩ => h ⟨Fin.ext h1, Fin.ext h2⟩
          simp [h, hne]
      have hR_ker_eq : R_ker = R'_ker := by
        ext x y
        simp only [R_ker, Matrix.mul_apply, Matrix.conjTranspose_apply]
        by_cases hx : m ≤ x.2.1
        · by_cases hy : m ≤ y.2.1
          · rw [Finset.sum_eq_single y]
            · rw [Finset.sum_eq_single x]
              · simp [hUW_ker x x hx, hUW_ker y y hy]
              · intro r _ hrx
                by_cases hr : m ≤ r.2.1
                · simp [hUW_ker x r hr, hrx.symm]
                · rw [hR'_ker_def r y]; simp [(hker_iff r).not.mpr hr]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro q _ hqy
              by_cases hq : m ≤ q.2.1
              · simp [hUW_ker y q hq, hqy.symm]
              · refine mul_eq_zero_of_left (Finset.sum_eq_zero fun r _ => ?_) _
                rw [hR'_ker_def r q]; simp [(hker_iff q).not.mpr hq]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [hR'_ker_def x y, if_neg (by intro h; exact hy ((hker_iff y).mp h.2))]
            refine Finset.sum_eq_zero fun q _ => ?_
            by_cases hq : m ≤ q.2.1
            · have hyq : y ≠ q := fun h => hy (h ▸ hq)
              simp [hUW_ker y q hq, hyq]
            · refine mul_eq_zero_of_left (Finset.sum_eq_zero fun r _ => ?_) _
              rw [hR'_ker_def r q]; simp [(hker_iff q).not.mpr hq]
        · rw [hR'_ker_def x y, if_neg (by intro h; exact hx ((hker_iff x).mp h.1))]
          refine Finset.sum_eq_zero fun q _ => mul_eq_zero_of_left (Finset.sum_eq_zero fun r _ => ?_) _
          by_cases hr : m ≤ r.2.1
          · have hxr : x ≠ r := fun h => hx (h ▸ hr)
            simp [hUW_ker x r hr, hxr]
          · rw [hR'_ker_def r q]; simp [(hker_iff r).not.mpr hr]
      -- Identify `ker W` with `Fin m × Fin d_dim` via `emb (i, a) = (i, ⟨a.1 + m, _⟩)`
      let emb : Fin m × Fin d_dim → Fin m × Fin n := fun p => (p.1, ⟨p.2.1 + m, by omega⟩)
      let B : Matrix (Fin m × Fin d_dim) (Fin m × Fin d_dim) ℂ :=
        Matrix.of fun p q => R' (emb p) (emb q)
      have hB_psd : B.PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨by
          ext p q; simp only [B, Matrix.conjTranspose_apply, Matrix.of_apply]
          have h := congr_fun (congr_fun hR'_psd.isHermitian.eq (emb p)) (emb q)
          simpa [Matrix.conjTranspose_apply] using h, fun z => ?_⟩
        let z_ext : Fin m × Fin n → ℂ := fun p =>
          if hp : m ≤ p.2.1 then z (p.1, ⟨p.2.1 - m, by omega⟩) else 0
        have hquad : star z ⬝ᵥ B.mulVec z = star z_ext ⬝ᵥ R'.mulVec z_ext := by
          simp only [dotProduct, Matrix.mulVec, B, Matrix.of_apply, Finset.mul_sum]
          symm
          rw [← Finset.sum_subset (Finset.filter_subset (fun p : Fin m × Fin n => m ≤ p.2.1) Finset.univ)]
          · refine Finset.sum_nbij (fun p : Fin m × Fin n => (p.1, (⟨p.2.1 - m, by omega⟩ : Fin d_dim)))
              (fun _ _ => Finset.mem_univ _)
              (fun p1 hp1 p2 hp2 h => by
                have h1 := (Finset.mem_filter.mp hp1).2
                have h2 := (Finset.mem_filter.mp hp2).2
                have hf := Prod.mk.inj h
                exact Prod.ext hf.1 (Fin.ext (by have := congrArg Fin.val hf.2; dsimp at this; omega)))
              (fun q _ => ⟨emb q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [emb]⟩, by
                ext <;> simp [emb]⟩)
              (fun p hp => by
                have hp_ge : m ≤ p.2.1 := (Finset.mem_filter.mp hp).2
                have hp_emb : emb (p.1, ⟨p.2.1 - m, by omega⟩) = p := by
                  ext; rfl; simp [emb]; omega
                simp only [z_ext, hp_ge, ↓reduceDIte, hp_emb]
                rw [← Finset.sum_subset (Finset.filter_subset (fun q : Fin m × Fin n => m ≤ q.2.1) Finset.univ)]
                · refine Finset.sum_nbij (fun q : Fin m × Fin n => (q.1, (⟨q.2.1 - m, by omega⟩ : Fin d_dim)))
                    (fun _ _ => Finset.mem_univ _)
                    (fun q1 hq1 q2 hq2 h => by
                      have h1 := (Finset.mem_filter.mp hq1).2
                      have h2 := (Finset.mem_filter.mp hq2).2
                      have hf := Prod.mk.inj h
                      exact Prod.ext hf.1 (Fin.ext (by have := congrArg Fin.val hf.2; dsimp at this; omega)))
                    (fun q _ => ⟨emb q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [emb]⟩, by
                      ext <;> simp [emb]⟩)
                    (fun q hq => by
                      have hq_ge : m ≤ q.2.1 := (Finset.mem_filter.mp hq).2
                      have hq_emb : emb (q.1, ⟨q.2.1 - m, by omega⟩) = q := by
                        ext; rfl; simp [emb]; omega
                      simp only [Pi.star_apply, hp_ge, hq_ge, ↓reduceDIte, hq_emb])
                · intro q _ hq; have hlt : ¬(m ≤ q.2.1) := by simpa using hq
                  simp [hlt])
          · intro p _ hp; have hlt : ¬(m ≤ p.2.1) := by simpa using hp
            simp [z_ext, hlt]
        rw [hquad]
        exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hR'_psd).2 z_ext
      -- `B` and `R_ker_blk` on `S0 = {p | w_eig p = 0}` are permutation-isomorphic, hence have the SAME eigenvalues!
      let S0 := {p : Fin m × Fin n // pureStatePTEigVal s p = 0}
      let e0 : Fin m × Fin d_dim ≃ S0 :=
        { toFun := fun p => ⟨emb p, (hker_iff (emb p)).mpr (by simp [emb])⟩
          invFun := fun q => (q.1.1, ⟨q.1.2.1 - m, by
            have hlt := q.1.2.2; have hge := (hker_iff q.1).mp q.2; dsimp [d_dim]; omega⟩)
          left_inv := fun ⟨i, a⟩ => by ext <;> simp [emb]
          right_inv := fun ⟨⟨i, a⟩, ha⟩ => by
            have hge : m ≤ a.1 := (hker_iff (i, a)).mp ha
            apply Subtype.ext; ext; rfl; simp [emb]; omega }
      haveI : Nonempty (Fin m × Fin d_dim) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
      let p_min : ℝ := lambdaMin hB_psd.isHermitian
      let q_max : ℝ := lambdaMax hB_psd.isHermitian
      have hp_nn : 0 ≤ p_min := (posSemidef_iff_lambdaMin_nonneg hB_psd.isHermitian).mp hB_psd
      have hpq : p_min ≤ q_max := by
        obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hB_psd.isHermitian.eigenvalues
        have hle := Finset.le_sup' hB_psd.isHermitian.eigenvalues (Finset.mem_univ k)
        change Finset.univ.inf' _ _ ≤ Finset.univ.sup' _ _
        linarith
      -- Relate every eigenvalue of `B` to an eigenvalue of `R_ker_blk` via `charpoly`
      let R_ker_blk : Matrix S0 S0 ℂ := Matrix.of fun a b => R' a.1 b.1
      have hR_ker_blk_H : R_ker_blk.IsHermitian := by
        ext a b; simp only [R_ker_blk, Matrix.conjTranspose_apply, Matrix.of_apply]
        have h := congr_fun (congr_fun hR'_psd.isHermitian.eq a.1) b.1
        simpa [Matrix.conjTranspose_apply] using h
      have hB_eig_mem : ∀ r : Fin m × Fin d_dim, ∃ k : S0, hB_psd.isHermitian.eigenvalues r = hR_ker_blk_H.eigenvalues k := by
        intro r
        have hcp : B.charpoly = R_ker_blk.charpoly := by
          have hB_eq : B = Matrix.reindex e0.symm e0.symm R_ker_blk := by
            ext a b; simp [Matrix.reindex_apply, B, R_ker_blk, e0]
          rw [hB_eq]; exact Matrix.charpoly_reindex e0.symm R_ker_blk
        have hcp1 : B.charpoly = ∏ u : Fin m × Fin d_dim, (Polynomial.X - Polynomial.C (hB_psd.isHermitian.eigenvalues u : ℂ)) := by
          obtain ⟨U, hU, hU_eq⟩ : ∃ U, U ∈ Matrix.unitaryGroup (Fin m × Fin d_dim) ℂ ∧
              U = (hB_psd.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) :=
            ⟨hB_psd.isHermitian.eigenvectorUnitary, hB_psd.isHermitian.eigenvectorUnitary.2, rfl⟩
          have hspec : B = U * Matrix.diagonal (fun u => (hB_psd.isHermitian.eigenvalues u : ℂ)) * Uᴴ := by
            rw [hU_eq]; simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hB_psd.isHermitian.spectral_theorem
          conv_lhs => rw [hspec]
          rw [charpoly_unitary_conj hU, Matrix.charpoly_diagonal]
        have hcp2 : R_ker_blk.charpoly = ∏ u : S0, (Polynomial.X - Polynomial.C (hR_ker_blk_H.eigenvalues u : ℂ)) := by
          obtain ⟨U, hU, hU_eq⟩ : ∃ U, U ∈ Matrix.unitaryGroup S0 ℂ ∧
              U = (hR_ker_blk_H.eigenvectorUnitary : Matrix _ _ ℂ) :=
            ⟨hR_ker_blk_H.eigenvectorUnitary, hR_ker_blk_H.eigenvectorUnitary.2, rfl⟩
          have hspec : R_ker_blk = U * Matrix.diagonal (fun u => (hR_ker_blk_H.eigenvalues u : ℂ)) * Uᴴ := by
            rw [hU_eq]; simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hR_ker_blk_H.spectral_theorem
          conv_lhs => rw [hspec]
          rw [charpoly_unitary_conj hU, Matrix.charpoly_diagonal]
        have heval := congrArg (Polynomial.eval (hB_psd.isHermitian.eigenvalues r : ℂ)) (hcp1.symm.trans (hcp.trans hcp2))
        simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at heval
        have hlhs0 : (∏ u : Fin m × Fin d_dim, ((hB_psd.isHermitian.eigenvalues r : ℂ) - (hB_psd.isHermitian.eigenvalues u : ℂ))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ r) (sub_self _)
        rw [hlhs0, eq_comm, Finset.prod_eq_zero_iff] at heval
        rcases heval with ⟨k, _, hk⟩
        exact ⟨k, by exact_mod_cast sub_eq_zero.mp hk⟩
      obtain ⟨r_min, _, hr_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hB_psd.isHermitian.eigenvalues
      obtain ⟨r_max, _, hr_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hB_psd.isHermitian.eigenvalues
      obtain ⟨k_min, hk_min⟩ := hB_eig_mem r_min
      obtain ⟨k_max, hk_max⟩ := hB_eig_mem r_max
      have hp_eq_k : p_min = hR_ker_blk_H.eigenvalues k_min := hr_min.trans hk_min
      have hq_eq_k : q_max = hR_ker_blk_H.eigenvalues k_max := hr_max.trans hk_max
      have hanti_p := hanti_ker p_min ⟨k_min, hp_eq_k⟩
      have hanti_q := hanti_ker q_max ⟨k_max, hq_eq_k⟩
      -- Sum `d i ≤ p_min` over `i : Fin m` and lower-bound by `2 * ∑_{i < j} c_{ij} ≥ m(m-1)/2 * (q_max - p_min)`!
      let d_vec : Fin m → ℝ := fun i => (R' (i, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩) (i, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩)).re
      let c_mat : Fin m → Fin m → ℝ := fun i j =>
        ((R' (j, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩) (j, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩)).re -
         (R' (i, ⟨j.1, lt_of_lt_of_le j.2 hmn⟩) (i, ⟨j.1, lt_of_lt_of_le j.2 hmn⟩)).re) / 2
      let pairsM : Finset (Fin m × Fin m) := Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)
      have hsum_d_le : ∑ i : Fin m, d_vec i ≤ (m : ℝ) * p_min := by
        calc ∑ i : Fin m, d_vec i ≤ ∑ _i : Fin m, p_min :=
              Finset.sum_le_sum fun i _ => hanti_p.1 i (hfull i)
          _ = (m : ℝ) * p_min := by simp
      have hsum_d_eq : ∑ i : Fin m, d_vec i =
          ∑ p ∈ pairsM, c_mat p.1 p.2 * (s p.2 / s p.1 + s p.1 / s p.2) := by
        have hfilt : Finset.univ.filter (fun j : Fin m => 0 < s j) = Finset.univ := by
          ext j; simp [hfull j]
        have h1 : ∑ i : Fin m, d_vec i =
            (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j), c_mat i j * (s j / s i)) +
            (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => j < i), c_mat j i * (s j / s i)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hdi := hd_eq i (hfull i)
          rw [hfilt] at hdi; exact hdi
        rw [h1]
        have hs1 : (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j), c_mat i j * (s j / s i)) =
            ∑ p ∈ pairsM, c_mat p.1 p.2 * (s p.2 / s p.1) := by
          rw [Finset.sum_sigma']
          refine Finset.sum_nbij (fun x : Σ _ : Fin m, Fin m => (x.1, x.2))
            (fun x hx => by simp only [Finset.mem_sigma, Finset.mem_filter, pairsM] at hx ⊢; exact ⟨Finset.mem_univ _, hx.2.2⟩)
            (fun x1 _ x2 _ h => Sigma.ext (Prod.mk.inj h).1 (heq_of_eq (Prod.mk.inj h).2))
            (fun p hp => ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩, rfl⟩)
            (fun _ _ => rfl)
        have hs2 : (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => j < i), c_mat j i * (s j / s i)) =
            ∑ p ∈ pairsM, c_mat p.1 p.2 * (s p.1 / s p.2) := by
          rw [Finset.sum_sigma']
          refine Finset.sum_nbij (fun x : Σ _ : Fin m, Fin m => (x.2, x.1))
            (fun x hx => by simp only [Finset.mem_sigma, Finset.mem_filter, pairsM] at hx ⊢; exact ⟨Finset.mem_univ _, hx.2.2⟩)
            (fun x1 _ x2 _ h => Sigma.ext (Prod.mk.inj h).2 (heq_of_eq (Prod.mk.inj h).1))
            (fun p hp => ⟨⟨p.2, p.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩, rfl⟩)
            (fun _ _ => rfl)
        rw [hs1, hs2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => by ring
      have hcard_pairs : 2 * (pairsM.card : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
        have hdisj : Disjoint pairsM (Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1)) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          simp only [Finset.mem_filter, pairsM] at h1 h2; exact lt_asymm h1.2 h2.2
        have hsame : (Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1)).card = pairsM.card := by
          refine Finset.card_nbij (fun p : Fin m × Fin m => (p.2, p.1))
            (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
            (fun p1 _ p2 _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
            (fun p hp => ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
        have hdiag_card : (Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2)).card = m := by
          rw [show (Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2)) =
            Finset.univ.image (fun i : Fin m => (i, i)) by
              ext ⟨i, j⟩; simp [eq_comm]]
          rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Finset.card_univ, Fintype.card_fin]
        have hunion : (Finset.univ : Finset (Fin m × Fin m)) =
            (Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2)) ∪
            (pairsM ∪ Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1)) := by
          ext ⟨i, j⟩
          simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, pairsM, true_iff]
          rcases lt_trichotomy i j with h | h | h
          · exact Or.inr (Or.inl ⟨trivial, h⟩)
          · exact Or.inl ⟨trivial, h⟩
          · exact Or.inr (Or.inr ⟨trivial, h⟩)
        have hdisj0 : Disjoint (Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2))
            (pairsM ∪ Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1)) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          simp only [Finset.mem_filter, Finset.mem_union, pairsM] at h1 h2
          rcases h2 with ⟨_, hlt⟩ | ⟨_, hgt⟩ <;> exact ne_of_lt (by omega) h1.2
        have htot : m * m = m + 2 * pairsM.card := by
          have := congrArg Finset.card hunion
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Finset.card_union_of_disjoint hdisj0, Finset.card_union_of_disjoint hdisj,
            hdiag_card, hsame] at this
          omega
        have htotR : (m : ℝ) * (m : ℝ) = (m : ℝ) + 2 * (pairsM.card : ℝ) := by exact_mod_cast htot
        nlinarith [htotR]
      have hsum_d_ge : (pairsM.card : ℝ) * (q_max - p_min) ≤ ∑ i : Fin m, d_vec i := by
        rw [hsum_d_eq]
        calc (pairsM.card : ℝ) * (q_max - p_min)
            = ∑ _p ∈ pairsM, (q_max - p_min) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ p ∈ pairsM, c_mat p.1 p.2 * (s p.2 / s p.1 + s p.1 / s p.2) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
              have hsi := hfull p.1; have hsj := hfull p.2
              have hc_ge : (q_max - p_min) / 2 ≤ c_mat p.1 p.2 := by
                have hb_le := (hanti_p.2 p.1 p.2 hlt hsi hsj).1
                have ha_ge := (hanti_q.2 p.1 p.2 hlt hsi hsj).2
                dsimp [c_mat]; linarith
              have hamgm : 2 ≤ s p.2 / s p.1 + s p.1 / s p.2 := by
                have hsq : 0 ≤ (s p.2 - s p.1) ^ 2 / (s p.1 * s p.2) := div_nonneg (sq_nonneg _) (mul_pos hsi hsj).le
                have hid : s p.2 / s p.1 + s p.1 / s p.2 - 2 = (s p.2 - s p.1) ^ 2 / (s p.1 * s p.2) := by
                  field_simp [hsi.ne', hsj.ne']; ring
                linarith
              nlinarith
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hkey : (m : ℝ) * (q_max - p_min) ≤ p_min + q_max := by
        have h1 : (m : ℝ) * ((m : ℝ) - 1) * (q_max - p_min) ≤ 2 * (m : ℝ) * p_min := by
          have := mul_le_mul_of_nonneg_left (le_trans hsum_d_ge hsum_d_le) (by norm_num : (0 : ℝ) ≤ 2)
          nlinarith [hcard_pairs]
        nlinarith [hm_pos]
      -- Case split: `p_min = 0` (`B = 0 → R_ker = 0`) vs `p_min > 0` (`complement_psd_separable_of_ratio`)!
      by_cases hp0 : p_min = 0
      · have hq0 : q_max = 0 := by
          have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          nlinarith [hp0, hpq, hkey]
        have hB0 : B = 0 := by
          obtain ⟨U, _, hU_eq⟩ : ∃ U, U ∈ Matrix.unitaryGroup (Fin m × Fin d_dim) ℂ ∧
              U = (hB_psd.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) :=
            ⟨hB_psd.isHermitian.eigenvectorUnitary, hB_psd.isHermitian.eigenvectorUnitary.2, rfl⟩
          have hspec : B = U * Matrix.diagonal (fun u => (hB_psd.isHermitian.eigenvalues u : ℂ)) * Uᴴ := by
            rw [hU_eq]; simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hB_psd.isHermitian.spectral_theorem
          have hd0 : Matrix.diagonal (fun u => (hB_psd.isHermitian.eigenvalues u : ℂ)) = 0 := by
            ext x y; by_cases hxy : x = y
            · subst hxy
              have hlo : p_min ≤ hB_psd.isHermitian.eigenvalues x := Finset.inf'_le _ (Finset.mem_univ x)
              have hhi : hB_psd.isHermitian.eigenvalues x ≤ q_max := Finset.le_sup' _ (Finset.mem_univ x)
              have : hB_psd.isHermitian.eigenvalues x = 0 := by linarith
              simp [this]
            · simp [hxy]
          rw [hspec, hd0, Matrix.mul_zero, Matrix.zero_mul]
        have hRker0 : R_ker = 0 := by
          rw [hR_ker_eq]
          ext x y; rw [hR'_ker_def x y]
          split_ifs with h
          · have hx := (hker_iff x).mp h.1; have hy := (hker_iff y).mp h.2
            have h1 := congr_fun (congr_fun hB0 (x.1, ⟨x.2.1 - m, by omega⟩)) (y.1, ⟨y.2.1 - m, by omega⟩)
            simp only [B, Matrix.of_apply, Matrix.zero_apply, emb] at h1
            have hx' : (x.1, (⟨x.2.1 - m + m, by omega⟩ : Fin n)) = x := by ext; rfl; simp; omega
            have hy' : (y.1, (⟨y.2.1 - m + m, by omega⟩ : Fin n)) = y := by ext; rfl; simp; omega
            simpa [hx', hy'] using h1
          · rfl
        have hzero : partialTranspose R_ker = 0 := by
          ext ⟨i, a⟩ ⟨j, b⟩; simp [hRker0, partialTranspose]
        rw [show partialTranspose (UW * R'_ker * UWᴴ) = 0 from hzero]
        exact isSeparable_zero
      · have hp_pos : 0 < p_min := lt_of_le_of_ne hp_nn (Ne.symm hp0)
        have hratio : (min m d_dim : ℝ) * (q_max - p_min) ≤ p_min + q_max := by
          have hmin_le : (min m d_dim : ℝ) ≤ (m : ℝ) := min_le_left _ _
          nlinarith [hpq]
        have hB_sep : IsSeparable B :=
          complement_psd_separable_of_ratio hm hd_pos hB_psd hp_pos hpq
            (fun r => ⟨Finset.inf'_le _ (Finset.mem_univ r), Finset.le_sup' _ (Finset.mem_univ r)⟩)
            hratio
        -- Lift `IsSeparable B` to `IsSeparable R_ker` by zero-padding `y` on `a.1 < m`!
        have hRker_sep : IsSeparable R_ker := by
          rcases hB_sep with ⟨k, x, y, hBeq⟩
          refine ⟨k, x, fun r a => if ha : m ≤ a.1 then y r ⟨a.1 - m, by omega⟩ else 0, ?_⟩
          rw [hR_ker_eq]
          ext p q
          rw [hR'_ker_def p q]
          simp only [Matrix.sum_apply, ketbra, vecOuter, tensorVec, Matrix.of_apply]
          by_cases hp : m ≤ p.2.1
          · by_cases hq : m ≤ q.2.1
            · rw [if_pos ⟨(hker_iff p).mpr hp, (hker_iff q).mpr hq⟩]
              have h1 := congr_fun (congr_fun hBeq (p.1, ⟨p.2.1 - m, by omega⟩)) (q.1, ⟨q.2.1 - m, by omega⟩)
              simp only [B, Matrix.of_apply, Matrix.sum_apply, ketbra, vecOuter, tensorVec, emb] at h1
              have hp' : (p.1, (⟨p.2.1 - m + m, by omega⟩ : Fin n)) = p := by ext; rfl; simp; omega
              have hq' : (q.1, (⟨q.2.1 - m + m, by omega⟩ : Fin n)) = q := by ext; rfl; simp; omega
              rw [hp', hq'] at h1
              change R' p q = _
              rw [h1]
              refine Finset.sum_congr rfl fun r _ => by simp [hp, hq]
            · rw [if_neg (fun h => hq ((hker_iff q).mp h.2))]
              symm; refine Finset.sum_eq_zero fun r _ => by simp [hq]
          · rw [if_neg (fun h => hp ((hker_iff p).mp h.1))]
            symm; refine Finset.sum_eq_zero fun r _ => by simp [hp]
        exact isSeparable_partialTranspose hRker_sep
  · -- Case 4a: `∃ i0, s i0 = 0` (`r < m`): `R'` is scalar on `ker W` via `step2_scalar_eigenspace`!
    push Not at hfull
    rcases hfull with ⟨i0, hi0_le⟩
    have hi0_zero : s i0 = 0 := le_antisymm hi0_le (hs0 i0)
    have hi0_ne0 : i0 ≠ ⟨0, by omega⟩ := fun h => by rw [h] at hi0_zero; linarith
    have hi0_pos : 0 < i0.1 := Nat.pos_of_ne_zero (fun h => hi0_ne0 (Fin.ext h))
    let p0_val : Fin m × Fin n := (⟨0, by omega⟩, ⟨i0.1, lt_of_lt_of_le i0.2 hmn⟩)
    let q0_val : Fin m × Fin n := (i0, ⟨0, by omega⟩)
    have hp0_w : pureStatePTEigVal s p0_val = 0 := by
      simp [pureStatePTEigVal, p0_val, i0.2, show (0 : ℕ) ≠ i0.1 by omega, hi0_pos, hi0_zero]
    have hq0_w : pureStatePTEigVal s q0_val = 0 := by
      have h0lt : (0 : ℕ) < m := by omega
      simp [pureStatePTEigVal, q0_val, h0lt, show i0.1 ≠ 0 by omega, show ¬(i0.1 < 0) by omega, hi0_zero]
    have hscalar0 : ∃ c0 : ℝ, ∀ p q : Fin m × Fin n,
        pureStatePTEigVal s p = 0 → pureStatePTEigVal s q = 0 → R' p q = if p = q then (c0 : ℂ) else 0 := by
      refine step2_scalar_eigenspace hmn s hR_psd.isHermitian hRW hcomm_R 0 fun _ => ?_
      refine ⟨⟨p0_val, hp0_w⟩, ⟨q0_val, hq0_w⟩, ?_, ?_⟩
      · intro h; exact hi0_ne0.symm (Prod.mk.inj (congrArg Subtype.val h)).1
      · intro heq
        have heval := congr_fun heq (i0, ⟨i0.1, lt_of_lt_of_le i0.2 hmn⟩)
        rw [pureStatePTUnitary_ketbra_pt_mulVec hmn s p0_val,
            pureStatePTUnitary_ketbra_pt_mulVec hmn s q0_val] at heval
        have h0lt : (0 : ℕ) < m := by omega
        simp only [p0_val, q0_val, i0.2, h0lt, show (0 : ℕ) ≠ i0.1 by omega, show i0.1 ≠ 0 by omega,
          hi0_pos, show ¬(i0.1 < 0) by omega, ↓reduceDIte, ↓reduceIte, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul, stdBasis, Prod.mk.injEq, hi0_ne0, hi0_ne0.symm, false_and, true_and,
          mul_zero, mul_one, zero_add, add_zero] at heval
        have hreal : (1 / 2 : ℝ) * s ⟨0, by omega⟩ = -(1 / 2 : ℝ) * s ⟨0, by omega⟩ := by
          exact_mod_cast heval
        linarith
    obtain ⟨c0, hc0⟩ := hscalar0
    have hc0_nn : 0 ≤ c0 := by
      have h1 := hc0 p0_val p0_val hp0_w hp0_w
      simp only [↓reduceIte] at h1
      have hdiag_nn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hR'_psd).2 (stdBasis p0_val)
      rw [dotProduct_stdBasis_mulVec, h1, Complex.le_def] at hdiag_nn
      simpa using hdiag_nn.1
    -- `R_ker = c0 • ∑_{p : w_eig p = 0} ketbra (stdBasis p) ∈ SEP`!
    -- Show `UW * diag(1_{ker W}) * UWᴴ = diag(1_{ker W})` by checking `UW` preserves `ker W`!
    have hUW_pres_ker : ∀ p q : Fin m × Fin n, pureStatePTEigVal s p = 0 → pureStatePTEigVal s q ≠ 0 →
        UW p q = 0 := by
      rintro ⟨r, c⟩ ⟨i, a⟩ hp0 hq_ne
      have ha : a.1 < m := by by_contra h; simp [pureStatePTEigVal, h] at hq_ne
      have hsi : 0 < s i := by
        by_contra hle; have h0 : s i = 0 := le_antisymm (not_lt.mp hle) (hs0 i)
        simp [pureStatePTEigVal, ha, h0] at hq_ne
      have hsa : 0 < s ⟨a.1, ha⟩ := by
        by_contra hle; have h0 : s ⟨a.1, ha⟩ = 0 := le_antisymm (not_lt.mp hle) (hs0 _)
        by_cases h : i.1 = a.1
        · have : s i = 0 := by convert h0 using 1; exact congrArg s (Fin.ext h)
          linarith
        · simp [pureStatePTEigVal, ha, h, h0] at hq_ne
      have hne_pair : (r, c) ≠ (i, a) := fun h => hq_ne (h ▸ hp0)
      have hne_swap : ¬(r.1 = a.1 ∧ c.1 = i.1) := by
        rintro ⟨hr, hc⟩
        have hc_lt : c.1 < m := hc ▸ i.2
        have hr_eq : r = ⟨a.1, ha⟩ := Fin.ext hr
        have hc_eq : (⟨c.1, hc_lt⟩ : Fin m) = i := Fin.ext hc
        simp only [pureStatePTEigVal, hc_lt, ↓reduceDIte, hr_eq, hc_eq] at hp0
        split_ifs at hp0
        · linarith [sq_pos_of_pos hsa]
        · linarith [mul_pos hsa hsi]
        · linarith [mul_pos hsa hsi]
      simp only [UW, pureStatePTUnitary, Matrix.of_apply, ha, ↓reduceDIte, hne_pair, hne_swap,
        or_self, ↓reduceIte]
      split_ifs <;> rfl
    have hUW_pres_act : ∀ p q : Fin m × Fin n, pureStatePTEigVal s p ≠ 0 → pureStatePTEigVal s q = 0 →
        UW p q = 0 := by
      rintro ⟨r, c⟩ ⟨i, a⟩ hp_ne hq0
      have hc : c.1 < m := by by_contra h; simp [pureStatePTEigVal, h] at hp_ne
      have hsr : 0 < s r := by
        by_contra hle; have h0 : s r = 0 := le_antisymm (not_lt.mp hle) (hs0 r)
        simp [pureStatePTEigVal, hc, h0] at hp_ne
      have hsc : 0 < s ⟨c.1, hc⟩ := by
        by_contra hle; have h0 : s ⟨c.1, hc⟩ = 0 := le_antisymm (not_lt.mp hle) (hs0 _)
        by_cases h : r.1 = c.1
        · have : s r = 0 := by convert h0 using 1; exact congrArg s (Fin.ext h)
          linarith
        · simp [pureStatePTEigVal, hc, h, h0] at hp_ne
      have hne_pair : (r, c) ≠ (i, a) := fun h => hp_ne (h.symm ▸ hq0)
      have hne_swap : ¬(r.1 = a.1 ∧ c.1 = i.1) := by
        rintro ⟨hr, hci⟩
        have ha : a.1 < m := hr ▸ r.2
        have ha_eq : (⟨a.1, ha⟩ : Fin m) = r := Fin.ext hr.symm
        have hi_eq : i = ⟨c.1, hc⟩ := Fin.ext hci.symm
        simp only [pureStatePTEigVal, ha, ↓reduceDIte, ha_eq, hi_eq] at hq0
        split_ifs at hq0
        · linarith [sq_pos_of_pos hsc]
        · linarith [mul_pos hsc hsr]
        · linarith [mul_pos hsc hsr]
      simp only [UW, pureStatePTUnitary, Matrix.of_apply, hne_pair, hne_swap, or_self, ↓reduceIte]
      split_ifs <;> rfl
    have hRker_diag : R_ker =
        ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin n => pureStatePTEigVal s p = 0),
          c0 • ketbra (stdBasis p) := by
      have hD_comm : UW * Matrix.diagonal (fun p : Fin m × Fin n => if pureStatePTEigVal s p = 0 then (c0 : ℂ) else 0) =
          Matrix.diagonal (fun p : Fin m × Fin n => if pureStatePTEigVal s p = 0 then (c0 : ℂ) else 0) * UW := by
        ext x y
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        by_cases hx : pureStatePTEigVal s x = 0 <;> by_cases hy : pureStatePTEigVal s y = 0
        · simp [hx, hy, mul_comm]
        · simp [hx, hy, hUW_pres_ker x y hx hy]
        · simp [hx, hy, hUW_pres_act x y hx hy]
        · simp [hx, hy]
      have hR'_ker_eq_diag : R'_ker =
          Matrix.diagonal (fun p : Fin m × Fin n => if pureStatePTEigVal s p = 0 then (c0 : ℂ) else 0) := by
        ext p q; rw [hR'_ker_def p q, Matrix.diagonal_apply]
        by_cases hp : pureStatePTEigVal s p = 0
        · by_cases hq : pureStatePTEigVal s q = 0
          · have h := hc0 p q hp hq
            dsimp only [R', UW] at h
            by_cases hpq : p = q
            · subst hpq; simpa [hp] using h
            · simp [hp, hq, hpq, h]
          · have hpq : p ≠ q := fun h => hq (h ▸ hp)
            simp [hp, hq, hpq]
        · by_cases hpq : p = q
          · subst hpq; simp [hp]
          · simp [hp, hpq]
      have hRker_eq_D : R_ker =
          Matrix.diagonal (fun p : Fin m × Fin n => if pureStatePTEigVal s p = 0 then (c0 : ℂ) else 0) := by
        calc R_ker = (UW * Matrix.diagonal (fun p => if pureStatePTEigVal s p = 0 then (c0 : ℂ) else 0)) * UWᴴ := by
                simp only [R_ker, hR'_ker_eq_diag]
          _ = Matrix.diagonal (fun p => if pureStatePTEigVal s p = 0 then (c0 : ℂ) else 0) * (UW * UWᴴ) := by
                rw [hD_comm, Matrix.mul_assoc]
          _ = Matrix.diagonal (fun p => if pureStatePTEigVal s p = 0 then (c0 : ℂ) else 0) := by
                rw [unitary_mul_conjTranspose hUW, Matrix.mul_one]
      rw [hRker_eq_D]
      ext x y
      simp only [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul,
        ketbra, vecOuter, Matrix.of_apply, stdBasis]
      by_cases hxy : x = y
      · subst hxy
        by_cases hx : pureStatePTEigVal s x = 0
        · simp only [hx, ↓reduceIte]
          rw [Finset.sum_eq_single x]
          · simp
          · intro p _ hpx; simp [hpx.symm]
          · intro h; exfalso; exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
        · simp only [hx, ↓reduceIte]
          symm; refine Finset.sum_eq_zero fun p hp => ?_
          have hpx : x ≠ p := fun h => hx (h ▸ (Finset.mem_filter.mp hp).2)
          simp [hpx]
      · simp only [hxy, ↓reduceIte]
        symm; refine Finset.sum_eq_zero fun p _ => ?_
        by_cases hxp : x = p
        · subst hxp; simp [Ne.symm hxy]
        · simp [hxp]
    have hRker_sep : IsSeparable R_ker := by
      rw [hRker_diag]
      exact isSeparable_sum _ _ fun p _ => isSeparable_smul_real hc0_nn (isSeparable_ketbra_stdBasis p.1 p.2)
    exact isSeparable_partialTranspose hRker_sep

/-- **Theorem 4 (`thm:orbit`, Separability at Orbit Local Minima):**
    Let `2 ≤ m ≤ n` and let `X ∈ H_{m,n}` locally minimize `f(Y) := λ_min(Y^Γ)` on its global
    unitary orbit `{U X Uᴴ : U ∈ U(mn)}`. Then `X - f(X) I_{mn} ∈ SEP_{m,n}`. -/
theorem thm_orbit_local_min_separable {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    {X : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hX : X.IsHermitian)
    (hloc : IsOrbitLocalMin (by omega) (by omega) X hX) :
    haveI : Nonempty (Fin m × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩;
    IsSeparable (X - (lambdaMin (partialTranspose_isHermitian hX) : ℂ) • 1) := by
  haveI : Nonempty (Fin m × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  -- WLOG Schmidt reduction: pick unit ground eigenvector `v0` of `X^Γ` and map to `v = schmidtVec s`
  obtain ⟨v0, hv0_norm, hv0_eig⟩ := exists_unit_eigenvector_lambdaMin (partialTranspose_isHermitian hX)
  obtain ⟨UA, UB, s, hUA, hUB, hs_anti, hs0, hs_sum, hv0_schmidt⟩ :=
    exists_schmidt_decomp hmn v0
  rw [hv0_norm] at hs_sum
  let t : ℝ := lambdaMin (partialTranspose_isHermitian hX)
  let Uloc : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ := kronProd UAᴴ UBᵀ
  have hUA' : UAᴴ ∈ Matrix.unitaryGroup (Fin m) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact unitary_conjTranspose_mul hUA
  have hUBT : UBᵀ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext a b
    have h1 := congr_fun (congr_fun (unitary_conjTranspose_mul hUB) b) a
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.transpose_apply,
      Matrix.conjTranspose_apply, Matrix.one_apply] at h1 ⊢
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte] at h1 ⊢; rw [← h1]
      refine Finset.sum_congr rfl fun c _ => mul_comm _ _
    · simp only [hab, Ne.symm hab, ↓reduceIte] at h1 ⊢; rw [← h1]
      refine Finset.sum_congr rfl fun c _ => mul_comm _ _
  have hUloc : Uloc ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ := kronProd_mem_unitaryGroup hUA' hUBT
  let Xt : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ := Uloc * X * Ulocᴴ
  have hXt : Xt.IsHermitian := isHermitian_conj_unitary' hX Uloc
  have hXt_pt : partialTranspose Xt = (kronProd UA UB)ᴴ * partialTranspose X * kronProd UA UB := by
    have h1 := partialTranspose_conj_kronProd UAᴴ UB X
    have h2 : kronProd UAᴴ UBᴴ = (kronProd UA UB)ᴴ := (kronProd_conjTranspose UA UB).symm
    have h3 : kronProd UAᴴᴴ UB = kronProd UA UB := by simp
    simpa [Xt, Uloc, h2, h3] using h1
  have hK_mem : kronProd UA UB ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ :=
    kronProd_mem_unitaryGroup hUA hUB
  have hK' : (kronProd UA UB)ᴴ ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact unitary_conjTranspose_mul hK_mem
  have hlam_congr : ∀ {A B : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
      (hA : A.IsHermitian) (hB : B.IsHermitian), A = B → lambdaMin hA = lambdaMin hB := by
    intro A B hA hB hAB; subst hAB; rfl
  have hXt_lam : lambdaMin (partialTranspose_isHermitian hXt) = t := by
    rw [hlam_congr (partialTranspose_isHermitian hXt)
      (isHermitian_conj_unitary' (partialTranspose_isHermitian hX) (kronProd UA UB)ᴴ)
      (by simpa using hXt_pt), lambdaMin_conj_unitary (partialTranspose_isHermitian hX) hK']
  have hXt_loc : IsOrbitLocalMin (by omega) (by omega) Xt hXt := by
    obtain ⟨ε, hε, hmin⟩ := hloc
    have hD_pos : (0 : ℝ) < (Fintype.card (Fin m × Fin n) : ℝ) ^ 2 := by positivity
    refine ⟨ε / (2 * (Fintype.card (Fin m × Fin n) : ℝ) ^ 2), by positivity, fun U hU hclose => ?_⟩
    let U' : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ := Ulocᴴ * U * Uloc
    have hUloc' : Ulocᴴ ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      exact unitary_conjTranspose_mul hUloc
    have hU'_mem : U' ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ :=
      Submonoid.mul_mem _ (Submonoid.mul_mem _ hUloc' hU) hUloc
    have hU'_close : ∀ p q, ‖U' p q - (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) p q‖ < ε := by
      intro p q
      have h1 := conj_unitary_close hUloc' (by positivity : (0 : ℝ) ≤ ε / (2 * (Fintype.card (Fin m × Fin n) : ℝ) ^ 2))
        (fun a b => (hclose a b).le) p q
      have h2 : (Fintype.card (Fin m × Fin n) : ℝ) ^ 2 * (ε / (2 * (Fintype.card (Fin m × Fin n) : ℝ) ^ 2)) = ε / 2 := by
        field_simp [hD_pos.ne']
      simpa [U', Matrix.conjTranspose_conjTranspose] using lt_of_le_of_lt h1 (by linarith)
    have hUloc_eq : U * Xt * Uᴴ = Uloc * (U' * X * U'ᴴ) * Ulocᴴ := by
      have h1 : Uloc * Ulocᴴ = 1 := unitary_mul_conjTranspose hUloc
      simp only [Xt, U', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      calc U * (Uloc * (X * (Ulocᴴ * Uᴴ)))
          = (Uloc * Ulocᴴ) * U * (Uloc * (X * (Ulocᴴ * (Uᴴ * (Uloc * Ulocᴴ))))) := by
              rw [h1, Matrix.one_mul, Matrix.mul_one]
        _ = Uloc * (Ulocᴴ * (U * (Uloc * (X * (Ulocᴴ * (Uᴴ * (Uloc * Ulocᴴ))))))) := by
              simp only [Matrix.mul_assoc]
    have hpt_conj : partialTranspose (U * Xt * Uᴴ) =
        (kronProd UA UB)ᴴ * partialTranspose (U' * X * U'ᴴ) * kronProd UA UB := by
      rw [hUloc_eq]
      have h1 := partialTranspose_conj_kronProd UAᴴ UB (U' * X * U'ᴴ)
      have h2 : kronProd UAᴴ UBᴴ = (kronProd UA UB)ᴴ := (kronProd_conjTranspose UA UB).symm
      simpa [Uloc, h2] using h1
    rw [hXt_lam, hlam_congr (partialTranspose_isHermitian (isHermitian_conj_unitary' hXt U))
      (isHermitian_conj_unitary' (partialTranspose_isHermitian (isHermitian_conj_unitary' hX U')) (kronProd UA UB)ᴴ)
      (by simpa using hpt_conj),
      lambdaMin_conj_unitary (partialTranspose_isHermitian (isHermitian_conj_unitary' hX U')) hK']
    exact hmin U' hU'_mem hU'_close
  let v : Fin m × Fin n → ℂ := schmidtVec s
  have hv_norm : ∑ p : Fin m × Fin n, ‖v p‖ ^ 2 = 1 := by
    simp only [v, schmidtVec, Fintype.sum_prod_type]
    rw [← hs_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single ⟨i.1, lt_of_lt_of_le i.2 hmn⟩]
    · simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · intro a _ ha
      have hne : i.1 ≠ a.1 := fun h => ha (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hv_eig : (partialTranspose Xt).mulVec v = (t : ℂ) • v := by
    have hv0' : (kronProd UA UB).mulVec v = v0 := hv0_schmidt.symm
    rw [hXt_pt, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv0', hv0_eig,
      Matrix.mulVec_smul, ← hv0', Matrix.mulVec_mulVec, unitary_conjTranspose_mul hK_mem,
      Matrix.one_mulVec]
  suffices hXt_sep : IsSeparable (Xt - (t : ℂ) • 1) by
    have hX_eq : X - (t : ℂ) • 1 = Ulocᴴ * (Xt - (t : ℂ) • 1) * Uloc := by
      have h1 : Ulocᴴ * Uloc = 1 := unitary_conjTranspose_mul hUloc
      calc X - (t : ℂ) • 1 = (Ulocᴴ * Uloc) * X * (Ulocᴴ * Uloc) - (t : ℂ) • (Ulocᴴ * Uloc) := by
              rw [h1, Matrix.one_mul, Matrix.mul_one]
        _ = Ulocᴴ * (Xt - (t : ℂ) • 1) * Uloc := by
              simp only [Xt, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
                Matrix.mul_one, Matrix.mul_assoc]
    rw [hX_eq]
    rcases hXt_sep with ⟨k, x, y, hEq⟩
    refine ⟨k, fun r => UA.mulVec (x r), fun r => (UBᵀ)ᴴ.mulVec (y r), ?_⟩
    rw [hEq, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hUlocH : Ulocᴴ = kronProd UA (UBᵀ)ᴴ := by simp [Uloc, kronProd_conjTranspose]
    have hket := ketbra_conj_unitary Ulocᴴ (tensorVec (x r) (y r))
    rw [Matrix.conjTranspose_conjTranspose] at hket
    rw [hket, hUlocH, kronProd_mulVec_tensorVec]
  -- Step 1 + Step 2a + Step 2b + Step 2c
  let W : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ := partialTranspose (ketbra v)
  have hW : W.IsHermitian := partialTranspose_isHermitian (ketbra_isHermitian v)
  let R : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ := Xt - (t : ℂ) • 1
  have hR_H : R.IsHermitian := by
    ext p q
    simp only [R, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, star_sub, star_mul, Complex.star_def, Complex.conj_ofReal]
    have h := congr_fun (congr_fun hXt.eq p) q
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
    rw [h]; by_cases hpq : p = q <;> simp [hpq, Ne.symm]
  have hW_loc : ∃ ε : ℝ, 0 < ε ∧ ∀ U : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ,
      U ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ →
      (∀ p q, ‖U p q - (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) p q‖ < ε) →
      (W * Xt).trace.re ≤ (W * (U * Xt * Uᴴ)).trace.re := by
    obtain ⟨ε, hε, hmin⟩ := hXt_loc
    refine ⟨ε, hε, fun U hU hclose => ?_⟩
    have h1 : (W * Xt).trace.re = t := by
      rw [Matrix.trace_mul_comm, trace_mul_partialTranspose, trace_mul_ketbra, hv_eig,
        dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, ← sum_norm_sq_eq_dotProduct, hv_norm, mul_one]
    have h2 : (W * (U * Xt * Uᴴ)).trace.re =
        (star v ⬝ᵥ (partialTranspose (U * Xt * Uᴴ)).mulVec v).re := by
      rw [Matrix.trace_mul_comm, trace_mul_partialTranspose, trace_mul_ketbra]
    rw [h1, h2]
    have h3 := hmin U hU hclose; rw [hXt_lam] at h3
    have h4 := lambdaMin_le_rayleigh (partialTranspose_isHermitian (isHermitian_conj_unitary' hXt U)) v
    rw [hv_norm, mul_one] at h4
    linarith
  obtain ⟨hXt_comm, hantimono⟩ := step1_comm_and_antimono hXt hW hW_loc
  have hRW : R * W = W * R := by
    simp only [R, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hXt_comm]
  have hcomm_R : ∀ V : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ,
      V ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ → V * W = W * V →
      (partialTranspose (V * R * Vᴴ)).mulVec v = 0 := by
    intro V hV hVW
    have h1 := step2_commutant_continuation (by omega) (by omega) hXt hXt_loc v hv_norm
      (by rwa [hXt_lam]) hV hVW
    rw [hXt_lam] at h1
    have hVR : V * R * Vᴴ = V * Xt * Vᴴ - (t : ℂ) • 1 := by
      simp only [R, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, unitary_mul_conjTranspose hV]
    have hpt_sub : partialTranspose (V * R * Vᴴ) = partialTranspose (V * Xt * Vᴴ) - (t : ℂ) • 1 := by
      rw [hVR]; ext ⟨i, a⟩ ⟨j, b⟩
      by_cases h : (i, a) = (j, b)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp [partialTranspose]
      · simp only [partialTranspose, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          Matrix.of_apply, smul_eq_mul, h, ↓reduceIte, mul_zero, sub_zero]
        have h' : (i, b) ≠ (j, a) := fun h1 => h (Prod.ext (Prod.mk.inj h1).1 (Prod.mk.inj h1).2.symm)
        simp [h']
    rw [hpt_sub, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h1, sub_self]
  let UW := pureStatePTUnitary m n
  have hUW : UW ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ := pureStatePTUnitary_mem_unitaryGroup m n hmn
  have hUW1 : UWᴴ * UW = 1 := unitary_conjTranspose_mul hUW
  have hUW2 : UW * UWᴴ = 1 := unitary_mul_conjTranspose hUW
  let w_eig : Fin m × Fin n → ℝ := pureStatePTEigVal s
  have hW_diag : W = UW * Matrix.diagonal (fun p => (w_eig p : ℂ)) * UWᴴ :=
    pureStatePT_diagonalization hmn s
  let R' : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ := UWᴴ * R * UW
  have hR'_H : R'.IsHermitian := by
    have := isHermitian_conj_unitary' hR_H UWᴴ
    simpa [R', Matrix.conjTranspose_conjTranspose] using this
  have hR'_zero_diff : ∀ p q : Fin m × Fin n, w_eig p ≠ w_eig q → R' p q = 0 := by
    have hR'_comm : R' * Matrix.diagonal (fun p => (w_eig p : ℂ)) =
        Matrix.diagonal (fun p => (w_eig p : ℂ)) * R' := by
      calc R' * Matrix.diagonal (fun p => (w_eig p : ℂ))
          = UWᴴ * (R * (UW * Matrix.diagonal (fun p => (w_eig p : ℂ)) * UWᴴ)) * UW := by
              simp only [R', Matrix.mul_assoc, hUW1, Matrix.mul_one]
        _ = UWᴴ * (R * W) * UW := by rw [← hW_diag]
        _ = UWᴴ * (W * R) * UW := by rw [hRW]
        _ = (UWᴴ * UW) * Matrix.diagonal (fun p => (w_eig p : ℂ)) * R' := by
              rw [hW_diag]; simp only [R', Matrix.mul_assoc]
        _ = Matrix.diagonal (fun p => (w_eig p : ℂ)) * R' := by rw [hUW1, Matrix.one_mul]
    intro p q hpq
    have h := congr_fun (congr_fun hR'_comm p) q
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    have hne : (w_eig q : ℂ) - (w_eig p : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (Ne.symm hpq)
    exact (mul_eq_zero.mp (by
      have h' : R' p q * (w_eig q : ℂ) = (w_eig p : ℂ) * R' p q := h
      linear_combination h')).resolve_left hne
  have hscalar_eig : ∀ lam : ℝ, lam ≠ 0 →
      ∃ c : ℝ, ∀ p q : Fin m × Fin n, w_eig p = lam → w_eig q = lam →
        R' p q = if p = q then (c : ℂ) else 0 := by
    intro lam hlam
    refine step2_scalar_eigenspace hmn s hR_H hRW hcomm_R lam fun h2 => ?_
    obtain ⟨p0, q0, hp0q0⟩ := Fintype.exists_pair_of_one_lt_card (lt_of_lt_of_le (by norm_num) h2)
    exact ⟨p0, q0, hp0q0, pureStatePTUnitary_distinct_nonzero hmn hs0
      (fun h => hp0q0 (Subtype.ext h)) (p0.2.trans q0.2.symm) (p0.2.symm ▸ hlam)⟩
  have hs0_pos : 0 < s ⟨0, by omega⟩ := by
    by_contra hle
    have h0 : s ⟨0, by omega⟩ = 0 := le_antisymm (not_lt.mp hle) (hs0 _)
    have hall : ∀ i : Fin m, s i = 0 := fun i =>
      le_antisymm (h0 ▸ hs_anti (show (⟨0, by omega⟩ : Fin m) ≤ i from Nat.zero_le i.1)) (hs0 i)
    have : ∑ i : Fin m, s i ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by rw [hall i]; ring
    linarith
  have ht_le_00 : t ≤ (Xt (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨0, by omega⟩, ⟨0, by omega⟩)).re := by
    let p00 : Fin m × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
    have hray := lambdaMin_le_rayleigh (partialTranspose_isHermitian hXt) (stdBasis p00)
    have hnorm : ∑ p : Fin m × Fin n, ‖stdBasis p00 p‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single p00]
      · simp [stdBasis]
      · intro p _ hp; simp [stdBasis, hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hXt_lam, hnorm, mul_one] at hray
    have hquad : (star (stdBasis p00) ⬝ᵥ (partialTranspose Xt).mulVec (stdBasis p00)).re =
        (Xt p00 p00).re := by
      apply congrArg Complex.re
      simp only [dotProduct, Matrix.mulVec, stdBasis, partialTranspose, Matrix.of_apply,
        Pi.star_apply, p00]
      rw [Finset.sum_eq_single p00]
      · rw [Finset.sum_eq_single p00]
        · simp [p00]
        · intro q _ hq; simp [p00] at hq; simp [hq]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro q _ hq; simp [p00] at hq; simp [hq]
      · intro h; exact absurd (Finset.mem_univ _) h
    linarith
  have hR_psd : R.PosSemidef :=
    step2_R_posSemidef hm hmn hs_anti hs0 hs0_pos hXt ht_le_00 hXt_comm hantimono hR'_zero_diff
      (hscalar_eig (s ⟨0, by omega⟩ ^ 2) (sq_pos_of_pos hs0_pos).ne')
  have hR'_psd : R'.PosSemidef := by
    simpa [R', Matrix.conjTranspose_conjTranspose] using hR_psd.conjTranspose_mul_mul_same UW
  -- Build simultaneous eigenbasis `P := UW * V0` diagonalizing `W` (into `w_eig`) and `R`!
  let S0 := {p : Fin m × Fin n // w_eig p = 0}
  let R_ker_blk : Matrix S0 S0 ℂ := Matrix.of fun a b => R' a.1 b.1
  have hR_ker_blk_H : R_ker_blk.IsHermitian := by
    ext a b; simp only [R_ker_blk, Matrix.conjTranspose_apply, Matrix.of_apply]
    have h := congr_fun (congr_fun hR'_H.eq a.1) b.1
    simpa [Matrix.conjTranspose_apply] using h
  obtain ⟨U0, hU0_mem, hU0_eq⟩ : ∃ U0 : Matrix S0 S0 ℂ,
      U0 ∈ Matrix.unitaryGroup S0 ℂ ∧ U0 = (hR_ker_blk_H.eigenvectorUnitary : Matrix S0 S0 ℂ) :=
    ⟨hR_ker_blk_H.eigenvectorUnitary, hR_ker_blk_H.eigenvectorUnitary.2, rfl⟩
  let V0 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
    Matrix.of fun a b =>
      if ha : w_eig a = 0 then
        if hb : w_eig b = 0 then U0 ⟨a, ha⟩ ⟨b, hb⟩ else 0
      else if a = b then 1 else 0
  have hV0_mem : V0 ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext a b
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.one_apply]
    by_cases ha : w_eig a = 0
    · by_cases hb : w_eig b = 0
      · have hsum : ∑ c : Fin m × Fin n, V0 a c * star (V0 b c) =
            ∑ c : S0, U0 ⟨a, ha⟩ c * star (U0 ⟨b, hb⟩ c) := by
          rw [← Finset.sum_subset (Finset.filter_subset (fun c => w_eig c = 0) Finset.univ)]
          · symm
            refine Finset.sum_nbij (fun c : S0 => c.1)
              (fun c _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩)
              (fun c1 _ c2 _ h => Subtype.ext h)
              (fun c hc => ⟨⟨c, (Finset.mem_filter.mp hc).2⟩, Finset.mem_univ _, rfl⟩)
              (fun c _ => by simp [V0, ha, hb, c.2])
          · intro c _ hc; have hc' : w_eig c ≠ 0 := by simpa using hc
            simp [V0, ha, hc']
        rw [hsum]
        have hUU := congr_fun (congr_fun (unitary_mul_conjTranspose hU0_mem) ⟨a, ha⟩) ⟨b, hb⟩
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hUU
        rw [hUU]
        by_cases hab : a = b
        · subst hab; simp
        · have : (⟨a, ha⟩ : S0) ≠ ⟨b, hb⟩ := fun h => hab (congrArg Subtype.val h)
          simp [hab, this]
      · have hab : a ≠ b := fun h => hb (h ▸ ha)
        simp only [hab, ↓reduceIte]
        refine Finset.sum_eq_zero fun c _ => ?_
        by_cases hc : w_eig c = 0
        · have hbc : b ≠ c := fun h => hb (h ▸ hc); simp [V0, ha, hb, hc, hbc]
        · simp [V0, ha, hc]
    · by_cases hb : w_eig b = 0
      · have hab : a ≠ b := fun h => ha (h ▸ hb)
        simp only [hab, ↓reduceIte]
        refine Finset.sum_eq_zero fun c _ => ?_
        by_cases hc : w_eig c = 0
        · have hac : a ≠ c := fun h => ha (h ▸ hc); simp [V0, ha, hb, hc, hac]
        · simp [V0, hb, hc]
      · rw [Finset.sum_eq_single a]
        · by_cases hab : a = b
          · subst hab; simp [V0, ha]
          · simp [V0, ha, hb, hab, Ne.symm hab]
        · intro c _ hca; simp [V0, ha, Ne.symm hca]
        · intro h; exact absurd (Finset.mem_univ _) h
  let r_eig : Fin m × Fin n → ℝ := fun p =>
    if hp : w_eig p = 0 then hR_ker_blk_H.eigenvalues ⟨p, hp⟩ else (R' p p).re
  have hR'_diag_V0 : R' = V0 * Matrix.diagonal (fun p => (r_eig p : ℂ)) * V0ᴴ := by
    have hR_ker_spec : R_ker_blk = U0 * Matrix.diagonal (fun k => (hR_ker_blk_H.eigenvalues k : ℂ)) * U0ᴴ := by
      rw [hU0_eq]; simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hR_ker_blk_H.spectral_theorem
    ext a b
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases ha : w_eig a = 0
    · by_cases hb : w_eig b = 0
      · have h1 := congr_fun (congr_fun hR_ker_spec ⟨a, ha⟩) ⟨b, hb⟩
        simp only [R_ker_blk, Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply,
          Matrix.conjTranspose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte] at h1
        rw [h1]
        symm
        rw [← Finset.sum_subset (Finset.filter_subset (fun c => w_eig c = 0) Finset.univ)]
        · symm
          refine Finset.sum_nbij (fun c : S0 => c.1)
            (fun c _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩)
            (fun c1 _ c2 _ h => Subtype.ext h)
            (fun c hc => ⟨⟨c, (Finset.mem_filter.mp hc).2⟩, Finset.mem_univ _, rfl⟩)
            (fun c _ => by simp [V0, r_eig, ha, hb, c.2])
        · intro c _ hc; have hc' : w_eig c ≠ 0 := by simpa using hc
          simp [V0, ha, hc']
      · rw [hR'_zero_diff a b (ha.symm ▸ Ne.symm hb)]
        symm; refine Finset.sum_eq_zero fun c _ => ?_
        by_cases hc : w_eig c = 0
        · have hbc : b ≠ c := fun h => hb (h ▸ hc); simp [V0, ha, hb, hc, hbc]
        · simp [V0, ha, hc]
    · by_cases hb : w_eig b = 0
      · rw [hR'_zero_diff a b (hb.symm ▸ ha)]
        symm; refine Finset.sum_eq_zero fun c _ => ?_
        by_cases hc : w_eig c = 0
        · have hac : a ≠ c := fun h => ha (h ▸ hc); simp [V0, ha, hb, hc, hac]
        · simp [V0, hb, hc]
      · rw [Finset.sum_eq_single a]
        · by_cases hab : a = b
          · subst hab
            have him : (R' a a).im = 0 := by
              have := congrArg Complex.im (congr_fun (congr_fun hR'_H.eq a) a)
              simp [Matrix.conjTranspose_apply] at this; linarith
            simp only [V0, r_eig, ha, Matrix.of_apply, ↓reduceDIte, ↓reduceIte, one_mul, star_one, mul_one]
            exact Complex.ext rfl him
          · simp only [V0, ha, hb, Matrix.of_apply, ↓reduceDIte, hab, Ne.symm hab, ↓reduceIte,
              star_zero, mul_zero]
            by_cases hweq : w_eig a = w_eig b
            · obtain ⟨c, hc⟩ := hscalar_eig (w_eig a) ha
              rw [hc a b rfl hweq.symm, if_neg hab]
            · exact hR'_zero_diff a b hweq
        · intro c _ hca; simp [V0, ha, Ne.symm hca]
        · intro h; exact absurd (Finset.mem_univ _) h
  let P_sim := UW * V0
  have hP_sim_mem : P_sim ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ := Submonoid.mul_mem _ hUW hV0_mem
  have hW_P : W = P_sim * Matrix.diagonal (fun p => (w_eig p : ℂ)) * P_simᴴ := by
    have hV0_comm : V0 * Matrix.diagonal (fun p => (w_eig p : ℂ)) =
        Matrix.diagonal (fun p => (w_eig p : ℂ)) * V0 := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases ha : w_eig a = 0
      · by_cases hb : w_eig b = 0
        · simp [V0, ha, hb]
        · simp [V0, ha, hb]
      · by_cases hab : a = b
        · subst hab; simp [V0, ha, mul_comm]
        · simp [V0, ha, hab]
    rw [hW_diag]
    calc UW * Matrix.diagonal (fun p => (w_eig p : ℂ)) * UWᴴ
        = UW * (Matrix.diagonal (fun p => (w_eig p : ℂ)) * (V0 * V0ᴴ)) * UWᴴ := by
            rw [unitary_mul_conjTranspose hV0_mem, Matrix.mul_one]
      _ = UW * ((Matrix.diagonal (fun p => (w_eig p : ℂ)) * V0) * V0ᴴ) * UWᴴ := by
            simp only [Matrix.mul_assoc]
      _ = UW * ((V0 * Matrix.diagonal (fun p => (w_eig p : ℂ))) * V0ᴴ) * UWᴴ := by
            rw [← hV0_comm]
      _ = P_sim * Matrix.diagonal (fun p => (w_eig p : ℂ)) * P_simᴴ := by
            simp only [P_sim, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hXt_P : Xt = P_sim * Matrix.diagonal (fun p => ((r_eig p + t : ℝ) : ℂ)) * P_simᴴ := by
    have hR_eq : R = P_sim * Matrix.diagonal (fun p => (r_eig p : ℂ)) * P_simᴴ := by
      calc R = (UW * UWᴴ) * R * (UW * UWᴴ) := by rw [hUW2, Matrix.one_mul, Matrix.mul_one]
        _ = UW * R' * UWᴴ := by simp only [R', Matrix.mul_assoc]
        _ = P_sim * Matrix.diagonal (fun p => (r_eig p : ℂ)) * P_simᴴ := by
              rw [hR'_diag_V0]; simp only [P_sim, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have ht1 : (t : ℂ) • (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) =
        P_sim * Matrix.diagonal (fun _ => (t : ℂ)) * P_simᴴ := by
      have hd : Matrix.diagonal (fun _ : Fin m × Fin n => (t : ℂ)) = (t : ℂ) • 1 := by
        ext a b; by_cases h : a = b <;> simp [h]
      rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, unitary_mul_conjTranspose hP_sim_mem]
    calc Xt = R + (t : ℂ) • 1 := by simp [R]
      _ = P_sim * (Matrix.diagonal (fun p => (r_eig p : ℂ)) + Matrix.diagonal (fun _ => (t : ℂ))) * P_simᴴ := by
            rw [hR_eq, ht1, Matrix.mul_add, Matrix.add_mul]
      _ = P_sim * Matrix.diagonal (fun p => ((r_eig p + t : ℝ) : ℂ)) * P_simᴴ := by
            congr 2; ext a b; by_cases h : a = b <;> simp [h]
  have hanti_r : ∀ p q : Fin m × Fin n, (w_eig p - w_eig q) * (r_eig p - r_eig q) ≤ 0 := fun p q => by
    have h := hantimono P_sim w_eig (fun k => r_eig k + t) hP_sim_mem hW_P hXt_P p q
    linarith
  -- Split `R' = R'_act + R'_ker`, `R = R_act + R_ker`
  let R'_act : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
    Matrix.of fun p q => if w_eig p ≠ 0 ∧ w_eig q ≠ 0 then R' p q else 0
  let R'_ker : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
    Matrix.of fun p q => if w_eig p = 0 ∧ w_eig q = 0 then R' p q else 0
  have hR'_split : R' = R'_act + R'_ker := by
    ext p q
    simp only [R'_act, R'_ker, Matrix.add_apply, Matrix.of_apply]
    by_cases hp : w_eig p = 0 <;> by_cases hq : w_eig q = 0
    · simp [hp, hq]
    · rw [hR'_zero_diff p q (hp.symm ▸ Ne.symm hq)]; simp [hp, hq]
    · rw [hR'_zero_diff p q (hq.symm ▸ hp)]; simp [hp, hq]
    · simp [hp, hq]
  have hR_split : R = UW * R'_act * UWᴴ + UW * R'_ker * UWᴴ := by
    calc R = (UW * UWᴴ) * R * (UW * UWᴴ) := by rw [hUW2, Matrix.one_mul, Matrix.mul_one]
      _ = UW * (R'_act + R'_ker) * UWᴴ := by rw [← hR'_split]; simp only [R', Matrix.mul_assoc]
      _ = UW * R'_act * UWᴴ + UW * R'_ker * UWᴴ := by rw [Matrix.mul_add, Matrix.add_mul]
  -- Check `((UW * R'_ker * UWᴴ)^Γ *ᵥ v) (i, i) = 0` for `0 < s i`!
  have hker_on_act : ∀ i : Fin m, 0 < s i →
      ((partialTranspose (UW * R'_ker * UWᴴ)).mulVec v) (i, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩) = 0 := by
    intro i hsi
    simp only [partialTranspose, Matrix.mulVec, dotProduct, Matrix.of_apply, v, schmidtVec,
      Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases hjb : j.1 = b.1
    · by_cases hsj : 0 < s j
      · -- `(i, b)` has `w_eig (i, b) ≠ 0`, so `UW (i, b) r = 0` for every `r` with `w_eig r = 0`!
        have hib_ne : w_eig (i, b) ≠ 0 := by
          have hb_lt : b.1 < m := hjb ▸ j.2
          have hb_eq : (⟨b.1, hb_lt⟩ : Fin m) = j := Fin.ext hjb.symm
          simp only [w_eig, pureStatePTEigVal, hb_lt, ↓reduceDIte, hb_eq]
          split_ifs
          · exact (sq_pos_of_pos hsi).ne'
          · exact (mul_pos hsi hsj).ne'
          · exact neg_ne_zero.mpr (mul_pos hsi hsj).ne'
        have hUW_zero : ∀ r : Fin m × Fin n, w_eig r = 0 → UW (i, b) r = 0 := by
          rintro ⟨r1, r2⟩ hr0
          have hb_lt : b.1 < m := hjb ▸ j.2
          have hsb : 0 < s ⟨b.1, hb_lt⟩ := by convert hsj using 1; exact congrArg s (Fin.ext hjb.symm)
          have hne_pair : (i, b) ≠ (r1, r2) := fun h => hib_ne (h.symm ▸ hr0)
          have hne_swap : ¬(i.1 = r2.1 ∧ b.1 = r1.1) := by
            rintro ⟨h1, h2⟩
            have hr2 : r2.1 < m := h1 ▸ i.2
            have hr2_eq : (⟨r2.1, hr2⟩ : Fin m) = i := Fin.ext h1.symm
            have hr1_eq : r1 = ⟨b.1, hb_lt⟩ := Fin.ext h2.symm
            simp only [w_eig, pureStatePTEigVal, hr2, ↓reduceDIte, hr1_eq, hr2_eq] at hr0
            split_ifs at hr0
            · linarith [sq_pos_of_pos hsb]
            · linarith [mul_pos hsb hsi]
            · linarith [mul_pos hsb hsi]
          simp only [UW, pureStatePTUnitary, Matrix.of_apply, hne_pair, hne_swap, or_self, ↓reduceIte]
          split_ifs <;> rfl
        have hentry0 : (UW * R'_ker * UWᴴ) (i, b) (j, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩) = 0 := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
          refine Finset.sum_eq_zero fun q _ => mul_eq_zero_of_left (Finset.sum_eq_zero fun r _ => ?_) _
          by_cases hr : w_eig r = 0
          · rw [hUW_zero r hr, zero_mul]
          · simp [R'_ker, hr]
        rw [hentry0, zero_mul]
      · have hj0 : s j = 0 := le_antisymm (not_lt.mp hsj) (hs0 j)
        simp [hj0]
    · simp [hjb]
  -- Apply Step 3 to `R'_act`!
  have hact_res := step3_active_block_separable hmn hs0 (R'_act := R'_act)
    (fun p q => by
      simp only [R'_act, Matrix.of_apply]
      by_cases hpq : p = q
      · subst hpq
        by_cases hp : pureStatePTEigVal s p ≠ 0
        · have hpw : w_eig p ≠ 0 := hp
          simp [hp, hpw]
          have him : (R' p p).im = 0 := by
            have := congrArg Complex.im (congr_fun (congr_fun hR'_H.eq p) p)
            simp [Matrix.conjTranspose_apply] at this; linarith
          exact Complex.ext rfl (by simp [him])
        · have hpw : ¬(w_eig p ≠ 0) := hp
          simp [hp, hpw]
      · simp only [hpq, false_and, ↓reduceIte]
        by_cases h1 : w_eig p ≠ 0 ∧ w_eig q ≠ 0
        · rw [if_pos h1]
          by_cases hweq : w_eig p = w_eig q
          · obtain ⟨c, hc⟩ := hscalar_eig (w_eig p) h1.1
            rw [hc p q rfl hweq.symm, if_neg hpq]
          · exact hR'_zero_diff p q hweq
        · simp [h1])
    (fun p => by
      simp only [R'_act, Matrix.of_apply]
      split_ifs
      · have hdiag := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hR'_psd).2 (stdBasis p)
        have hquad : star (stdBasis p) ⬝ᵥ R'.mulVec (stdBasis p) = R' p p := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
          rw [Finset.sum_eq_single p]
          · rw [Finset.sum_eq_single p]
            · simp [stdBasis]
            · intro r _ hr; simp [stdBasis, hr]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro r _ hr; simp [stdBasis, hr]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hquad, Complex.le_def] at hdiag; exact hdiag.1
      · simp)
    (fun i j hij hsi hsj => by
      let ij : Fin m × Fin n := (i, ⟨j.1, lt_of_lt_of_le j.2 hmn⟩)
      let ji : Fin m × Fin n := (j, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩)
      have hwij : w_eig ij = s i * s j := by
        simp [w_eig, pureStatePTEigVal, ij, j.2, show i.1 ≠ j.1 by omega, (hij : i.1 < j.1)]
      have hwji : w_eig ji = -(s i * s j) := by
        have hnot : ¬(j.1 < i.1) := by omega
        simp [w_eig, pureStatePTEigVal, ji, i.2, show j.1 ≠ i.1 by omega, hnot, mul_comm]
      have hwij_ne : w_eig ij ≠ 0 := by rw [hwij]; exact (mul_pos hsi hsj).ne'
      have hwji_ne : w_eig ji ≠ 0 := by rw [hwji]; exact neg_ne_zero.mpr (mul_pos hsi hsj).ne'
      have hanti := hanti_r ij ji
      have hrij : r_eig ij = (R' ij ij).re := by dsimp only [r_eig]; rw [dif_neg hwij_ne]
      have hrji : r_eig ji = (R' ji ji).re := by dsimp only [r_eig]; rw [dif_neg hwji_ne]
      rw [hwij, hwji, hrij, hrji] at hanti
      change (R'_act ij ij).re ≤ (R'_act ji ji).re
      have hact_ij : R'_act ij ij = R' ij ij := by dsimp only [R'_act]; rw [Matrix.of_apply, if_pos ⟨hwij_ne, hwij_ne⟩]
      have hact_ji : R'_act ji ji = R' ji ji := by dsimp only [R'_act]; rw [Matrix.of_apply, if_pos ⟨hwji_ne, hwji_ne⟩]
      rw [hact_ij, hact_ji]
      nlinarith [mul_pos hsi hsj])
    (fun i hsi => by
      have hR0 := hcomm_R 1 (Submonoid.one_mem _) (by simp)
      simp only [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] at hR0
      rw [hR_split, partialTranspose_add, Matrix.add_mulVec] at hR0
      have hi := congr_fun hR0 (i, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩)
      simp only [Pi.add_apply, Pi.zero_apply, hker_on_act i hsi, add_zero] at hi
      exact hi)
  -- Apply Step 4 to `R'_ker`!
  have hker_sep : IsSeparable (partialTranspose (UW * R'_ker * UWᴴ)) :=
    step4_kernel_block_separable hm hmn hs0 hs0_pos hR_psd hRW hcomm_R
      (fun p q => rfl)
      (fun d_k ⟨k, hk⟩ => by
        have hwk : w_eig k.1 = 0 := k.2
        have hrk : r_eig k.1 = d_k := by dsimp only [r_eig]; rw [dif_pos hwk]; exact hk.symm
        refine ⟨fun i hsi => ?_, fun i j hij hsi hsj => ?_⟩
        · let ii : Fin m × Fin n := (i, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩)
          have hwii : w_eig ii = s i ^ 2 := by simp [w_eig, pureStatePTEigVal, ii, i.2]
          have hwii_ne : w_eig ii ≠ 0 := by rw [hwii]; exact (sq_pos_of_pos hsi).ne'
          have hanti := hanti_r ii k.1
          have hrii : r_eig ii = (R' ii ii).re := by dsimp only [r_eig]; rw [dif_neg hwii_ne]
          rw [hwii, hwk, hrii, hrk] at hanti
          change (R' ii ii).re ≤ d_k
          nlinarith [sq_pos_of_pos hsi]
        · let ij : Fin m × Fin n := (i, ⟨j.1, lt_of_lt_of_le j.2 hmn⟩)
          let ji : Fin m × Fin n := (j, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩)
          have hwij : w_eig ij = s i * s j := by
            simp [w_eig, pureStatePTEigVal, ij, j.2, show i.1 ≠ j.1 by omega, (hij : i.1 < j.1)]
          have hwji : w_eig ji = -(s i * s j) := by
            have hnot : ¬(j.1 < i.1) := by omega
            simp [w_eig, pureStatePTEigVal, ji, i.2, show j.1 ≠ i.1 by omega, hnot, mul_comm]
          have hwij_ne : w_eig ij ≠ 0 := by rw [hwij]; exact (mul_pos hsi hsj).ne'
          have hwji_ne : w_eig ji ≠ 0 := by rw [hwji]; exact neg_ne_zero.mpr (mul_pos hsi hsj).ne'
          have h1 := hanti_r ij k.1
          have h2 := hanti_r ji k.1
          have hrij : r_eig ij = (R' ij ij).re := by dsimp only [r_eig]; rw [dif_neg hwij_ne]
          have hrji : r_eig ji = (R' ji ji).re := by dsimp only [r_eig]; rw [dif_neg hwji_ne]
          rw [hwij, hwk, hrij, hrk] at h1
          rw [hwji, hwk, hrji, hrk] at h2
          exact ⟨by change (R' ij ij).re ≤ d_k; nlinarith [mul_pos hsi hsj],
                 by change d_k ≤ (R' ji ji).re; nlinarith [mul_pos hsi hsj]⟩)
      (fun i hsi => by
        have h := hact_res.2 i hsi
        let ii : Fin m × Fin n := (i, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩)
        have hii_ne : w_eig ii ≠ 0 := by
          simp [w_eig, pureStatePTEigVal, ii, i.2, (sq_pos_of_pos hsi).ne']
        have hact_ii : R'_act ii ii = R' ii ii := by
          dsimp only [R'_act]; rw [Matrix.of_apply, if_pos ⟨hii_ne, hii_ne⟩]
        change (R'_act ii ii).re = _ at h
        rw [hact_ii] at h
        change (R' ii ii).re = _
        rw [h]
        congr 1
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hsj : 0 < s j := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
          have hlt : i < j := (Finset.mem_filter.mp hj).2
          let ij : Fin m × Fin n := (i, ⟨j.1, lt_of_lt_of_le j.2 hmn⟩)
          let ji : Fin m × Fin n := (j, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩)
          have hwij : w_eig ij ≠ 0 := by
            simp [w_eig, pureStatePTEigVal, ij, j.2, show i.1 ≠ j.1 by omega, (hlt : i.1 < j.1), (mul_pos hsi hsj).ne']
          have hwji : w_eig ji ≠ 0 := by
            have hnot : ¬(j.1 < i.1) := by omega
            simp [w_eig, pureStatePTEigVal, ji, i.2, show j.1 ≠ i.1 by omega, hnot, (mul_pos hsj hsi).ne']
          have h1 : R'_act ij ij = R' ij ij := by dsimp only [R'_act]; rw [Matrix.of_apply, if_pos ⟨hwij, hwij⟩]
          have h2 : R'_act ji ji = R' ji ji := by dsimp only [R'_act]; rw [Matrix.of_apply, if_pos ⟨hwji, hwji⟩]
          change ((R'_act ji ji).re - (R'_act ij ij).re) / 2 * (s j / s i) =
            ((R' ji ji).re - (R' ij ij).re) / 2 * (s j / s i)
          rw [h1, h2]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hsj : 0 < s j := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
          have hlt : j < i := (Finset.mem_filter.mp hj).2
          let ij : Fin m × Fin n := (i, ⟨j.1, lt_of_lt_of_le j.2 hmn⟩)
          let ji : Fin m × Fin n := (j, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩)
          have hwij : w_eig ij ≠ 0 := by
            have hnot : ¬(i.1 < j.1) := by omega
            simp [w_eig, pureStatePTEigVal, ij, j.2, show i.1 ≠ j.1 by omega, hnot, (mul_pos hsi hsj).ne']
          have hwji : w_eig ji ≠ 0 := by
            simp [w_eig, pureStatePTEigVal, ji, i.2, show j.1 ≠ i.1 by omega, (hlt : j.1 < i.1), (mul_pos hsj hsi).ne']
          have h1 : R'_act ij ij = R' ij ij := by dsimp only [R'_act]; rw [Matrix.of_apply, if_pos ⟨hwij, hwij⟩]
          have h2 : R'_act ji ji = R' ji ji := by dsimp only [R'_act]; rw [Matrix.of_apply, if_pos ⟨hwji, hwji⟩]
          change ((R'_act ij ij).re - (R'_act ji ji).re) / 2 * (s j / s i) =
            ((R' ij ij).re - (R' ji ji).re) / 2 * (s j / s i)
          rw [h1, h2])
  -- Combine Step 3 & Step 4: `H = H_act + H_ker ∈ SEP`, hence `R = H^Γ ∈ SEP`!
  have hH_sep : IsSeparable (partialTranspose R) := by
    rw [hR_split, partialTranspose_add]
    exact isSeparable_add hact_res.1 hker_sep
  simpa [R, partialTranspose_involutive] using isSeparable_partialTranspose hH_sep

/-- **Theorem 4 (`thm:orbit`), Corollary (Singular-PT `APPT_{m,n}` States are Separable):**
    Every `ρ ∈ APPT_{m,n}` (`2 ≤ m ≤ n`) with `λ_min(ρ^Γ) = 0` is separable. -/
theorem cor_appt_singular_pt_separable {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    {ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hρ_dm : IsDensityMatrix ρ) (hρ_appt : IsAbsPPT ρ)
    (hmin0 : haveI : Nonempty (Fin m × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩;
      lambdaMin (partialTranspose_isHermitian hρ_dm.1.isHermitian) = 0) :
    IsSeparable ρ := by
  haveI : Nonempty (Fin m × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have hloc : IsOrbitLocalMin (by omega) (by omega) ρ hρ_dm.1.isHermitian := by
    refine ⟨1, by norm_num, fun U hU _ => ?_⟩
    rw [hmin0]
    exact (posSemidef_iff_lambdaMin_nonneg
      (partialTranspose_isHermitian (isHermitian_conj_unitary' hρ_dm.1.isHermitian U))).mp (hρ_appt U hU)
  have hsep := thm_orbit_local_min_separable hm hmn hρ_dm.1.isHermitian hloc
  simpa [hmin0] using hsep

end ComplementAndTheorem4

end InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBounds
