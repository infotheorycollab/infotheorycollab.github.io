import InfoTheory.PaperProofs.IdentificationEntropySupport.QuantumModel
import InfoTheory.PaperProofs.IdentificationEntropySupport.ClassicalModel
import InfoTheory.PaperProofs.IdentificationEntropySupport.Converse

/-!
# Regularization, Relative Entropy, and Second-Moment Bounds (Section IV-A)

Formalizes Section IV-A of `main.tex`:
1. Elementary scalar inequalities for Hellinger distance, KL divergence, and log-ratio variance.
2. Classical regularization by mixing with `m⁻⁴` of the coordinate uniform mixture, with
   pointwise-clamped densities, distance perturbation `≤ √(2 m⁻⁴)`, eqs. (6)–(7), and
   multiplicative transfer `(1 - m⁻⁴)⁻ⁿ ≤ exp(2 s / m³)`.
3. Quantum regularization by mixing with `m⁻⁴` of the maximally mixed state `I_d / d`,
   matrix logarithm `posDefLog`, distance perturbation `≤ √(2 m⁻⁴)`, eqs. (6)–(7) via
   eigenbasis weights `|⟨u_a, v_b⟩|²`, and Loewner-order multiplicative transfer.
-/

open scoped BigOperators Matrix ComplexOrder ENNReal
open MeasureTheory

namespace InfoTheory.PaperProofs.IdentificationEntropy

section ScalarInequalities

/-- Scalar inequality `(√u - √v)² ≤ |u - v|` for `u, v ≥ 0`. -/
lemma sq_sub_sqrt_le_abs_sub {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (Real.sqrt u - Real.sqrt v) ^ 2 ≤ |u - v| := by
  have h1 : (Real.sqrt u - Real.sqrt v) * (Real.sqrt u + Real.sqrt v) = u - v := by
    have : (Real.sqrt u - Real.sqrt v) * (Real.sqrt u + Real.sqrt v) =
        Real.sqrt u ^ 2 - Real.sqrt v ^ 2 := by ring
    rw [this, Real.sq_sqrt hu, Real.sq_sqrt hv]
  have h2 : |Real.sqrt u - Real.sqrt v| ≤ Real.sqrt u + Real.sqrt v := by
    rw [abs_le]
    constructor <;> linarith [Real.sqrt_nonneg u, Real.sqrt_nonneg v]
  calc
    (Real.sqrt u - Real.sqrt v) ^ 2
      = |Real.sqrt u - Real.sqrt v| * |Real.sqrt u - Real.sqrt v| := by
          rw [← sq_abs, sq]
    _ ≤ |Real.sqrt u - Real.sqrt v| * (Real.sqrt u + Real.sqrt v) :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ = |(Real.sqrt u - Real.sqrt v) * (Real.sqrt u + Real.sqrt v)| := by
          rw [abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v))]
    _ = |u - v| := by rw [h1]

/-- Scalar KL–Hellinger inequality: for `a, b > 0`, `a (log a - log b) ≥ 2 a - 2 √(a b)`. -/
lemma scalar_kl_ge_hellinger {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 * a - 2 * Real.sqrt (a * b) ≤ a * (Real.log a - Real.log b) := by
  have hr : 0 < Real.sqrt (b / a) := Real.sqrt_pos.mpr (div_pos hb ha)
  have hlog := Real.log_le_sub_one_of_pos hr
  have hlog_eq : Real.log (Real.sqrt (b / a)) = (Real.log b - Real.log a) / 2 := by
    rw [Real.log_sqrt (div_nonneg hb.le ha.le), Real.log_div hb.ne' ha.ne']
  rw [hlog_eq] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ 2 * a)
  have hsqrt_mul : a * Real.sqrt (b / a) = Real.sqrt (a * b) := by
    calc
      a * Real.sqrt (b / a) = Real.sqrt (a ^ 2) * Real.sqrt (b / a) := by rw [Real.sqrt_sq ha.le]
      _ = Real.sqrt (a ^ 2 * (b / a)) := (Real.sqrt_mul (sq_nonneg a) _).symm
      _ = Real.sqrt (a * b) := by congr 1; field_simp [ha.ne']
  nlinarith

/-- Scalar log-ratio variance bound: if `a, b > 0`, `|log a| ≤ M`, `|log b| ≤ M` with `M ≥ 1`,
then `a * (log a - log b)² ≤ 16 * M² * (√a - √b)²`. -/
lemma scalar_var_le_hellinger {a b M : ℝ} (ha : 0 < a) (hb : 0 < b) (hM : 1 ≤ M)
    (hMa : |Real.log a| ≤ M) (hMb : |Real.log b| ≤ M) :
    a * (Real.log a - Real.log b) ^ 2 ≤ 16 * M ^ 2 * (Real.sqrt a - Real.sqrt b) ^ 2 := by
  set r : ℝ := Real.sqrt (b / a)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hb ha)
  have hlog_eq : Real.log b - Real.log a = 2 * Real.log r := by
    simp only [r]
    rw [Real.log_sqrt (div_nonneg hb.le ha.le), Real.log_div hb.ne' ha.ne']
    ring
  have hlog_bound : |Real.log b - Real.log a| ≤ 2 * M := by
    calc
      |Real.log b - Real.log a| ≤ |Real.log b| + |Real.log a| := abs_sub _ _
      _ ≤ M + M := add_le_add hMb hMa
      _ = 2 * M := by ring
  -- Show `|Real.log b - Real.log a| ≤ 4 * M * |1 - r|`.
  have hkey : |Real.log b - Real.log a| ≤ 4 * M * |1 - r| := by
    by_cases hr_lo : r < 1 / 2
    · have h1r : 1 / 2 ≤ |1 - r| := by rw [abs_of_nonneg (by linarith)]; linarith
      nlinarith
    · push_neg at hr_lo
      by_cases hr_hi : 2 < r
      · have h1r : 1 ≤ |1 - r| := by rw [abs_of_neg (by linarith)]; linarith
        nlinarith
      · push_neg at hr_hi
        rw [hlog_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        by_cases hr1 : 1 ≤ r
        · have h1 : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr_pos
          have h2 : 0 ≤ Real.log r := Real.log_nonneg hr1
          rw [abs_of_nonneg h2, abs_of_nonpos (by linarith : 1 - r ≤ 0)]
          nlinarith
        · push_neg at hr1
          have hinv : Real.log r⁻¹ ≤ r⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hr_pos)
          rw [Real.log_inv] at hinv
          have hneg : Real.log r ≤ 0 := Real.log_nonpos hr_pos.le hr1.le
          have hrinv : r⁻¹ - 1 ≤ 2 * (1 - r) := by
            have hmul : (r⁻¹ - 1) * r = 1 - r := by field_simp [hr_pos.ne']
            nlinarith
          rw [abs_of_nonpos hneg, abs_of_nonneg (by linarith : 0 ≤ 1 - r)]
          nlinarith
  have hsq : (Real.log a - Real.log b) ^ 2 ≤ (4 * M * |1 - r|) ^ 2 := by
    have h1 : |Real.log a - Real.log b| = |Real.log b - Real.log a| := abs_sub_comm _ _
    have h2 : (Real.log a - Real.log b) ^ 2 = |Real.log b - Real.log a| ^ 2 := by
      rw [← h1, sq_abs]
    rw [h2]
    exact pow_le_pow_left₀ (abs_nonneg _) hkey 2
  have hmul_sq : a * (1 - r) ^ 2 = (Real.sqrt a - Real.sqrt b) ^ 2 := by
    have hsqrt_ar : Real.sqrt a * r = Real.sqrt b := by
      simp only [r]
      rw [← Real.sqrt_mul ha.le, mul_div_cancel₀ _ ha.ne']
    calc
      a * (1 - r) ^ 2 = (Real.sqrt a * (1 - r)) ^ 2 := by rw [mul_pow, Real.sq_sqrt ha.le]
      _ = (Real.sqrt a - Real.sqrt a * r) ^ 2 := by ring
      _ = (Real.sqrt a - Real.sqrt b) ^ 2 := by rw [hsqrt_ar]
  calc
    a * (Real.log a - Real.log b) ^ 2
      ≤ a * (4 * M * |1 - r|) ^ 2 := mul_le_mul_of_nonneg_left hsq ha.le
    _ = 16 * M ^ 2 * (a * (1 - r) ^ 2) := by rw [mul_pow, sq_abs]; ring
    _ = 16 * M ^ 2 * (Real.sqrt a - Real.sqrt b) ^ 2 := by rw [hmul_sq]

/-- Multiplicative transfer bound (eq. (5) in `main.tex`):
for `m ≥ 2` and `m = n / s`, `((1 - m⁻⁴) ^ n)⁻¹ ≤ exp (2 * s / m³)`. -/
lemma transfer_factor_le {n : ℕ} {s m : ℝ} (hs : 0 < s) (hm : 2 ≤ m) (hmn : m = (n : ℝ) / s) :
    ((1 - m ^ (-4 : ℝ)) ^ n)⁻¹ ≤ Real.exp (2 * s / m ^ 3) := by
  have hm_pos : 0 < m := by linarith
  have hm4_eq : m ^ (-4 : ℝ) = (m ^ 4)⁻¹ := by
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hm_pos.le, Real.rpow_natCast]
  rw [hm4_eq]
  have hu0 : 0 ≤ (m ^ 4)⁻¹ := by positivity
  have hu1 : (m ^ 4)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (pow_pos hm_pos 4) (by norm_num)]
    have : (2 : ℝ) ^ 4 ≤ m ^ 4 := pow_le_pow_left₀ (by norm_num) hm 4
    linarith
  have h1 := exp_neg_two_mul_le_one_sub hu0 hu1
  have hpow : Real.exp (-(2 * s / m ^ 3)) ≤ (1 - (m ^ 4)⁻¹) ^ n := by
    calc
      Real.exp (-(2 * s / m ^ 3))
        = Real.exp ((n : ℝ) * (-2 * (m ^ 4)⁻¹)) := by
            congr 1
            have hn_eq : (n : ℝ) = m * s := by rw [hmn]; field_simp [hs.ne']
            rw [hn_eq]; field_simp [hm_pos.ne']
      _ = (Real.exp (-2 * (m ^ 4)⁻¹)) ^ n := by rw [Real.exp_nat_mul]
      _ ≤ (1 - (m ^ 4)⁻¹) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le h1 n
  have hpos_rhs : 0 < (1 - (m ^ 4)⁻¹) ^ n := pow_pos (by linarith) n
  rw [inv_le_comm₀ hpos_rhs (Real.exp_pos _), ← Real.exp_neg]
  exact hpow

end ScalarInequalities

section QuantumRegularization

/-- Maximally mixed density matrix `I_d / d` for `d > 0`. -/
noncomputable def maxMixed (d : ℕ) (hd : 0 < d) : DensityMatrix d where
  mat := ((1 / (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
  posSemidef := by
    have h1 : (1 : Matrix (Fin d) (Fin d) ℂ).PosSemidef := Matrix.PosSemidef.one
    have hd_nn : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
    simpa using h1.smul (by exact_mod_cast hd_nn : (0 : ℂ) ≤ ((1 / (d : ℝ) : ℝ) : ℂ))
  trace_one := by
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    simp [smul_eq_mul, hd0]

/-- Regularized quantum state `(1 - α) ρ + α (I_d / d)`. -/
noncomputable def regQuantumState {d : ℕ} (hd : 0 < d) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (ρ : DensityMatrix d) : DensityMatrix d where
  mat := (((1 - α : ℝ) : ℂ) • ρ.mat) + (((α : ℝ) : ℂ) • (maxMixed d hd).mat)
  posSemidef := by
    have h1 : (((1 - α : ℝ) : ℂ) • ρ.mat).PosSemidef :=
      ρ.posSemidef.smul (by exact_mod_cast (by linarith : (0 : ℝ) ≤ 1 - α))
    have h2 : (((α : ℝ) : ℂ) • (maxMixed d hd).mat).PosSemidef :=
      (maxMixed d hd).posSemidef.smul (by exact_mod_cast hα0)
    exact h1.add h2
  trace_one := by
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ρ.trace_one,
      (maxMixed d hd).trace_one]
    simp only [smul_eq_mul, mul_one, ← Complex.ofReal_add]
    norm_num

/-- Every eigenvalue of `regQuantumState` is at least `α / d` and at most `1`. -/
lemma regQuantumState_eigenvalues_bounds {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ρ : DensityMatrix d) (i : Fin d) :
    α / (d : ℝ) ≤ (regQuantumState hd α hα0.le hα1 ρ).posSemidef.isHermitian.eigenvalues i ∧
    (regQuantumState hd α hα0.le hα1 ρ).posSemidef.isHermitian.eigenvalues i ≤ 1 := by
  set σ := regQuantumState hd α hα0.le hα1 ρ
  set hσ := σ.posSemidef.isHermitian
  set v : Fin d → ℂ := fun k => (hσ.eigenvectorBasis i : EuclideanSpace ℂ (Fin d)) k
  have hv_norm : ∑ k : Fin d, ‖v k‖ ^ 2 = 1 := by
    have h1 := hσ.eigenvectorBasis.orthonormal.1 i
    rw [EuclideanSpace.norm_eq] at h1
    have hsq := congrArg (· ^ 2) h1
    rw [Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _)] at hsq
    simpa [v] using hsq
  -- Rayleigh quotient `dotProduct (star v) (σ.mat *ᵥ v) = eigenvalues i`.
  have hray : (dotProduct (star v) (σ.mat.mulVec v)).re = hσ.eigenvalues i := by
    have heig : σ.mat.mulVec v = (hσ.eigenvalues i : ℂ) • v := hσ.mulVec_eigenvectorBasis i
    rw [heig, dotProduct_smul, smul_eq_mul]
    have hvv : dotProduct (star v) v = 1 := by
      simp only [dotProduct, Pi.star_apply]
      have hsum : ∑ k : Fin d, star (v k) * v k = ∑ k : Fin d, ((‖v k‖ ^ 2 : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsum, ← Complex.ofReal_sum, hv_norm]
      simp
    rw [hvv, mul_one, Complex.ofReal_re]
  constructor
  · -- Lower bound: `σ.mat - (α / d) • 1 = (1 - α) • ρ.mat` is PSD!
    have hsub_psd : (σ.mat - (((α / (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))).PosSemidef := by
      have heq : σ.mat - (((α / (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) =
          (((1 - α : ℝ) : ℂ) • ρ.mat) := by
        simp only [σ, regQuantumState, maxMixed, smul_smul, ← Complex.ofReal_mul]
        have : α * (1 / (d : ℝ)) = α / (d : ℝ) := by ring
        rw [this]; abel
      rw [heq]
      exact ρ.posSemidef.smul (by exact_mod_cast (by linarith : (0 : ℝ) ≤ 1 - α))
    have hq : 0 ≤ dotProduct (star v) ((σ.mat - (((α / (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))).mulVec v) := by
      have hq' := hsub_psd.2 (Finsupp.equivFunOnFinite.symm v)
      have heq_dot : dotProduct (star v) ((σ.mat - (((α / (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))).mulVec v) =
          ∑ x, ∑ x_1, (starRingEnd ℂ) (v x) * (σ.mat x x_1 - ((α / (d : ℝ) : ℝ) : ℂ) * (1 : Matrix (Fin d) (Fin d) ℂ) x x_1) * v x_1 := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc,
          Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.star_def]
      rw [heq_dot]
      simpa [Finsupp.sum_fintype, mul_assoc] using hq'
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul] at hq
    have hvv : dotProduct (star v) v = 1 := by
      simp only [dotProduct, Pi.star_apply]
      have hsum : ∑ k : Fin d, star (v k) * v k = ∑ k : Fin d, ((‖v k‖ ^ 2 : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsum, ← Complex.ofReal_sum, hv_norm]; simp
    rw [hvv, mul_one] at hq
    have hre : 0 ≤ (dotProduct (star v) (σ.mat.mulVec v) - ((α / (d : ℝ) : ℝ) : ℂ)).re :=
      (Complex.le_def.mp hq).1
    simp only [Complex.sub_re, Complex.ofReal_re, hray] at hre
    linarith
  · -- Upper bound: every eigenvalue is `≤ ∑ j, eigenvalues j = Tr(σ) = 1`.
    have hsum : ∑ j : Fin d, hσ.eigenvalues j = 1 := by
      have htr := hσ.trace_eq_sum_eigenvalues
      rw [σ.trace_one] at htr
      have := congrArg Complex.re htr
      simpa using this.symm
    have hle : hσ.eigenvalues i ≤ ∑ j : Fin d, hσ.eigenvalues j :=
      Finset.single_le_sum (fun j _ => σ.posSemidef.eigenvalues_nonneg j) (Finset.mem_univ i)
    linarith

/-- Matrix logarithm `log A = U * diag(log λ_i) * Uᴴ` for a positive definite matrix `A`. -/
noncomputable def posDefLog {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) :
    Matrix (Fin d) (Fin d) ℂ :=
  (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
    Matrix.diagonal (fun i => ((Real.log (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) *
    (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ

lemma posDefLog_isHermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) :
    (posDefLog hA).IsHermitian := by
  unfold posDefLog
  set U : Matrix (Fin d) (Fin d) ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  set D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun i => ((Real.log (hA.isHermitian.eigenvalues i) : ℝ) : ℂ))
  have hD : Dᴴ = D := by
    ext i j
    by_cases h : i = j
    · subst h; simp [D]
    · simp [D, h, Ne.symm h]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hD, Matrix.mul_assoc]

/-- Quantum relative entropy `D(σ ‖ τ) = Re Tr(σ (log σ - log τ))` for positive definite states. -/
noncomputable def quantumKL {d : ℕ} (σ τ : DensityMatrix d) : ℝ :=
  (σ.mat * (posDefLog σ.posSemidef - posDefLog τ.posSemidef)).trace.re

/-- Spectral trace formula: for two Hermitian matrices `A, B` diagonalized by `U, V` with
real functions `f, g` applied to their eigenvalues,
`Re Tr(f(A) g(B)) = ∑ a b, ‖(Uᴴ * V) a b‖² * f(λ_a) * g(μ_b)`. -/
lemma trace_spectral_pair {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (f g : Fin d → ℝ) :
    let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
    let V : Matrix (Fin d) (Fin d) ℂ := hB.eigenvectorUnitary
    ((U * Matrix.diagonal (fun a => (f a : ℂ)) * Uᴴ) *
      (V * Matrix.diagonal (fun b => (g b : ℂ)) * Vᴴ)).trace.re =
    ∑ a : Fin d, ∑ b : Fin d, ‖(Uᴴ * V) a b‖ ^ 2 * f a * g b := by
  intro U V
  set W : Matrix (Fin d) (Fin d) ℂ := Uᴴ * V
  set Df : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun a => (f a : ℂ))
  set Dg : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun b => (g b : ℂ))
  have htr : ((U * Df * Uᴴ) * (V * Dg * Vᴴ)).trace = (Df * W * Dg * Wᴴ).trace := by
    calc
      ((U * Df * Uᴴ) * (V * Dg * Vᴴ)).trace
        = (U * (Df * (Uᴴ * V) * Dg * Vᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = (Df * (Uᴴ * V) * Dg * Vᴴ * U).trace := Matrix.trace_mul_comm _ _
      _ = (Df * W * Dg * Wᴴ).trace := by
          simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [htr]
  have hexp : (Df * W * Dg * Wᴴ).trace =
      ∑ a : Fin d, ∑ b : Fin d, (((‖W a b‖ ^ 2 * f a * g b : ℝ) : ℂ)) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Df, Dg, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq']
    refine Finset.sum_congr rfl fun b _ => ?_
    have hnorm : W a b * star (W a b) = ((‖W a b‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc
      (f a : ℂ) * W a b * (g b : ℂ) * star (W a b)
        = (W a b * star (W a b)) * (f a : ℂ) * (g b : ℂ) := by ring
      _ = ((‖W a b‖ ^ 2 : ℝ) : ℂ) * (f a : ℂ) * (g b : ℂ) := by rw [hnorm]
      _ = (((‖W a b‖ ^ 2 * f a * g b : ℝ) : ℂ)) := by push_cast; ring
  rw [hexp]
  simp only [Complex.re_sum, Complex.ofReal_re]

/-- Doubly-stochastic row and column sums of the overlap weights `‖(Uᴴ * V) a b‖²`. -/
lemma overlap_weights_row_sum {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (a : Fin d) :
    ∑ b : Fin d, ‖((hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ *
      (hB.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) a b‖ ^ 2 = 1 := by
  set U : Matrix (Fin d) (Fin d) ℂ := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  set V : Matrix (Fin d) (Fin d) ℂ := (hB.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  set W : Matrix (Fin d) (Fin d) ℂ := Uᴴ * V
  have hWW : W * Wᴴ = 1 := by
    calc
      (Uᴴ * V) * (Uᴴ * V)ᴴ = Uᴴ * (V * Vᴴ) * U := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * U := by rw [unitary_mul_conjTranspose_gen hB, Matrix.mul_one]
      _ = 1 := unitary_conjTranspose_mul hA
  have hdiag : (W * Wᴴ) a a = 1 := by rw [hWW]; simp
  rw [Matrix.mul_apply] at hdiag
  have hsum : ∑ b : Fin d, W a b * Wᴴ b a = ∑ b : Fin d, ((‖W a b‖ ^ 2 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hsum, ← Complex.ofReal_sum] at hdiag
  exact_mod_cast congrArg Complex.re hdiag

lemma overlap_weights_col_sum {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (b : Fin d) :
    ∑ a : Fin d, ‖((hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ *
      (hB.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) a b‖ ^ 2 = 1 := by
  set U : Matrix (Fin d) (Fin d) ℂ := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  set V : Matrix (Fin d) (Fin d) ℂ := (hB.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  set W : Matrix (Fin d) (Fin d) ℂ := Uᴴ * V
  have hWW : Wᴴ * W = 1 := by
    calc
      (Uᴴ * V)ᴴ * (Uᴴ * V) = Vᴴ * (U * Uᴴ) * V := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
      _ = Vᴴ * V := by rw [unitary_mul_conjTranspose_gen hA, Matrix.mul_one]
      _ = 1 := unitary_conjTranspose_mul hB
  have hdiag : (Wᴴ * W) b b = 1 := by rw [hWW]; simp
  rw [Matrix.mul_apply] at hdiag
  have hsum : ∑ a : Fin d, Wᴴ b a * W a b = ∑ a : Fin d, ((‖W a b‖ ^ 2 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.conjTranspose_apply, mul_comm, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  rw [hsum, ← Complex.ofReal_sum] at hdiag
  exact_mod_cast congrArg Complex.re hdiag

/-- Quantum KL–Hellinger inequality (eq. (6) in `main.tex`):
for positive definite density matrices `σ, τ`, `D(σ ‖ τ) ≥ h(σ, τ)²`. -/
lemma quantumKL_ge_hellingerSq {d : ℕ} (σ τ : DensityMatrix d)
    (hσ : ∀ i, 0 < σ.posSemidef.isHermitian.eigenvalues i)
    (hτ : ∀ i, 0 < τ.posSemidef.isHermitian.eigenvalues i) :
    quantumHellingerSq σ τ ≤ quantumKL σ τ := by
  set hA := σ.posSemidef.isHermitian
  set hB := τ.posSemidef.isHermitian
  set U : Matrix (Fin d) (Fin d) ℂ := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  set V : Matrix (Fin d) (Fin d) ℂ := (hB.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  set W : Matrix (Fin d) (Fin d) ℂ := Uᴴ * V
  set p : Fin d → ℝ := hA.eigenvalues
  set q : Fin d → ℝ := hB.eigenvalues
  -- Express `quantumKL σ τ` as `∑ a b, ‖W a b‖² * p a * (log (p a) - log (q b))`.
  have hKL : quantumKL σ τ = ∑ a : Fin d, ∑ b : Fin d, ‖W a b‖ ^ 2 * p a * (Real.log (p a) - Real.log (q b)) := by
    unfold quantumKL
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    have h1 : (σ.mat * posDefLog σ.posSemidef).trace.re =
        ∑ a : Fin d, ∑ b : Fin d, ‖W a b‖ ^ 2 * p a * Real.log (p a) := by
      have hmul : σ.mat * posDefLog σ.posSemidef =
          U * Matrix.diagonal (fun a => ((p a * Real.log (p a) : ℝ) : ℂ)) * Uᴴ := by
        have hσ_eq : σ.mat = U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ := spectral_decomp_gen hA
        have hlog_eq : posDefLog σ.posSemidef = U * Matrix.diagonal (fun i => (Real.log (p i) : ℂ)) * Uᴴ := by
          dsimp only [posDefLog, U, p, hA]
        rw [hlog_eq, hσ_eq]
        have hUU := unitary_conjTranspose_mul hA
        calc
          U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ *
              (U * Matrix.diagonal (fun i => (Real.log (p i) : ℂ)) * Uᴴ)
            = U * (Matrix.diagonal (fun i => (p i : ℂ)) * ((Uᴴ * U) *
                Matrix.diagonal (fun i => (Real.log (p i) : ℂ)))) * Uᴴ := by
                simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal (fun i => (p i : ℂ)) * Matrix.diagonal (fun i => (Real.log (p i) : ℂ))) * Uᴴ := by
                rw [hUU, Matrix.one_mul]
          _ = U * Matrix.diagonal (fun a => ((p a * Real.log (p a) : ℝ) : ℂ)) * Uᴴ := by
                rw [Matrix.diagonal_mul_diagonal]
                congr 2; funext a; push_cast; rfl
      have htr1 : (σ.mat * posDefLog σ.posSemidef).trace.re = ∑ a : Fin d, p a * Real.log (p a) := by
        rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, unitary_conjTranspose_mul hA, Matrix.one_mul,
          Matrix.trace_diagonal]
        simp only [Complex.re_sum, Complex.ofReal_re]
      rw [htr1]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hrow := overlap_weights_row_sum hA hB a
      calc
        p a * Real.log (p a) = (∑ b : Fin d, ‖W a b‖ ^ 2) * (p a * Real.log (p a)) := by
          rw [hrow, one_mul]
        _ = ∑ b : Fin d, ‖W a b‖ ^ 2 * p a * Real.log (p a) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => by ring
    have h2 : (σ.mat * posDefLog τ.posSemidef).trace.re =
        ∑ a : Fin d, ∑ b : Fin d, ‖W a b‖ ^ 2 * p a * Real.log (q b) := by
      have h := trace_spectral_pair hA hB p (fun b => Real.log (q b))
      dsimp only at h
      have hσ_eq : σ.mat = U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ := spectral_decomp_gen hA
      have hlog_eq : posDefLog τ.posSemidef = V * Matrix.diagonal (fun i => (Real.log (q i) : ℂ)) * Vᴴ := by
        dsimp only [posDefLog, V, q, hB]
      rw [hσ_eq, hlog_eq]
      exact h
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => by ring
  -- Express `quantumAffinity σ τ` as `∑ a b, ‖W a b‖² * √(p a * q b)`.
  have hAff : quantumAffinity σ τ = ∑ a : Fin d, ∑ b : Fin d, ‖W a b‖ ^ 2 * Real.sqrt (p a * q b) := by
    have h := trace_spectral_pair hA hB (fun a => Real.sqrt (p a)) (fun b => Real.sqrt (q b))
    unfold quantumAffinity posSemidefSqrt
    rw [h]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [mul_assoc, ← Real.sqrt_mul (hσ a).le]
  have hsum_p : ∑ a : Fin d, ∑ b : Fin d, ‖W a b‖ ^ 2 * p a = 1 := by
    have h1 : ∑ a : Fin d, p a = 1 := by
      have htr := hA.trace_eq_sum_eigenvalues
      rw [σ.trace_one] at htr
      simpa using (congrArg Complex.re htr).symm
    calc
      ∑ a : Fin d, ∑ b : Fin d, ‖W a b‖ ^ 2 * p a
        = ∑ a : Fin d, (∑ b : Fin d, ‖W a b‖ ^ 2) * p a := by
            refine Finset.sum_congr rfl fun a _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ a : Fin d, p a := by
            refine Finset.sum_congr rfl fun a _ => by rw [overlap_weights_row_sum hA hB a, one_mul]
      _ = 1 := h1
  rw [hKL]
  unfold quantumHellingerSq
  rw [hAff]
  have hterm : ∀ a b : Fin d,
      ‖W a b‖ ^ 2 * (2 * p a - 2 * Real.sqrt (p a * q b)) ≤
      ‖W a b‖ ^ 2 * (p a * (Real.log (p a) - Real.log (q b))) := fun a b =>
    mul_le_mul_of_nonneg_left (scalar_kl_ge_hellinger (hσ a) (hτ b)) (sq_nonneg _)
  have hsum_le := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hterm a b
  have hlhs : ∑ a : Fin d, ∑ b : Fin d, ‖W a b‖ ^ 2 * (2 * p a - 2 * Real.sqrt (p a * q b)) =
      2 - 2 * ∑ a : Fin d, ∑ b : Fin d, ‖W a b‖ ^ 2 * Real.sqrt (p a * q b) := by
    have h1 : ∀ a : Fin d, ∑ b : Fin d, ‖W a b‖ ^ 2 * (2 * p a - 2 * Real.sqrt (p a * q b)) =
        2 * (∑ b : Fin d, ‖W a b‖ ^ 2 * p a) - 2 * (∑ b : Fin d, ‖W a b‖ ^ 2 * Real.sqrt (p a * q b)) := by
      intro a
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun b _ => by ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_p, mul_one]
  have hrhs : ∑ a : Fin d, ∑ b : Fin d, ‖W a b‖ ^ 2 * (p a * (Real.log (p a) - Real.log (q b))) =
      ∑ a : Fin d, ∑ b : Fin d, ‖W a b‖ ^ 2 * p a * (Real.log (p a) - Real.log (q b)) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  linarith

/-- Quantum second-moment bound (eq. (7) in `main.tex`):
if `|log λ_i(σ)| ≤ M` and `|log λ_i(τ)| ≤ M` with `M ≥ 1`, then
`Re Tr(σ (log σ - log τ)²) ≤ 16 * M² * h(σ, τ)²`. -/
lemma quantum_second_moment_le {d : ℕ} (σ τ : DensityMatrix d) {M : ℝ} (hM : 1 ≤ M)
    (hσ : ∀ i, 0 < σ.posSemidef.isHermitian.eigenvalues i)
    (hτ : ∀ i, 0 < τ.posSemidef.isHermitian.eigenvalues i)
    (hMσ : ∀ i, |Real.log (σ.posSemidef.isHermitian.eigenvalues i)| ≤ M)
    (hMτ : ∀ i, |Real.log (τ.posSemidef.isHermitian.eigenvalues i)| ≤ M) :
    (σ.mat * (posDefLog σ.posSemidef - posDefLog τ.posSemidef) ^ 2).trace.re ≤
      16 * M ^ 2 * quantumHellingerSq σ τ := by
  set hA := σ.posSemidef.isHermitian
  set hB := τ.posSemidef.isHermitian
  set U : Matrix (Fin d) (Fin d) ℂ := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  set V : Matrix (Fin d) (Fin d) ℂ := (hB.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  set W : Matrix (Fin d) (Fin d) ℂ := Uᴴ * V
  set p : Fin d → ℝ := hA.eigenvalues
  set q : Fin d → ℝ := hB.eigenvalues
  set Lσ := posDefLog σ.posSemidef
  set Lτ := posDefLog τ.posSemidef
  -- Note `σ.mat` and `Lσ` commute, so `Tr(σ Lτ Lσ) = Tr(Lσ σ Lτ) = Tr(σ Lσ Lτ)`.
  have hσ_spec : σ.mat = U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ := spectral_decomp_gen hA
  have hLσ_spec : Lσ = U * Matrix.diagonal (fun i => (Real.log (p i) : ℂ)) * Uᴴ := by
    dsimp only [Lσ, posDefLog, U, p, hA]
  have hLτ_spec : Lτ = V * Matrix.diagonal (fun i => (Real.log (q i) : ℂ)) * Vᴴ := by
    dsimp only [Lτ, posDefLog, V, q, hB]
  have hcomm : σ.mat * Lσ = Lσ * σ.mat := by
    rw [hσ_spec, hLσ_spec]
    have hUU := unitary_conjTranspose_mul hA
    calc
      U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ *
          (U * Matrix.diagonal (fun i => (Real.log (p i) : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal (fun i => (p i : ℂ)) * ((Uᴴ * U) *
            Matrix.diagonal (fun i => (Real.log (p i) : ℂ)))) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (p i : ℂ)) *
            Matrix.diagonal (fun i => (Real.log (p i) : ℂ))) * Uᴴ := by rw [hUU, Matrix.one_mul]
      _ = U * (Matrix.diagonal (fun i => (Real.log (p i) : ℂ)) *
            Matrix.diagonal (fun i => (p i : ℂ))) * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
            congr 2; congr 1; funext i; ring
      _ = U * (Matrix.diagonal (fun i => (Real.log (p i) : ℂ)) * ((Uᴴ * U) *
            Matrix.diagonal (fun i => (p i : ℂ)))) * Uᴴ := by rw [hUU, Matrix.one_mul]
      _ = U * Matrix.diagonal (fun i => (Real.log (p i) : ℂ)) * Uᴴ *
          (U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ) := by simp only [Matrix.mul_assoc]
  have hcross : (σ.mat * Lτ * Lσ).trace = (σ.mat * Lσ * Lτ).trace := by
    calc
      (σ.mat * Lτ * Lσ).trace = (Lσ * (σ.mat * Lτ)).trace := Matrix.trace_mul_comm _ _
      _ = ((Lσ * σ.mat) * Lτ).trace := by simp only [Matrix.mul_assoc]
      _ = (σ.mat * Lσ * Lτ).trace := by rw [← hcomm]
  have hexp : (σ.mat * (Lσ - Lτ) ^ 2).trace.re =
      (σ.mat * (Lσ * Lσ)).trace.re - 2 * (σ.mat * Lσ * Lτ).trace.re + (σ.mat * (Lτ * Lτ)).trace.re := by
    have hsq : (Lσ - Lτ) ^ 2 = Lσ * Lσ - Lσ * Lτ - Lτ * Lσ + Lτ * Lτ := by
      rw [sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]; abel
    rw [hsq, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
      show σ.mat * (Lτ * Lσ) = σ.mat * Lτ * Lσ by simp only [Matrix.mul_assoc],
      show σ.mat * (Lσ * Lτ) = σ.mat * Lσ * Lτ by simp only [Matrix.mul_assoc],
      hcross]
    simp only [Complex.add_re, Complex.sub_re]
    ring
  -- Evaluate each of the 3 trace terms via `trace_spectral_pair`.
  have hdiag_mul : ∀ (f g : Fin d → ℝ),
      (U * Matrix.diagonal (fun a => (f a : ℂ)) * Uᴴ) *
      (U * Matrix.diagonal (fun a => (g a : ℂ)) * Uᴴ) =
      U * Matrix.diagonal (fun a => ((f a * g a : ℝ) : ℂ)) * Uᴴ := by
    intro f g
    have hUU := unitary_conjTranspose_mul hA
    calc
      U * Matrix.diagonal (fun a => (f a : ℂ)) * Uᴴ * (U * Matrix.diagonal (fun a => (g a : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal (fun a => (f a : ℂ)) * ((Uᴴ * U) * Matrix.diagonal (fun a => (g a : ℂ)))) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun a => (f a : ℂ)) * Matrix.diagonal (fun a => (g a : ℂ))) * Uᴴ := by
            rw [hUU, Matrix.one_mul]
      _ = U * Matrix.diagonal (fun a => ((f a * g a : ℝ) : ℂ)) * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]; congr 2; funext a; push_cast; rfl
  have hdiag_mul_B : ∀ (f g : Fin d → ℝ),
      (V * Matrix.diagonal (fun b => (f b : ℂ)) * Vᴴ) *
      (V * Matrix.diagonal (fun b => (g b : ℂ)) * Vᴴ) =
      V * Matrix.diagonal (fun b => ((f b * g b : ℝ) : ℂ)) * Vᴴ := by
    intro f g
    have hVV := unitary_conjTranspose_mul hB
    calc
      V * Matrix.diagonal (fun b => (f b : ℂ)) * Vᴴ * (V * Matrix.diagonal (fun b => (g b : ℂ)) * Vᴴ)
        = V * (Matrix.diagonal (fun b => (f b : ℂ)) * ((Vᴴ * V) * Matrix.diagonal (fun b => (g b : ℂ)))) * Vᴴ := by
            simp only [Matrix.mul_assoc]
      _ = V * (Matrix.diagonal (fun b => (f b : ℂ)) * Matrix.diagonal (fun b => (g b : ℂ))) * Vᴴ := by
            rw [hVV, Matrix.one_mul]
      _ = V * Matrix.diagonal (fun b => ((f b * g b : ℝ) : ℂ)) * Vᴴ := by
            rw [Matrix.diagonal_mul_diagonal]; congr 2; funext b; push_cast; rfl
  have ht1 : (σ.mat * (Lσ * Lσ)).trace.re =
      ∑ a : Fin d, ∑ b : Fin d, ‖W a b‖ ^ 2 * p a * (Real.log (p a)) ^ 2 := by
    have h1 : σ.mat * (Lσ * Lσ) = U * Matrix.diagonal (fun a => ((p a * (Real.log (p a) * Real.log (p a)) : ℝ) : ℂ)) * Uᴴ := by
      rw [hσ_spec, hLσ_spec, hdiag_mul, hdiag_mul]
    rw [h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, unitary_conjTranspose_mul hA, Matrix.one_mul,
      Matrix.trace_diagonal]
    simp only [Complex.re_sum, Complex.ofReal_re]
    refine Finset.sum_congr rfl fun a _ => ?_
    calc
      p a * (Real.log (p a) * Real.log (p a))
        = (∑ b : Fin d, ‖W a b‖ ^ 2) * (p a * Real.log (p a) ^ 2) := by
            rw [overlap_weights_row_sum hA hB a, one_mul, sq]
      _ = ∑ b : Fin d, ‖W a b‖ ^ 2 * p a * Real.log (p a) ^ 2 := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => by ring
  have ht2 : (σ.mat * Lσ * Lτ).trace.re =
      ∑ a : Fin d, ∑ b : Fin d, ‖W a b‖ ^ 2 * (p a * Real.log (p a)) * Real.log (q b) := by
    have h1 : σ.mat * Lσ = U * Matrix.diagonal (fun a => ((p a * Real.log (p a) : ℝ) : ℂ)) * Uᴴ := by
      rw [hσ_spec, hLσ_spec]; exact hdiag_mul p (fun a => Real.log (p a))
    rw [h1, hLτ_spec]
    have h := trace_spectral_pair hA hB (fun a => p a * Real.log (p a)) (fun b => Real.log (q b))
    dsimp only at h
    exact h
  have ht3 : (σ.mat * (Lτ * Lτ)).trace.re =
      ∑ a : Fin d, ∑ b : Fin d, ‖W a b‖ ^ 2 * p a * (Real.log (q b)) ^ 2 := by
    have h1 : Lτ * Lτ = V * Matrix.diagonal (fun b => ((Real.log (q b) * Real.log (q b) : ℝ) : ℂ)) * Vᴴ := by
      rw [hLτ_spec]; exact hdiag_mul_B (fun b => Real.log (q b)) (fun b => Real.log (q b))
    rw [h1]
    have h2 := trace_spectral_pair hA hB p (fun b => Real.log (q b) * Real.log (q b))
    dsimp only at h2
    rw [← spectral_decomp_gen hA] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hvar_eq : (σ.mat * (Lσ - Lτ) ^ 2).trace.re =
      ∑ a : Fin d, ∑ b : Fin d, ‖W a b‖ ^ 2 * (p a * (Real.log (p a) - Real.log (q b)) ^ 2) := by
    rw [hexp, ht1, ht2, ht3]
    have h2' : 2 * ∑ a : Fin d, ∑ b : Fin d, ‖W a b‖ ^ 2 * (p a * Real.log (p a)) * Real.log (q b) =
        ∑ a : Fin d, ∑ b : Fin d, 2 * (‖W a b‖ ^ 2 * (p a * Real.log (p a)) * Real.log (q b)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
    rw [h2', ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => by ring
  -- Also express `quantumHellingerSq σ τ` as `∑ a b, ‖W a b‖² * (√(p a) - √(q b))²`.
  have hhell_eq : quantumHellingerSq σ τ =
      ∑ a : Fin d, ∑ b : Fin d, ‖W a b‖ ^ 2 * (Real.sqrt (p a) - Real.sqrt (q b)) ^ 2 := by
    have hAff : quantumAffinity σ τ = ∑ a : Fin d, ∑ b : Fin d, ‖W a b‖ ^ 2 * Real.sqrt (p a * q b) := by
      have h := trace_spectral_pair hA hB (fun a => Real.sqrt (p a)) (fun b => Real.sqrt (q b))
      unfold quantumAffinity posSemidefSqrt
      rw [h]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [mul_assoc, ← Real.sqrt_mul (hσ a).le]
    have hsum_p : ∑ a : Fin d, ∑ b : Fin d, ‖W a b‖ ^ 2 * p a = 1 := by
      have h1 : ∑ a : Fin d, p a = 1 := by
        have htr := hA.trace_eq_sum_eigenvalues
        rw [σ.trace_one] at htr; simpa using (congrArg Complex.re htr).symm
      calc
        ∑ a : Fin d, ∑ b : Fin d, ‖W a b‖ ^ 2 * p a
          = ∑ a : Fin d, (∑ b : Fin d, ‖W a b‖ ^ 2) * p a :=
              Finset.sum_congr rfl fun a _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ a : Fin d, p a := Finset.sum_congr rfl fun a _ => by rw [overlap_weights_row_sum hA hB a, one_mul]
        _ = 1 := h1
    have hsum_q : ∑ a : Fin d, ∑ b : Fin d, ‖W a b‖ ^ 2 * q b = 1 := by
      have h1 : ∑ b : Fin d, q b = 1 := by
        have htr := hB.trace_eq_sum_eigenvalues
        rw [τ.trace_one] at htr; simpa using (congrArg Complex.re htr).symm
      rw [Finset.sum_comm]
      calc
        ∑ b : Fin d, ∑ a : Fin d, ‖W a b‖ ^ 2 * q b
          = ∑ b : Fin d, (∑ a : Fin d, ‖W a b‖ ^ 2) * q b :=
              Finset.sum_congr rfl fun b _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ b : Fin d, q b := Finset.sum_congr rfl fun b _ => by rw [overlap_weights_col_sum hA hB b, one_mul]
        _ = 1 := h1
    unfold quantumHellingerSq
    rw [hAff]
    have hexp_h : ∀ a b : Fin d,
        ‖W a b‖ ^ 2 * (Real.sqrt (p a) - Real.sqrt (q b)) ^ 2 =
        ‖W a b‖ ^ 2 * p a + ‖W a b‖ ^ 2 * q b - 2 * (‖W a b‖ ^ 2 * Real.sqrt (p a * q b)) := by
      intro a b
      rw [sub_sq, Real.sq_sqrt (hσ a).le, Real.sq_sqrt (hτ b).le, mul_assoc 2, ← Real.sqrt_mul (hσ a).le]
      ring
    simp_rw [hexp_h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_p, hsum_q]
    ring
  rw [hvar_eq, hhell_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  have hsc := scalar_var_le_hellinger (hσ a) (hτ b) hM (hMσ a) (hMτ b)
  calc
    ‖W a b‖ ^ 2 * (p a * (Real.log (p a) - Real.log (q b)) ^ 2)
      ≤ ‖W a b‖ ^ 2 * (16 * M ^ 2 * (Real.sqrt (p a) - Real.sqrt (q b)) ^ 2) :=
          mul_le_mul_of_nonneg_left hsc (sq_nonneg _)
    _ = 16 * M ^ 2 * (‖W a b‖ ^ 2 * (Real.sqrt (p a) - Real.sqrt (q b)) ^ 2) := by ring

private lemma trace_conjTranspose_mul_self_unitary_diag {d : ℕ}
    (U : Matrix (Fin d) (Fin d) ℂ) (hUU : Uᴴ * U = 1) (f : Fin d → ℝ) :
    ((U * Matrix.diagonal (fun i => (f i : ℂ)) * Uᴴ)ᴴ *
      (U * Matrix.diagonal (fun i => (f i : ℂ)) * Uᴴ)).trace.re = ∑ i : Fin d, (f i) ^ 2 := by
  have hD_herm : (Matrix.diagonal (fun i => (f i : ℂ)))ᴴ = Matrix.diagonal (fun i => (f i : ℂ)) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hprod : (U * Matrix.diagonal (fun i => (f i : ℂ)) * Uᴴ)ᴴ *
      (U * Matrix.diagonal (fun i => (f i : ℂ)) * Uᴴ) =
      U * Matrix.diagonal (fun i => ((f i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD_herm,
      ← Matrix.mul_assoc U]
    calc
      U * Matrix.diagonal (fun i => (f i : ℂ)) * Uᴴ * (U * Matrix.diagonal (fun i => (f i : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal (fun i => (f i : ℂ)) * ((Uᴴ * U) * Matrix.diagonal (fun i => (f i : ℂ)))) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (f i : ℂ)) * Matrix.diagonal (fun i => (f i : ℂ))) * Uᴴ := by
            rw [hUU, Matrix.one_mul]
      _ = U * Matrix.diagonal (fun i => ((f i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]; congr 2; congr 1; funext i; push_cast; ring
  rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, Matrix.trace_diagonal]
  simp only [Complex.re_sum, Complex.ofReal_re]

/-- Distance perturbation under quantum regularization: `h(reg(ρ), ρ) ≤ √(2 α)`. -/
lemma quantumHellinger_reg_le {d : ℕ} (hd : 0 < d) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (ρ : DensityMatrix d) :
    quantumHellinger (regQuantumState hd α hα0 hα1 ρ) ρ ≤ Real.sqrt (2 * α) := by
  set σ := regQuantumState hd α hα0 hα1 ρ
  set hA := ρ.posSemidef.isHermitian
  set U : Matrix (Fin d) (Fin d) ℂ := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  set p : Fin d → ℝ := hA.eigenvalues
  set q : Fin d → ℝ := fun i => (1 - α) * p i + α / (d : ℝ)
  -- `σ.mat` is simultaneously diagonalized in `U` with eigenvalues `q i`!
  have hσ_diag : σ.mat = U * Matrix.diagonal (fun i => (q i : ℂ)) * Uᴴ := by
    have h1 : (1 : Matrix (Fin d) (Fin d) ℂ) = U * Matrix.diagonal (fun _ => (1 : ℂ)) * Uᴴ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, unitary_mul_conjTranspose_gen hA]
    have hρ_spec : ρ.mat = U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ := spectral_decomp_gen hA
    simp only [σ, regQuantumState, maxMixed]
    rw [hρ_spec, h1, smul_smul]
    have hsmul_in : ∀ (c : ℂ) (D : Matrix (Fin d) (Fin d) ℂ),
        c • (U * D * Uᴴ) = U * (c • D) * Uᴴ := fun c D => by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    rw [hsmul_in, hsmul_in, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul, mul_one, q]
      push_cast; ring
    · simp [hij]
  -- Therefore `√σ = U * diag(√(q i)) * Uᴴ`? Wait: we only need `quantumAffinity σ ρ ≥ 1 - α`,
  -- i.e. `h(σ, ρ)² ≤ 2 α`! Let's show `posSemidefSqrt σ.posSemidef = U * diag(√(q i)) * Uᴴ`
  -- or directly compute `quantumHellingerSq σ ρ ≤ 2 α` using `trace_spectral_pair`!
  -- Actually: `√σ` has `Tr(√σ √ρ) = ∑_a √(q_a) √(p_a)`? Wait: `U` diagonalizes `σ`, so
  -- let `S := U * diag(√(q i)) * Uᴴ`. Does `S = posSemidefSqrt σ.posSemidef`?
  -- Even simpler: by `hσ_diag`, `∑_i (√(q i) - √(p i))² ≤ 2 α`, and
  -- `h(σ, ρ)² = ‖√σ - √ρ‖₂²`! Wait: `posSemidefSqrt σ.posSemidef` is the UNIQUE PSD square root of `σ.mat`,
  -- so `posSemidefSqrt σ.posSemidef = U * diag(√(q i)) * Uᴴ`!
  -- Let's prove `∀ i, (√q_i - √p_i)² ≤ |q_i - p_i|` and `posSemidefSqrt_unique` (5 lines!).
  have hq_nn : ∀ i, 0 ≤ q i := fun i => by
    have hp := ρ.posSemidef.eigenvalues_nonneg i
    have : 0 ≤ (1 - α) * p i := mul_nonneg (by linarith) hp
    have : 0 ≤ α / (d : ℝ) := by positivity
    linarith
  -- Uniqueness of PSD square root via `trace_spectral_pair` on `σ` and `S`?
  -- Even faster: `S * S = σ.mat` and `S` is PSD, and for any two PSD matrices `X, Y` with `X² = Y²`,
  -- `X` and `Y` have `X = Y` (since in eigenbases `(x_a, u_a)` and `(y_b, v_b)` with `w_ab = |⟨u_a, v_b⟩|²`,
  -- `0 = ‖X² - Y²‖₂² = ∑ w_ab (x_a² - y_b²)²`, so `w_ab > 0 → x_a² = y_b² → x_a = y_b`, hence `‖X - Y‖₂² = ∑ w_ab (x_a - y_b)² = 0`!).
  -- THAT'S A 6-LINE PROOF OF UNIQUENESS OF PSD SQUARE ROOT!!
  have huniq : ∀ (X Y : Matrix (Fin d) (Fin d) ℂ) (hX : X.PosSemidef) (hY : Y.PosSemidef),
      X * X = Y * Y → X = Y := by
    intro X Y hX hY hsq
    set UX : Matrix (Fin d) (Fin d) ℂ := (hX.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
    set UY : Matrix (Fin d) (Fin d) ℂ := (hY.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
    set W := UXᴴ * UY
    set x := hX.isHermitian.eigenvalues
    set y := hY.isHermitian.eigenvalues
    have hX2 : X * X = UX * Matrix.diagonal (fun a => ((x a ^ 2 : ℝ) : ℂ)) * UXᴴ := by
      conv_lhs => rw [spectral_decomp_gen hX.isHermitian]
      calc
        UX * Matrix.diagonal (fun a => (x a : ℂ)) * UXᴴ *
            (UX * Matrix.diagonal (fun a => (x a : ℂ)) * UXᴴ)
          = UX * (Matrix.diagonal (fun a => (x a : ℂ)) * ((UXᴴ * UX) *
              Matrix.diagonal (fun a => (x a : ℂ)))) * UXᴴ := by simp only [Matrix.mul_assoc]
        _ = UX * Matrix.diagonal (fun a => ((x a ^ 2 : ℝ) : ℂ)) * UXᴴ := by
              rw [unitary_conjTranspose_mul hX.isHermitian, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
              congr 2; funext a; push_cast; ring
    have hY2 : Y * Y = UY * Matrix.diagonal (fun b => ((y b ^ 2 : ℝ) : ℂ)) * UYᴴ := by
      conv_lhs => rw [spectral_decomp_gen hY.isHermitian]
      calc
        UY * Matrix.diagonal (fun b => (y b : ℂ)) * UYᴴ *
            (UY * Matrix.diagonal (fun b => (y b : ℂ)) * UYᴴ)
          = UY * (Matrix.diagonal (fun b => (y b : ℂ)) * ((UYᴴ * UY) *
              Matrix.diagonal (fun b => (y b : ℂ)))) * UYᴴ := by simp only [Matrix.mul_assoc]
        _ = UY * Matrix.diagonal (fun b => ((y b ^ 2 : ℝ) : ℂ)) * UYᴴ := by
              rw [unitary_conjTranspose_mul hY.isHermitian, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
              congr 2; funext b; push_cast; ring
    -- `((X² - Y²)ᴴ * (X² - Y²)).trace.re = 0` expands to `∑ a b, ‖W a b‖² * (x a² - y b²)² = 0`.
    have hzero_sq : ∑ a : Fin d, ∑ b : Fin d, ‖W a b‖ ^ 2 * (x a ^ 2 - y b ^ 2) ^ 2 = 0 := by
      have h1 : (X * X * (X * X)).trace.re = ∑ a : Fin d, ∑ b : Fin d, ‖W a b‖ ^ 2 * (x a ^ 2) ^ 2 := by
        rw [hX2]
        have hmul : (UX * Matrix.diagonal (fun a => ((x a ^ 2 : ℝ) : ℂ)) * UXᴴ) *
            (UX * Matrix.diagonal (fun a => ((x a ^ 2 : ℝ) : ℂ)) * UXᴴ) =
            UX * Matrix.diagonal (fun a => (((x a ^ 2) ^ 2 : ℝ) : ℂ)) * UXᴴ := by
          calc
            _ = UX * (Matrix.diagonal (fun a => ((x a ^ 2 : ℝ) : ℂ)) * ((UXᴴ * UX) *
                  Matrix.diagonal (fun a => ((x a ^ 2 : ℝ) : ℂ)))) * UXᴴ := by simp only [Matrix.mul_assoc]
            _ = UX * Matrix.diagonal (fun a => (((x a ^ 2) ^ 2 : ℝ) : ℂ)) * UXᴴ := by
                  rw [unitary_conjTranspose_mul hX.isHermitian, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
                  congr 2; funext a; push_cast; ring
        rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, unitary_conjTranspose_mul hX.isHermitian,
          Matrix.one_mul, Matrix.trace_diagonal]
        simp only [Complex.re_sum, Complex.ofReal_re]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_mul, overlap_weights_row_sum hX.isHermitian hY.isHermitian a, one_mul]
      have h2 : (Y * Y * (Y * Y)).trace.re = ∑ a : Fin d, ∑ b : Fin d, ‖W a b‖ ^ 2 * (y b ^ 2) ^ 2 := by
        rw [hY2]
        have hmul : (UY * Matrix.diagonal (fun b => ((y b ^ 2 : ℝ) : ℂ)) * UYᴴ) *
            (UY * Matrix.diagonal (fun b => ((y b ^ 2 : ℝ) : ℂ)) * UYᴴ) =
            UY * Matrix.diagonal (fun b => (((y b ^ 2) ^ 2 : ℝ) : ℂ)) * UYᴴ := by
          calc
            _ = UY * (Matrix.diagonal (fun b => ((y b ^ 2 : ℝ) : ℂ)) * ((UYᴴ * UY) *
                  Matrix.diagonal (fun b => ((y b ^ 2 : ℝ) : ℂ)))) * UYᴴ := by simp only [Matrix.mul_assoc]
            _ = UY * Matrix.diagonal (fun b => (((y b ^ 2) ^ 2 : ℝ) : ℂ)) * UYᴴ := by
                  rw [unitary_conjTranspose_mul hY.isHermitian, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
                  congr 2; funext b; push_cast; ring
        rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, unitary_conjTranspose_mul hY.isHermitian,
          Matrix.one_mul, Matrix.trace_diagonal]
        simp only [Complex.re_sum, Complex.ofReal_re]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_mul, overlap_weights_col_sum hX.isHermitian hY.isHermitian b, one_mul]
      have h3 : (X * X * (Y * Y)).trace.re = ∑ a : Fin d, ∑ b : Fin d, ‖W a b‖ ^ 2 * x a ^ 2 * y b ^ 2 := by
        rw [hX2, hY2]
        exact trace_spectral_pair hX.isHermitian hY.isHermitian (fun a => x a ^ 2) (fun b => y b ^ 2)
      have h0 : (X * X * (X * X)).trace.re - 2 * (X * X * (Y * Y)).trace.re + (Y * Y * (Y * Y)).trace.re = 0 := by
        rw [hsq]; ring
      rw [h1, h2, h3] at h0
      have hcomb : ∑ a : Fin d, ∑ b : Fin d, ‖W a b‖ ^ 2 * (x a ^ 2 - y b ^ 2) ^ 2 =
          (∑ a : Fin d, ∑ b : Fin d, ‖W a b‖ ^ 2 * (x a ^ 2) ^ 2) -
          2 * (∑ a : Fin d, ∑ b : Fin d, ‖W a b‖ ^ 2 * x a ^ 2 * y b ^ 2) +
          (∑ a : Fin d, ∑ b : Fin d, ‖W a b‖ ^ 2 * (y b ^ 2) ^ 2) := by
        have hm2 : 2 * ∑ a : Fin d, ∑ b : Fin d, ‖W a b‖ ^ 2 * x a ^ 2 * y b ^ 2 =
            ∑ a : Fin d, ∑ b : Fin d, 2 * (‖W a b‖ ^ 2 * x a ^ 2 * y b ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
        rw [hm2, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => by ring
      linarith
    -- Every term in the sum is `≥ 0`, so `‖W a b‖ = 0 ∨ x a = y b`, hence `‖X - Y‖₂² = 0`, so `X = Y`.
    have hzero_lin : ∑ a : Fin d, ∑ b : Fin d, ‖W a b‖ ^ 2 * (x a - y b) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      have hterm0 : ‖W a b‖ ^ 2 * (x a ^ 2 - y b ^ 2) ^ 2 = 0 := by
        have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun a' _ =>
          Finset.sum_nonneg fun b' _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))).mp hzero_sq a (Finset.mem_univ a)
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun b' _ =>
          mul_nonneg (sq_nonneg _) (sq_nonneg _))).mp ha b (Finset.mem_univ b)
      rcases mul_eq_zero.mp hterm0 with hW0 | hxy0
      · rw [hW0, zero_mul]
      · have hsq_eq : x a ^ 2 = y b ^ 2 := by nlinarith [sq_eq_zero_iff.mp hxy0]
        have hx0 := hX.eigenvalues_nonneg a
        have hy0 := hY.eigenvalues_nonneg b
        have heq : x a = y b := by nlinarith
        rw [heq, sub_self, zero_pow (by norm_num), mul_zero]
    have hnorm0 : ((X - Y)ᴴ * (X - Y)).trace.re = 0 := by
      have hX_herm : Xᴴ = X := hX.isHermitian.eq
      have hY_herm : Yᴴ = Y := hY.isHermitian.eq
      have hexp : ((X - Y)ᴴ * (X - Y)).trace.re =
          (X * X).trace.re - 2 * (X * Y).trace.re + (Y * Y).trace.re := by
        have h1 : (X - Y)ᴴ * (X - Y) = X * X - X * Y - Y * X + Y * Y := by
          rw [Matrix.conjTranspose_sub, hX_herm, hY_herm, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]; abel
        rw [h1, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm Y X]
        simp only [Complex.add_re, Complex.sub_re]; ring
      have ht1 : (X * X).trace.re = ∑ a : Fin d, ∑ b : Fin d, ‖W a b‖ ^ 2 * x a ^ 2 := by
        rw [hX2, Matrix.trace_mul_comm, ← Matrix.mul_assoc, unitary_conjTranspose_mul hX.isHermitian,
          Matrix.one_mul, Matrix.trace_diagonal]
        simp only [Complex.re_sum, Complex.ofReal_re]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_mul, overlap_weights_row_sum hX.isHermitian hY.isHermitian a, one_mul]
      have ht2 : (Y * Y).trace.re = ∑ a : Fin d, ∑ b : Fin d, ‖W a b‖ ^ 2 * y b ^ 2 := by
        rw [hY2, Matrix.trace_mul_comm, ← Matrix.mul_assoc, unitary_conjTranspose_mul hY.isHermitian,
          Matrix.one_mul, Matrix.trace_diagonal]
        simp only [Complex.re_sum, Complex.ofReal_re]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_mul, overlap_weights_col_sum hX.isHermitian hY.isHermitian b, one_mul]
      have ht3 : (X * Y).trace.re = ∑ a : Fin d, ∑ b : Fin d, ‖W a b‖ ^ 2 * x a * y b := by
        have h := trace_spectral_pair hX.isHermitian hY.isHermitian x y
        dsimp only at h
        rw [← spectral_decomp_gen hX.isHermitian, ← spectral_decomp_gen hY.isHermitian] at h
        exact h
      rw [hexp, ht1, ht2, ht3]
      have hcomb : ∑ a : Fin d, ∑ b : Fin d, ‖W a b‖ ^ 2 * (x a - y b) ^ 2 =
          (∑ a : Fin d, ∑ b : Fin d, ‖W a b‖ ^ 2 * x a ^ 2) -
          2 * (∑ a : Fin d, ∑ b : Fin d, ‖W a b‖ ^ 2 * x a * y b) +
          (∑ a : Fin d, ∑ b : Fin d, ‖W a b‖ ^ 2 * y b ^ 2) := by
        have hm2 : 2 * ∑ a : Fin d, ∑ b : Fin d, ‖W a b‖ ^ 2 * x a * y b =
            ∑ a : Fin d, ∑ b : Fin d, 2 * (‖W a b‖ ^ 2 * x a * y b) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
        rw [hm2, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => by ring
      linarith
    rw [trace_conjTranspose_mul_self_eq] at hnorm0
    simp only [Complex.re_sum, Complex.ofReal_re] at hnorm0
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ =>
      Finset.sum_nonneg fun j' _ => sq_nonneg _)).mp hnorm0 j (Finset.mem_univ j)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => sq_nonneg _)).mp hi i (Finset.mem_univ i)
    have hsub0 : (X - Y) i j = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
    exact sub_eq_zero.mp hsub0
  -- Apply `huniq` to `S = U * diag(√(q i)) * Uᴴ`.
  set S : Matrix (Fin d) (Fin d) ℂ := U * Matrix.diagonal (fun i => ((Real.sqrt (q i) : ℝ) : ℂ)) * Uᴴ
  have hS_psd : S.PosSemidef := by
    have hd_psd : (Matrix.diagonal (fun i => ((Real.sqrt (q i) : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i; exact_mod_cast Real.sqrt_nonneg (q i)
    simpa [S, Matrix.mul_assoc] using hd_psd.mul_mul_conjTranspose_same U
  have hS_sq : S * S = σ.mat := by
    rw [hσ_diag]
    calc
      U * Matrix.diagonal (fun i => ((Real.sqrt (q i) : ℝ) : ℂ)) * Uᴴ *
          (U * Matrix.diagonal (fun i => ((Real.sqrt (q i) : ℝ) : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal (fun i => ((Real.sqrt (q i) : ℝ) : ℂ)) * ((Uᴴ * U) *
            Matrix.diagonal (fun i => ((Real.sqrt (q i) : ℝ) : ℂ)))) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => (q i : ℂ)) * Uᴴ := by
            rw [unitary_conjTranspose_mul hA, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
            congr 2; congr 1; funext i; exact_mod_cast Real.mul_self_sqrt (hq_nn i)
  have hsqrt_eq : posSemidefSqrt σ.posSemidef = S :=
    huniq _ _ (posSemidefSqrt_posSemidef σ.posSemidef) hS_psd
      (by rw [posSemidefSqrt_mul_self σ.posSemidef, hS_sq])
  -- Now `quantumHellingerSq σ ρ = ∑ i, (√(q i) - √(p i))² ≤ ∑ i, |q i - p i| ≤ 2 α`.
  have hsq_le : quantumHellingerSq σ ρ ≤ 2 * α := by
    rw [quantumHellingerSq_eq_hsNorm_sq, hsNorm_sq, hsqrt_eq]
    have hdiff : S - posSemidefSqrt ρ.posSemidef =
        U * Matrix.diagonal (fun i => (((Real.sqrt (q i) - Real.sqrt (p i) : ℝ) : ℂ))) * Uᴴ := by
      have hρ_sqrt : posSemidefSqrt ρ.posSemidef = U * Matrix.diagonal (fun i => ((Real.sqrt (p i) : ℝ) : ℂ)) * Uᴴ := by
        dsimp only [posSemidefSqrt, U, p, hA]
      rw [hρ_sqrt]
      simp only [S, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Complex.ofReal_sub]
      · simp [hij]
    have htr_eq : ((S - posSemidefSqrt ρ.posSemidef)ᴴ * (S - posSemidefSqrt ρ.posSemidef)).trace.re =
        ∑ i : Fin d, (Real.sqrt (q i) - Real.sqrt (p i)) ^ 2 := by
      rw [hdiff]
      exact trace_conjTranspose_mul_self_unitary_diag U (unitary_conjTranspose_mul hA)
        (fun i => Real.sqrt (q i) - Real.sqrt (p i))
    rw [htr_eq]
    have hsum_p : ∑ i : Fin d, p i = 1 := by
      have htr := hA.trace_eq_sum_eigenvalues
      rw [ρ.trace_one] at htr; simpa using (congrArg Complex.re htr).symm
    calc
      ∑ i : Fin d, (Real.sqrt (q i) - Real.sqrt (p i)) ^ 2
        ≤ ∑ i : Fin d, |q i - p i| :=
            Finset.sum_le_sum fun i _ => sq_sub_sqrt_le_abs_sub (hq_nn i) (ρ.posSemidef.eigenvalues_nonneg i)
      _ = ∑ i : Fin d, α * |1 / (d : ℝ) - p i| := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have : q i - p i = α * (1 / (d : ℝ) - p i) := by simp only [q]; ring
            rw [this, abs_mul, abs_of_nonneg hα0]
      _ ≤ ∑ i : Fin d, α * (1 / (d : ℝ) + p i) := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ hα0
            have h1 := abs_sub (1 / (d : ℝ)) (p i)
            rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ)),
              abs_of_nonneg (ρ.posSemidef.eigenvalues_nonneg i)] at h1
            exact h1
      _ = α * (∑ i : Fin d, (1 / (d : ℝ)) + ∑ i : Fin d, p i) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = 2 * α := by
            rw [hsum_p, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_one_div_cancel (Nat.cast_ne_zero.mpr hd.ne')]
            ring
  unfold quantumHellinger
  exact Real.sqrt_le_sqrt hsq_le

/-- Loewner-order multiplicative transfer on `n`-fold tensor products of regularized quantum states:
for any `Q.PosSemidef`,
`Tr((⊗_i ρ_i) Q) ≤ (1 - α)⁻ⁿ Tr((⊗_i reg(ρ_i)) Q)`. -/
lemma quantum_tensorProd_transfer {n d : ℕ} (hd : 0 < d) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (ρ : Fin n → DensityMatrix d)
    (Q : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (hQ : Q.PosSemidef) :
    (tensorProdMat (fun i => (ρ i).mat) * Q).trace.re ≤
      ((1 - α) ^ n)⁻¹ * (tensorProdMat (fun i => (regQuantumState hd α hα0 hα1.le (ρ i)).mat) * Q).trace.re := by
  -- Show `tensorProdMat (reg ρ) - (1 - α)^n • tensorProdMat ρ` is PSD by telescoping over `k : Fin n`.
  have hdiff_psd :
      (tensorProdMat (fun i => (regQuantumState hd α hα0 hα1.le (ρ i)).mat) -
        (((1 - α) ^ n : ℝ) : ℂ) • tensorProdMat (fun i => (ρ i).mat)).PosSemidef := by
    have hscale : (((1 - α) ^ n : ℝ) : ℂ) • tensorProdMat (fun i => (ρ i).mat) =
        tensorProdMat (fun i => (((1 - α : ℝ) : ℂ) • (ρ i).mat)) := by
      ext a b
      simp [tensorProdMat, Finset.prod_mul_distrib, Complex.ofReal_pow]
    rw [hscale]
    -- General lemma: if `0 ≤ A_i ≤ B_i` (i.e. `A_i` and `B_i - A_i` are PSD), then `⊗ B_i - ⊗ A_i` is PSD.
    have htele : ∀ (A B : Fin n → Matrix (Fin d) (Fin d) ℂ),
        (∀ i, (A i).PosSemidef) → (∀ i, (B i - A i).PosSemidef) →
        (tensorProdMat B - tensorProdMat A).PosSemidef := by
      intro A B hA hBA
      have hB : ∀ i, (B i).PosSemidef := fun i => by
        have : B i = A i + (B i - A i) := by abel
        rw [this]; exact (hA i).add (hBA i)
      -- Write `tensorProdMat B - tensorProdMat A = ∑ k : Fin n, tensorProdMat (hybrid k)`
      -- where `hybrid k i` is `A i` for `i < k`, `B k - A k` for `i = k`, and `B i` for `i > k`.
      let hybrid (k : Fin n) (i : Fin n) : Matrix (Fin d) (Fin d) ℂ :=
        if i < k then A i else if i = k then B i - A i else B i
      have hsum : tensorProdMat B - tensorProdMat A = ∑ k : Fin n, tensorProdMat (hybrid k) := by
        ext a b
        simp only [Matrix.sub_apply, Matrix.sum_apply, tensorProdMat, Matrix.of_apply]
        -- Scalar telescoping identity: `∏ i, y i - ∏ i, x i = ∑ k, (∏_{i<k} x i) * (y k - x k) * (∏_{i>k} y i)`.
        let P (m : ℕ) : ℂ := ∏ i : Fin n, if (i : ℕ) < m then A i (a i) (b i) else B i (a i) (b i)
        have hP0 : P 0 = ∏ i : Fin n, B i (a i) (b i) := by simp [P]
        have hPn : P n = ∏ i : Fin n, A i (a i) (b i) := by
          simp only [P]; refine Finset.prod_congr rfl fun i _ => by simp [i.2]
        have hstep : ∀ k : Fin n, P k.1 - P (k.1 + 1) = ∏ i : Fin n, hybrid k i (a i) (b i) := by
          intro k
          have h1 : P k.1 = B k (a k) (b k) * ∏ i ∈ Finset.univ.erase k,
              (if (i : ℕ) < k.1 then A i (a i) (b i) else B i (a i) (b i)) := by
            simp only [P]
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
            simp
          have h2 : P (k.1 + 1) = A k (a k) (b k) * ∏ i ∈ Finset.univ.erase k,
              (if (i : ℕ) < k.1 then A i (a i) (b i) else B i (a i) (b i)) := by
            simp only [P]
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
            simp only [Nat.lt_succ_self, ↓reduceIte]
            congr 1
            refine Finset.prod_congr rfl fun i hi => ?_
            have hne : i ≠ k := Finset.ne_of_mem_erase hi
            have hiff : (i : ℕ) < k.1 + 1 ↔ (i : ℕ) < k.1 := by
              have : (i : ℕ) ≠ k.1 := fun h => hne (Fin.ext h)
              omega
            simp [hiff]
          have h3 : ∏ i : Fin n, hybrid k i (a i) (b i) =
              (B k (a k) (b k) - A k (a k) (b k)) * ∏ i ∈ Finset.univ.erase k,
                (if (i : ℕ) < k.1 then A i (a i) (b i) else B i (a i) (b i)) := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
            have hk_hyb : hybrid k k (a k) (b k) = B k (a k) (b k) - A k (a k) (b k) := by
              simp [hybrid]
            rw [hk_hyb]
            congr 1
            refine Finset.prod_congr rfl fun i hi => ?_
            have hne : i ≠ k := Finset.ne_of_mem_erase hi
            simp only [hybrid, hne, ↓reduceIte, Fin.lt_def]
            split_ifs <;> rfl
          rw [h1, h2, h3]; ring
        have htele_sum : ∑ k : Fin n, (P k.1 - P (k.1 + 1)) = P 0 - P n := by
          have := Fin.sum_univ_eq_sum_range (fun k => P k - P (k + 1)) n
          rw [this]
          have h := Finset.sum_range_sub' P n
          exact h
        rw [← hP0, ← hPn, ← htele_sum]
        exact Finset.sum_congr rfl fun k _ => hstep k
      rw [hsum]
      -- Sum of PSD matrices is PSD.
      have hterm_psd : ∀ k : Fin n, (tensorProdMat (hybrid k)).PosSemidef := fun k =>
        tensorProdMat_posSemidef fun i => by
          simp only [hybrid]; split_ifs
          · exact hA i
          · exact hBA i
          · exact hB i
      induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
      | empty => simpa using Matrix.PosSemidef.zero
      | cons k s hk ih =>
        rw [Finset.sum_cons]
        exact (hterm_psd k).add ih
    refine htele (fun i => (((1 - α : ℝ) : ℂ) • (ρ i).mat))
      (fun i => (regQuantumState hd α hα0 hα1.le (ρ i)).mat) ?_ ?_
    · intro i; exact (ρ i).posSemidef.smul (by exact_mod_cast (by linarith : (0 : ℝ) ≤ 1 - α))
    · intro i
      have hsub : (regQuantumState hd α hα0 hα1.le (ρ i)).mat - (((1 - α : ℝ) : ℂ) • (ρ i).mat) =
          (((α : ℝ) : ℂ) • (maxMixed d hd).mat) := by
        simp [regQuantumState]
      rw [hsub]
      exact (maxMixed d hd).posSemidef.smul (by exact_mod_cast hα0)
  have htr_le := trace_mul_le_of_posSemidef_sub hQ hdiff_psd
  rw [Matrix.trace_mul_comm Q, Matrix.trace_mul_comm Q, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at htr_le
  have hpow_pos : 0 < (1 - α) ^ n := pow_pos (by linarith) n
  have hmul := mul_le_mul_of_nonneg_left htr_le (inv_nonneg.mpr hpow_pos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hpow_pos.ne', one_mul] at hmul

end QuantumRegularization

section ClassicalRegularization

variable {X Ω : Type*} [MeasurableSpace Ω]

/-- Uniform mixture `|S|⁻¹ ∑_{x ∈ S} p_x` of a nonempty finite set of probability measures. -/
noncomputable def uniformMix (p : X → Measure Ω) (S : Finset X) : Measure Ω :=
  ((S.card : ℝ≥0∞)⁻¹) • ∑ x ∈ S, p x

private lemma measure_finset_sum_apply {ι : Type*} (S : Finset ι) (μ : ι → Measure Ω) (s : Set Ω) :
    (∑ x ∈ S, μ x) s = ∑ x ∈ S, μ x s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

lemma uniformMix_isProbabilityMeasure (p : X → Measure Ω) [∀ x, IsProbabilityMeasure (p x)]
    {S : Finset X} (hS : S.Nonempty) :
    IsProbabilityMeasure (uniformMix p S) := by
  constructor
  simp only [uniformMix, Measure.smul_apply, measure_finset_sum_apply,
    measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
  have h0 : (S.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hS).ne'
  exact ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top S.card)

lemma le_card_smul_uniformMix (p : X → Measure Ω) {S : Finset X} {x : X} (hx : x ∈ S) :
    p x ≤ (S.card : ℝ≥0∞) • uniformMix p S := by
  have h0 : (S.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨x, hx⟩).ne'
  have hsmul : (S.card : ℝ≥0∞) • uniformMix p S = ∑ y ∈ S, p y := by
    simp only [uniformMix, smul_smul, ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top S.card), one_smul]
  rw [hsmul]
  intro s
  rw [measure_finset_sum_apply]
  exact Finset.single_le_sum (f := fun y => p y s) (fun _ _ => bot_le) hx

private lemma rnDeriv_le_const_of_le_smul {ν μ : Measure Ω}
    [IsFiniteMeasure ν] [IsFiniteMeasure μ] {c : ℝ≥0∞} (hc : c ≠ ⊤) (hle : ν ≤ c • μ) :
    ∀ᵐ ω ∂μ, ν.rnDeriv μ ω ≤ c := by
  have hac : ν ≪ μ := hle.absolutelyContinuous.trans (Measure.AbsolutelyContinuous.rfl.smul_left _)
  rw [ae_iff]
  have hsub : {ω | ¬ ν.rnDeriv μ ω ≤ c} ⊆ ⋃ n : ℕ, {ω | c + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ ν.rnDeriv μ ω} := by
    intro ω hω
    have hlt : c < ν.rnDeriv μ ω := not_le.mp hω
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (tsub_pos_of_lt hlt).ne'
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    have h1 : c + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ c + (ν.rnDeriv μ ω - c) := by
      gcongr
      have : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ (n : ℝ≥0∞)⁻¹ := by
        cases n with
        | zero => simp
        | succ m =>
          exact ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ (m + 1))
      exact le_trans this hn.le
    rwa [add_tsub_cancel_of_le hlt.le] at h1
  refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
  set s := {ω | c + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ ν.rnDeriv μ ω}
  have hs : MeasurableSet s := measurableSet_le measurable_const (Measure.measurable_rnDeriv ν μ)
  have h1 : (c + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) * μ s ≤ c * μ s := by
    calc
      (c + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) * μ s = ∫⁻ _ in s, (c + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ∂μ :=
        (setLIntegral_const s (c + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹)).symm
      _ ≤ ∫⁻ ω in s, ν.rnDeriv μ ω ∂μ := setLIntegral_mono (Measure.measurable_rnDeriv ν μ) (fun ω hω => hω)
      _ = ν s := by rw [← withDensity_apply _ hs, Measure.withDensity_rnDeriv_eq ν μ hac]
      _ ≤ (c • μ) s := hle s
      _ = c * μ s := by simp
  by_contra hne
  have hlt : c < c + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    have hpos : (0 : ℝ≥0∞) < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
      ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top (n + 1))
    exact ENNReal.lt_add_right hc hpos.ne'
  have hstrict : μ s * c < μ s * (c + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) :=
    ENNReal.mul_lt_mul_right hne (measure_ne_top μ s) hlt
  rw [mul_comm (μ s), mul_comm (μ s)] at hstrict
  exact not_lt_of_ge h1 hstrict

/-- Regularized classical measure `(1 - α) p_x + α μ_S`. -/
noncomputable def regClassicalMeasure (p : X → Measure Ω) (S : Finset X) (α : ℝ) (x : X) : Measure Ω :=
  (ENNReal.ofReal (1 - α)) • p x + (ENNReal.ofReal α) • uniformMix p S

lemma regClassicalMeasure_isProbabilityMeasure (p : X → Measure Ω) [∀ x, IsProbabilityMeasure (p x)]
    {S : Finset X} (hS : S.Nonempty) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (x : X) :
    IsProbabilityMeasure (regClassicalMeasure p S α x) := by
  haveI := uniformMix_isProbabilityMeasure p hS
  constructor
  simp only [regClassicalMeasure, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    measure_univ, mul_one, ← ENNReal.ofReal_add (by linarith : 0 ≤ 1 - α) hα0]
  norm_num

/-- Pointwise-clamped density of `regClassicalMeasure p S α x` with respect to `uniformMix p S`:
everywhere bounded in `[α, |S|]`. -/
noncomputable def regClassicalDens (p : X → Measure Ω) (S : Finset X) (α : ℝ) (x : X) (ω : Ω) : ℝ :=
  (1 - α) * min (S.card : ℝ) (((p x).rnDeriv (uniformMix p S) ω).toReal) + α

lemma regClassicalDens_measurable (p : X → Measure Ω) (S : Finset X) (α : ℝ) (x : X) :
    Measurable (regClassicalDens p S α x) :=
  (measurable_const.mul (measurable_const.min (Measure.measurable_rnDeriv _ _).ennreal_toReal)).add
    measurable_const

lemma regClassicalDens_bounds (p : X → Measure Ω) {S : Finset X} (hS : S.Nonempty)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (x : X) (ω : Ω) :
    α ≤ regClassicalDens p S α x ω ∧ regClassicalDens p S α x ω ≤ (S.card : ℝ) := by
  unfold regClassicalDens
  have h1 : 0 ≤ min (S.card : ℝ) (((p x).rnDeriv (uniformMix p S) ω).toReal) :=
    le_min (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  have h2 : min (S.card : ℝ) (((p x).rnDeriv (uniformMix p S) ω).toReal) ≤ (S.card : ℝ) :=
    min_le_left _ _
  have hS1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.one_le_card.mpr hS
  constructor <;> nlinarith

lemma regClassicalMeasure_rnDeriv_eq (p : X → Measure Ω) [∀ x, IsProbabilityMeasure (p x)]
    {S : Finset X} (hS : S.Nonempty) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {x : X} (hx : x ∈ S) :
    (fun ω => ((regClassicalMeasure p S α x).rnDeriv (uniformMix p S) ω).toReal) =ᵐ[uniformMix p S]
      regClassicalDens p S α x := by
  haveI := uniformMix_isProbabilityMeasure p hS
  set μ := uniformMix p S
  have hle : p x ≤ (S.card : ℝ≥0∞) • μ := le_card_smul_uniformMix p hx
  have hac : p x ≪ μ := hle.absolutelyContinuous.trans (Measure.AbsolutelyContinuous.rfl.smul_left _)
  have hrn_le : ∀ᵐ ω ∂μ, (p x).rnDeriv μ ω ≤ (S.card : ℝ≥0∞) :=
    rnDeriv_le_const_of_le_smul (ENNReal.natCast_ne_top S.card) hle
  -- Show `regClassicalMeasure p S α x = μ.withDensity (fun ω => ENNReal.ofReal (regClassicalDens p S α x ω))`.
  have hwd : regClassicalMeasure p S α x =
      μ.withDensity (fun ω => ENNReal.ofReal (regClassicalDens p S α x ω)) := by
    have h1 : p x = μ.withDensity ((p x).rnDeriv μ) := (Measure.withDensity_rnDeriv_eq (p x) μ hac).symm
    have h2 : regClassicalMeasure p S α x =
        μ.withDensity (fun ω => ENNReal.ofReal (1 - α) * (p x).rnDeriv μ ω + ENNReal.ofReal α) := by
      have hadd := withDensity_add_left (μ := μ)
        (f := fun ω => ENNReal.ofReal (1 - α) * (p x).rnDeriv μ ω) (g := fun _ => ENNReal.ofReal α)
        (measurable_const.mul (Measure.measurable_rnDeriv _ _))
      have hcmul : μ.withDensity (fun ω => ENNReal.ofReal (1 - α) * (p x).rnDeriv μ ω) =
          ENNReal.ofReal (1 - α) • μ.withDensity ((p x).rnDeriv μ) := by
        refine Measure.ext fun s hs => ?_
        rw [withDensity_apply _ hs, Measure.smul_apply, withDensity_apply _ hs, smul_eq_mul,
          lintegral_const_mul _ (Measure.measurable_rnDeriv (p x) μ)]
      have hconst := withDensity_const (μ := μ) (ENNReal.ofReal α)
      calc
        regClassicalMeasure p S α x
          = ENNReal.ofReal (1 - α) • μ.withDensity ((p x).rnDeriv μ) + ENNReal.ofReal α • μ := by
              unfold regClassicalMeasure; rw [← h1]
        _ = μ.withDensity (fun ω => ENNReal.ofReal (1 - α) * (p x).rnDeriv μ ω) +
              μ.withDensity (fun _ => ENNReal.ofReal α) := by rw [← hcmul, ← hconst]
        _ = μ.withDensity (fun ω => ENNReal.ofReal (1 - α) * (p x).rnDeriv μ ω + ENNReal.ofReal α) :=
              hadd.symm
    rw [h2]
    refine withDensity_congr_ae ?_
    filter_upwards [hrn_le] with ω hω
    have hlt_top : (p x).rnDeriv μ ω ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top S.card) hω
    have htoReal_le : ((p x).rnDeriv μ ω).toReal ≤ (S.card : ℝ) := by
      have := ENNReal.toReal_mono (ENNReal.natCast_ne_top S.card) hω
      simpa using this
    unfold regClassicalDens
    rw [min_eq_right htoReal_le,
      ENNReal.ofReal_add (mul_nonneg (by linarith) ENNReal.toReal_nonneg) hα0,
      ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_toReal hlt_top]
  have hrn_eq := Measure.rnDeriv_withDensity μ
    ((regClassicalDens_measurable p S α x).ennreal_ofReal)
  rw [← hwd] at hrn_eq
  filter_upwards [hrn_eq] with ω hω
  rw [hω, ENNReal.toReal_ofReal (le_trans hα0 (regClassicalDens_bounds p hS hα0 hα1 x ω).1)]

/-- Classical KL divergence on regularized measures. -/
noncomputable def regClassicalKL (p : X → Measure Ω) (S : Finset X) (α : ℝ) (x y : X) : ℝ :=
  ∫ ω, regClassicalDens p S α x ω *
    (Real.log (regClassicalDens p S α x ω) - Real.log (regClassicalDens p S α y ω)) ∂(uniformMix p S)

/-- Classical KL–Hellinger inequality (eq. (6)) for regularized measures. -/
lemma regClassicalKL_ge_hellingerSq (p : X → Measure Ω) [∀ x, IsProbabilityMeasure (p x)]
    {S : Finset X} (hS : S.Nonempty) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    classicalHellingerSq (regClassicalMeasure p S α x) (regClassicalMeasure p S α y) ≤
      regClassicalKL p S α x y := by
  haveI := uniformMix_isProbabilityMeasure p hS
  haveI := regClassicalMeasure_isProbabilityMeasure p hS hα0.le hα1 x
  haveI := regClassicalMeasure_isProbabilityMeasure p hS hα0.le hα1 y
  set μ := uniformMix p S
  have hax : regClassicalMeasure p S α x ≪ μ := by
    have hpx : p x ≪ μ := (le_card_smul_uniformMix p hx).absolutelyContinuous.trans
      (Measure.AbsolutelyContinuous.rfl.smul_left _)
    intro s hs
    have hμs : uniformMix p S s = 0 := hs
    simp [regClassicalMeasure, hpx hs, hμs]
  have hay : regClassicalMeasure p S α y ≪ μ := by
    have hpy : p y ≪ μ := (le_card_smul_uniformMix p hy).absolutelyContinuous.trans
      (Measure.AbsolutelyContinuous.rfl.smul_left _)
    intro s hs
    have hμs : uniformMix p S s = 0 := hs
    simp [regClassicalMeasure, hpy hs, hμs]
  have hrx := regClassicalMeasure_rnDeriv_eq p hS hα0.le hα1 hx
  have hry := regClassicalMeasure_rnDeriv_eq p hS hα0.le hα1 hy
  -- `∫ regDens x dμ = 1`
  have hint_fx : ∫ ω, regClassicalDens p S α x ω ∂μ = 1 := by
    have h1 := Measure.integral_toReal_rnDeriv hax
    rw [integral_congr_ae hrx] at h1
    simpa [Measure.real] using h1
  have hAff : classicalAffinity (regClassicalMeasure p S α x) (regClassicalMeasure p S α y) =
      ∫ ω, Real.sqrt (regClassicalDens p S α x ω * regClassicalDens p S α y ω) ∂μ := by
    rw [classicalAffinity_eq_of_dominating _ _ μ hax hay]
    refine integral_congr_ae ?_
    filter_upwards [hrx, hry] with ω h1 h2
    rw [h1, h2]
  -- Boundedness implies integrability of both sides.
  have hfx_int : Integrable (regClassicalDens p S α x) μ :=
    (integrable_const (S.card : ℝ)).mono' (regClassicalDens_measurable p S α x).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_trans hα0.le (regClassicalDens_bounds p hS hα0.le hα1 x ω).1)]
        exact (regClassicalDens_bounds p hS hα0.le hα1 x ω).2)
  have hsqrt_int : Integrable (fun ω => Real.sqrt (regClassicalDens p S α x ω * regClassicalDens p S α y ω)) μ :=
    (integrable_const (S.card : ℝ)).mono'
      (((regClassicalDens_measurable p S α x).mul (regClassicalDens_measurable p S α y)).sqrt).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        have bx := regClassicalDens_bounds p hS hα0.le hα1 x ω
        have by' := regClassicalDens_bounds p hS hα0.le hα1 y ω
        have hmul : regClassicalDens p S α x ω * regClassicalDens p S α y ω ≤ (S.card : ℝ) ^ 2 := by
          rw [sq]; exact mul_le_mul bx.2 by'.2 (le_trans hα0.le by'.1) (Nat.cast_nonneg _)
        calc
          Real.sqrt (regClassicalDens p S α x ω * regClassicalDens p S α y ω)
            ≤ Real.sqrt ((S.card : ℝ) ^ 2) := Real.sqrt_le_sqrt hmul
          _ = (S.card : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _))
  have hkl_int : Integrable (fun ω => regClassicalDens p S α x ω *
      (Real.log (regClassicalDens p S α x ω) - Real.log (regClassicalDens p S α y ω))) μ := by
    set B := (S.card : ℝ) * (|Real.log α| + |Real.log (S.card : ℝ)|) * 2
    refine (integrable_const B).mono'
      ((regClassicalDens_measurable p S α x).mul
        ((regClassicalDens_measurable p S α x).log.sub (regClassicalDens_measurable p S α y).log)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    have bx := regClassicalDens_bounds p hS hα0.le hα1 x ω
    have by' := regClassicalDens_bounds p hS hα0.le hα1 y ω
    have hlog_bd : ∀ z, α ≤ z → z ≤ (S.card : ℝ) → |Real.log z| ≤ |Real.log α| + |Real.log (S.card : ℝ)| := by
      intro z hz1 hz2
      have h1 : Real.log α ≤ Real.log z := Real.log_le_log hα0 hz1
      have h2 : Real.log z ≤ Real.log (S.card : ℝ) := Real.log_le_log (lt_of_lt_of_le hα0 hz1) hz2
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (Real.log α), abs_nonneg (Real.log (S.card : ℝ))]
      · linarith [le_abs_self (Real.log (S.card : ℝ)), abs_nonneg (Real.log α)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_trans hα0.le bx.1)]
    have hdiff : |Real.log (regClassicalDens p S α x ω) - Real.log (regClassicalDens p S α y ω)| ≤
        (|Real.log α| + |Real.log (S.card : ℝ)|) * 2 := by
      have := abs_sub (Real.log (regClassicalDens p S α x ω)) (Real.log (regClassicalDens p S α y ω))
      linarith [hlog_bd _ bx.1 bx.2, hlog_bd _ by'.1 by'.2]
    calc
      regClassicalDens p S α x ω *
          |Real.log (regClassicalDens p S α x ω) - Real.log (regClassicalDens p S α y ω)|
        ≤ (S.card : ℝ) * ((|Real.log α| + |Real.log (S.card : ℝ)|) * 2) :=
            mul_le_mul bx.2 hdiff (abs_nonneg _) (Nat.cast_nonneg _)
      _ = B := by ring
  have h2fx : Integrable (fun ω => 2 * regClassicalDens p S α x ω) μ := hfx_int.const_mul 2
  have h2sqrt : Integrable (fun ω => 2 * Real.sqrt (regClassicalDens p S α x ω * regClassicalDens p S α y ω)) μ :=
    hsqrt_int.const_mul 2
  have hle_int : ∫ ω, (2 * regClassicalDens p S α x ω -
        2 * Real.sqrt (regClassicalDens p S α x ω * regClassicalDens p S α y ω)) ∂μ ≤
      regClassicalKL p S α x y :=
    integral_mono (h2fx.sub h2sqrt) hkl_int (fun ω =>
      scalar_kl_ge_hellinger (lt_of_lt_of_le hα0 (regClassicalDens_bounds p hS hα0.le hα1 x ω).1)
        (lt_of_lt_of_le hα0 (regClassicalDens_bounds p hS hα0.le hα1 y ω).1))
  rw [integral_sub h2fx h2sqrt, integral_const_mul,
    integral_const_mul, hint_fx, mul_one, ← hAff] at hle_int
  exact hle_int

/-- Classical second-moment bound (eq. (7)) for regularized measures. -/
lemma regClassical_second_moment_le (p : X → Measure Ω) [∀ x, IsProbabilityMeasure (p x)]
    {S : Finset X} (hS : S.Nonempty) {α M : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hM : 1 ≤ M)
    (hM_lo : |Real.log α| ≤ M) (hM_hi : |Real.log (S.card : ℝ)| ≤ M)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    ∫ ω, regClassicalDens p S α x ω *
      (Real.log (regClassicalDens p S α x ω) - Real.log (regClassicalDens p S α y ω)) ^ 2 ∂(uniformMix p S) ≤
    16 * M ^ 2 * classicalHellingerSq (regClassicalMeasure p S α x) (regClassicalMeasure p S α y) := by
  haveI := uniformMix_isProbabilityMeasure p hS
  haveI := regClassicalMeasure_isProbabilityMeasure p hS hα0.le hα1 x
  haveI := regClassicalMeasure_isProbabilityMeasure p hS hα0.le hα1 y
  set μ := uniformMix p S
  have hax : regClassicalMeasure p S α x ≪ μ := by
    have hpx : p x ≪ μ := (le_card_smul_uniformMix p hx).absolutelyContinuous.trans
      (Measure.AbsolutelyContinuous.rfl.smul_left _)
    intro s hs
    have hμs : uniformMix p S s = 0 := hs
    simp [regClassicalMeasure, hpx hs, hμs]
  have hay : regClassicalMeasure p S α y ≪ μ := by
    have hpy : p y ≪ μ := (le_card_smul_uniformMix p hy).absolutelyContinuous.trans
      (Measure.AbsolutelyContinuous.rfl.smul_left _)
    intro s hs
    have hμs : uniformMix p S s = 0 := hs
    simp [regClassicalMeasure, hpy hs, hμs]
  have hrx := regClassicalMeasure_rnDeriv_eq p hS hα0.le hα1 hx
  have hry := regClassicalMeasure_rnDeriv_eq p hS hα0.le hα1 hy
  have hlog_M : ∀ z, α ≤ z → z ≤ (S.card : ℝ) → |Real.log z| ≤ M := by
    intro z hz1 hz2
    have h1 : Real.log α ≤ Real.log z := Real.log_le_log hα0 hz1
    have h2 : Real.log z ≤ Real.log (S.card : ℝ) := Real.log_le_log (lt_of_lt_of_le hα0 hz1) hz2
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le (Real.log α)], by linarith [le_abs_self (Real.log (S.card : ℝ))]⟩
  have hhell : classicalHellingerSq (regClassicalMeasure p S α x) (regClassicalMeasure p S α y) =
      ∫ ω, (Real.sqrt (regClassicalDens p S α x ω) - Real.sqrt (regClassicalDens p S α y ω)) ^ 2 ∂μ := by
    rw [classicalHellingerSq_eq_integral _ _ μ hax hay]
    refine integral_congr_ae ?_
    filter_upwards [hrx, hry] with ω h1 h2
    rw [h1, h2]
  have hlhs_int : Integrable (fun ω => regClassicalDens p S α x ω *
      (Real.log (regClassicalDens p S α x ω) - Real.log (regClassicalDens p S α y ω)) ^ 2) μ := by
    refine (integrable_const ((S.card : ℝ) * (2 * M) ^ 2)).mono'
      ((regClassicalDens_measurable p S α x).mul
        (((regClassicalDens_measurable p S α x).log.sub
          (regClassicalDens_measurable p S α y).log).pow_const 2)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    have bx := regClassicalDens_bounds p hS hα0.le hα1 x ω
    have by' := regClassicalDens_bounds p hS hα0.le hα1 y ω
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_trans hα0.le bx.1) (sq_nonneg _))]
    have hd : |Real.log (regClassicalDens p S α x ω) - Real.log (regClassicalDens p S α y ω)| ≤ 2 * M := by
      have := abs_sub (Real.log (regClassicalDens p S α x ω)) (Real.log (regClassicalDens p S α y ω))
      linarith [hlog_M _ bx.1 bx.2, hlog_M _ by'.1 by'.2]
    have hsq : (Real.log (regClassicalDens p S α x ω) - Real.log (regClassicalDens p S α y ω)) ^ 2 ≤ (2 * M) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
    exact mul_le_mul bx.2 hsq (sq_nonneg _) (Nat.cast_nonneg _)
  have hrhs_int : Integrable (fun ω =>
      (Real.sqrt (regClassicalDens p S α x ω) - Real.sqrt (regClassicalDens p S α y ω)) ^ 2) μ := by
    refine (integrable_const (4 * (S.card : ℝ))).mono'
      (((regClassicalDens_measurable p S α x).sqrt.sub
        (regClassicalDens_measurable p S α y).sqrt).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    have bx := regClassicalDens_bounds p hS hα0.le hα1 x ω
    have by' := regClassicalDens_bounds p hS hα0.le hα1 y ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : Real.sqrt (regClassicalDens p S α x ω) ≤ Real.sqrt (S.card : ℝ) := Real.sqrt_le_sqrt bx.2
    have h2 : Real.sqrt (regClassicalDens p S α y ω) ≤ Real.sqrt (S.card : ℝ) := Real.sqrt_le_sqrt by'.2
    nlinarith [Real.sqrt_nonneg (regClassicalDens p S α x ω),
      Real.sqrt_nonneg (regClassicalDens p S α y ω), Real.sq_sqrt (Nat.cast_nonneg S.card)]
  rw [hhell, ← integral_const_mul]
  refine integral_mono hlhs_int (hrhs_int.const_mul (16 * M ^ 2)) fun ω => ?_
  have bx := regClassicalDens_bounds p hS hα0.le hα1 x ω
  have by' := regClassicalDens_bounds p hS hα0.le hα1 y ω
  exact scalar_var_le_hellinger (lt_of_lt_of_le hα0 bx.1) (lt_of_lt_of_le hα0 by'.1) hM
    (hlog_M _ bx.1 bx.2) (hlog_M _ by'.1 by'.2)

/-- Distance perturbation under classical regularization: `h(reg(p_x), p_x) ≤ √(2 α)`. -/
lemma classicalHellinger_reg_le (p : X → Measure Ω) [∀ x, IsProbabilityMeasure (p x)]
    {S : Finset X} (hS : S.Nonempty) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {x : X} (hx : x ∈ S) :
    classicalHellinger (regClassicalMeasure p S α x) (p x) ≤ Real.sqrt (2 * α) := by
  haveI := uniformMix_isProbabilityMeasure p hS
  haveI := regClassicalMeasure_isProbabilityMeasure p hS hα0 hα1 x
  set μ := uniformMix p S
  have hpx : p x ≪ μ := (le_card_smul_uniformMix p hx).absolutelyContinuous.trans
    (Measure.AbsolutelyContinuous.rfl.smul_left _)
  have hreg_ac : regClassicalMeasure p S α x ≪ μ := by
    intro s hs
    have hμs : uniformMix p S s = 0 := hs
    simp [regClassicalMeasure, hpx hs, hμs]
  have hrx := regClassicalMeasure_rnDeriv_eq p hS hα0 hα1 hx
  have hle_rn : ∀ᵐ ω ∂μ, ((p x).rnDeriv μ ω).toReal ≤ (S.card : ℝ) := by
    have h1 := rnDeriv_le_const_of_le_smul (ENNReal.natCast_ne_top S.card) (le_card_smul_uniformMix p hx)
    filter_upwards [h1] with ω hω1
    simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top S.card) hω1
  have hsq_le : classicalHellingerSq (regClassicalMeasure p S α x) (p x) ≤ 2 * α := by
    rw [classicalHellingerSq_eq_integral _ _ μ hreg_ac hpx]
    have hfx_int : Integrable (fun ω => ((p x).rnDeriv μ ω).toReal) μ :=
      integrable_toReal_rnDeriv_prob (p x) μ
    have hfx_sum : ∫ ω, ((p x).rnDeriv μ ω).toReal ∂μ = 1 := by
      simpa [Measure.real] using Measure.integral_toReal_rnDeriv hpx
    have hae_le : (fun ω => (Real.sqrt ((regClassicalMeasure p S α x).rnDeriv μ ω).toReal -
          Real.sqrt ((p x).rnDeriv μ ω).toReal) ^ 2) ≤ᵐ[μ]
        fun ω => α * (1 + ((p x).rnDeriv μ ω).toReal) := by
      filter_upwards [hrx, hle_rn] with ω h1 h2
      rw [h1]
      have hd : regClassicalDens p S α x ω = (1 - α) * ((p x).rnDeriv μ ω).toReal + α := by
        unfold regClassicalDens; rw [min_eq_right h2]
      have hnn1 : 0 ≤ regClassicalDens p S α x ω := le_trans hα0 (regClassicalDens_bounds p hS hα0 hα1 x ω).1
      have hnn2 : 0 ≤ ((p x).rnDeriv μ ω).toReal := ENNReal.toReal_nonneg
      calc
        (Real.sqrt (regClassicalDens p S α x ω) - Real.sqrt ((p x).rnDeriv μ ω).toReal) ^ 2
          ≤ |regClassicalDens p S α x ω - ((p x).rnDeriv μ ω).toReal| := sq_sub_sqrt_le_abs_sub hnn1 hnn2
        _ = α * |1 - ((p x).rnDeriv μ ω).toReal| := by
            rw [hd, show (1 - α) * ((p x).rnDeriv μ ω).toReal + α - ((p x).rnDeriv μ ω).toReal =
              α * (1 - ((p x).rnDeriv μ ω).toReal) by ring, abs_mul, abs_of_nonneg hα0]
        _ ≤ α * (1 + ((p x).rnDeriv μ ω).toReal) := by
            refine mul_le_mul_of_nonneg_left ?_ hα0
            have := abs_sub (1 : ℝ) ((p x).rnDeriv μ ω).toReal
            rw [abs_of_nonneg zero_le_one, abs_of_nonneg hnn2] at this
            exact this
    have hlhs_int : Integrable (fun ω => (Real.sqrt ((regClassicalMeasure p S α x).rnDeriv μ ω).toReal -
        Real.sqrt ((p x).rnDeriv μ ω).toReal) ^ 2) μ := by
      have h1 : Integrable (fun ω => ((regClassicalMeasure p S α x).rnDeriv μ ω).toReal) μ :=
        integrable_toReal_rnDeriv_prob _ μ
      have h2 := integrable_sqrt_rnDeriv_mul (regClassicalMeasure p S α x) (p x) μ
      have heq : (fun ω => (Real.sqrt ((regClassicalMeasure p S α x).rnDeriv μ ω).toReal -
          Real.sqrt ((p x).rnDeriv μ ω).toReal) ^ 2) =
          fun ω => ((regClassicalMeasure p S α x).rnDeriv μ ω).toReal + ((p x).rnDeriv μ ω).toReal -
            2 * Real.sqrt (((regClassicalMeasure p S α x).rnDeriv μ ω).toReal * ((p x).rnDeriv μ ω).toReal) := by
        funext ω
        rw [sub_sq, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg,
          Real.sqrt_mul ENNReal.toReal_nonneg]; ring
      rw [heq]; exact (h1.add hfx_int).sub (h2.const_mul 2)
    have hrhs_int : Integrable (fun ω => α * (1 + ((p x).rnDeriv μ ω).toReal)) μ :=
      ((integrable_const (1 : ℝ)).add hfx_int).const_mul α
    calc
      ∫ ω, (Real.sqrt ((regClassicalMeasure p S α x).rnDeriv μ ω).toReal -
          Real.sqrt ((p x).rnDeriv μ ω).toReal) ^ 2 ∂μ
        ≤ ∫ ω, α * (1 + ((p x).rnDeriv μ ω).toReal) ∂μ := integral_mono_ae hlhs_int hrhs_int hae_le
      _ = α * (1 + 1) := by
          rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) hfx_int,
            integral_const, smul_eq_mul, mul_one, Measure.real, measure_univ, ENNReal.toReal_one, hfx_sum]
      _ = 2 * α := by ring
  unfold classicalHellinger
  exact Real.sqrt_le_sqrt hsq_le

/-- Monotonicity of `Measure.pi` for finite measures: if `∀ i, μ i ≤ ν i`, then `Measure.pi μ ≤ Measure.pi ν`. -/
lemma measure_pi_mono {n : ℕ} (μ ν : Fin n → Measure Ω)
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)]
    (hle : ∀ i, μ i ≤ ν i) :
    Measure.pi μ ≤ Measure.pi ν := by
  induction n with
  | zero =>
    intro s
    have h1 : Measure.pi μ = Measure.dirac (fun i : Fin 0 => Fin.elim0 i) := by
      refine Measure.pi_eq (α := fun _ : Fin 0 => Ω) (μ := μ) fun t _ => ?_
      simp [Measure.dirac_apply]
    have h2 : Measure.pi ν = Measure.dirac (fun i : Fin 0 => Fin.elim0 i) := by
      refine Measure.pi_eq (α := fun _ : Fin 0 => Ω) (μ := ν) fun t _ => ?_
      simp [Measure.dirac_apply]
    rw [h1, h2]
  | succ n ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω) 0).symm
    have hmp_μ : MeasurePreserving e ((μ 0).prod (Measure.pi fun i : Fin n => μ i.succ)) (Measure.pi μ) :=
      (measurePreserving_piFinSuccAbove (α := fun _ : Fin (n + 1) => Ω) μ 0).symm
    have hmp_ν : MeasurePreserving e ((ν 0).prod (Measure.pi fun i : Fin n => ν i.succ)) (Measure.pi ν) :=
      (measurePreserving_piFinSuccAbove (α := fun _ : Fin (n + 1) => Ω) ν 0).symm
    rw [← hmp_μ.map_eq, ← hmp_ν.map_eq]
    exact Measure.map_mono (Measure.prod_mono (hle 0) (ih (fun i => μ i.succ) (fun i => ν i.succ) (fun i => hle i.succ))) e.measurable

/-- Multiplicative transfer on `Measure.pi` for regularized classical measures:
for any measurable set `E`, `((⊗ p) E).toReal ≤ (1 - α)⁻ⁿ ((⊗ reg) E).toReal`. -/
lemma classical_pi_transfer {n : ℕ} (p : X → Measure Ω) [∀ x, IsProbabilityMeasure (p x)]
    (S : Fin n → Finset X) (hS : ∀ i, (S i).Nonempty) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (w : Fin n → X) (E : Set (Fin n → Ω)) :
    ((Measure.pi fun i => p (w i)) E).toReal ≤
      ((1 - α) ^ n)⁻¹ * ((Measure.pi fun i => regClassicalMeasure p (S i) α (w i)) E).toReal := by
  haveI : ∀ i, IsProbabilityMeasure (regClassicalMeasure p (S i) α (w i)) :=
    fun i => regClassicalMeasure_isProbabilityMeasure p (hS i) hα0 hα1.le (w i)
  haveI : ∀ i, IsFiniteMeasure (ENNReal.ofReal (1 - α) • p (w i)) := fun i => by
    constructor
    simp [Measure.smul_apply, measure_univ]
  have hle_coord : ∀ i : Fin n,
      ENNReal.ofReal (1 - α) • p (w i) ≤ regClassicalMeasure p (S i) α (w i) :=
    fun i => Measure.le_add_right le_rfl
  have hpi_le : ENNReal.ofReal ((1 - α) ^ n) • Measure.pi (fun i => p (w i)) ≤
      Measure.pi (fun i => regClassicalMeasure p (S i) α (w i)) := by
    have hsmul : ENNReal.ofReal ((1 - α) ^ n) • Measure.pi (fun i => p (w i)) =
        Measure.pi (fun i => ENNReal.ofReal (1 - α) • p (w i)) := by
      refine (Measure.pi_eq (α := fun _ : Fin n => Ω) (μ := fun i => ENNReal.ofReal (1 - α) • p (w i))
        fun s hs => ?_).symm
      simp only [Measure.smul_apply, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow (by linarith : 0 ≤ 1 - α)]
    rw [hsmul]
    exact measure_pi_mono _ _ hle_coord
  have hE := hpi_le E
  simp only [Measure.smul_apply, smul_eq_mul] at hE
  have hreal := ENNReal.toReal_mono (measure_ne_top _ E) hE
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (by linarith) n)] at hreal
  have hpow_pos : 0 < (1 - α) ^ n := pow_pos (by linarith) n
  have hmul := mul_le_mul_of_nonneg_left hreal (inv_nonneg.mpr hpow_pos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hpow_pos.ne', one_mul] at hmul

end ClassicalRegularization

end InfoTheory.PaperProofs.IdentificationEntropy
