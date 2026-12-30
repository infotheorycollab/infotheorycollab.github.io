import InfoTheory.PaperProofs.BosonicGaussianMixtureThresholdsSupport.Midpoint
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! Lemma 1(b): normalized s-power covariance identity, lower bound on ell(w, s),
strict monotonicity of w arccoth(w) - 1, and exact half-power evaluation. -/

namespace InfoTheory.PaperProofs.BosonicGaussianMixtureThresholds

open Matrix

noncomputable section

/-- The standard 2n × 2n symplectic form Ω = [[0, I], [-I, 0]] on n ⊕ n. -/
def sympForm (n : Type*) [Fintype n] [DecidableEq n] : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks 0 (1 : Matrix n n ℝ) (-1 : Matrix n n ℝ) 0

theorem sympForm_transpose (n : Type*) [Fintype n] [DecidableEq n] :
    (sympForm n)ᵀ = -sympForm n := by
  ext (i | i) (j | j) <;> simp [sympForm, Matrix.one_apply, eq_comm]

theorem sympForm_mul_transpose (n : Type*) [Fintype n] [DecidableEq n] :
    sympForm n * (sympForm n)ᵀ = 1 := by
  rw [sympForm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

theorem sympForm_transpose_mul (n : Type*) [Fintype n] [DecidableEq n] :
    (sympForm n)ᵀ * sympForm n = 1 := by
  rw [sympForm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

theorem sympForm_isUnit (n : Type*) [Fintype n] [DecidableEq n] :
    IsUnit (sympForm n) :=
  ⟨⟨sympForm n, (sympForm n)ᵀ, sympForm_mul_transpose n, sympForm_transpose_mul n⟩, rfl⟩

/-- The scalar power-covariance coefficient ell(w, s) = (w coth(s arccoth w) - w²) / (w² - 1). -/
def ell (w s : ℝ) : ℝ :=
  (w * (Real.cosh (s * arccoth w) / Real.sinh (s * arccoth w)) - w ^ 2) / (w ^ 2 - 1)

theorem arccoth_pos_of_one_lt {w : ℝ} (hw : 1 < w) : 0 < arccoth w := by
  have hden : 0 < w - 1 := sub_pos.mpr hw
  have hratio : 1 < (w + 1) / (w - 1) := (lt_div_iff₀ hden).mpr (by linarith)
  exact div_pos (Real.log_pos hratio) (by norm_num)

theorem coth_arccoth {w : ℝ} (hw : 1 < w) :
    Real.cosh (arccoth w) / Real.sinh (arccoth w) = w := by
  have hpos : 0 < (w + 1) / (w - 1) := div_pos (by linarith) (sub_pos.mpr hw)
  have hexp : Real.exp (2 * arccoth w) = (w + 1) / (w - 1) := by
    unfold arccoth
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.exp_log hpos]
  have hne : Real.exp (arccoth w) ≠ 0 := Real.exp_ne_zero _
  have hsq : Real.exp (arccoth w) * Real.exp (arccoth w) = (w + 1) / (w - 1) := by
    rw [← Real.exp_add, ← two_mul, hexp]
  rw [Real.cosh_eq, Real.sinh_eq]
  have hnum : (Real.exp (arccoth w) + Real.exp (-arccoth w)) / 2 =
      (Real.exp (arccoth w) * Real.exp (arccoth w) + 1) / (2 * Real.exp (arccoth w)) := by
    rw [Real.exp_neg]
    field_simp [hne]
  have hden : (Real.exp (arccoth w) - Real.exp (-arccoth w)) / 2 =
      (Real.exp (arccoth w) * Real.exp (arccoth w) - 1) / (2 * Real.exp (arccoth w)) := by
    rw [Real.exp_neg]
    field_simp [hne]
  rw [hnum, hden, hsq]
  have hw1 : w - 1 ≠ 0 := (sub_pos.mpr hw).ne'
  field_simp [hw1, hne]
  ring

theorem sinh_arccoth_sq {w : ℝ} (hw : 1 < w) :
    Real.sinh (arccoth w) ^ 2 = 1 / (w ^ 2 - 1) := by
  have hsinh : Real.sinh (arccoth w) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (arccoth_pos_of_one_lt hw)).ne'
  have hcoth := coth_arccoth hw
  have hcosh : Real.cosh (arccoth w) = w * Real.sinh (arccoth w) :=
    (div_eq_iff hsinh).mp hcoth
  have hsq := Real.cosh_sq_sub_sinh_sq (arccoth w)
  rw [hcosh, mul_pow] at hsq
  have hw2 : w ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp [hw2]
  nlinarith only [hsq]

theorem sinh_arccoth {w : ℝ} (hw : 1 < w) :
    Real.sinh (arccoth w) = 1 / Real.sqrt (w ^ 2 - 1) := by
  have hpos : 0 < Real.sinh (arccoth w) := Real.sinh_pos_iff.mpr (arccoth_pos_of_one_lt hw)
  have hw2 : 0 < w ^ 2 - 1 := by nlinarith
  apply (sq_eq_sq₀ hpos.le (by positivity)).mp
  rw [sinh_arccoth_sq hw, div_pow, one_pow, Real.sq_sqrt hw2.le]

theorem cosh_arccoth {w : ℝ} (hw : 1 < w) :
    Real.cosh (arccoth w) = w / Real.sqrt (w ^ 2 - 1) := by
  have hsinh := sinh_arccoth hw
  have hcoth := coth_arccoth hw
  have hne : Real.sinh (arccoth w) ≠ 0 := (Real.sinh_pos_iff.mpr (arccoth_pos_of_one_lt hw)).ne'
  calc
    Real.cosh (arccoth w) = w * Real.sinh (arccoth w) := (div_eq_iff hne).mp hcoth
    _ = w / Real.sqrt (w ^ 2 - 1) := by rw [hsinh]; ring

/-- Exact half-power evaluation: coth((1/2) arccoth w) = w + sqrt(w² - 1). -/
theorem coth_half_arccoth {w : ℝ} (hw : 1 < w) :
    Real.cosh ((1 / 2 : ℝ) * arccoth w) / Real.sinh ((1 / 2 : ℝ) * arccoth w) =
      w + Real.sqrt (w ^ 2 - 1) := by
  set ξ := arccoth w
  have hξ : 0 < ξ := arccoth_pos_of_one_lt hw
  have hhalf : 0 < (1 / 2 : ℝ) * ξ := by positivity
  have hsh : 0 < Real.sinh ((1 / 2 : ℝ) * ξ) := Real.sinh_pos_iff.mpr hhalf
  have hch : 0 < Real.cosh ((1 / 2 : ℝ) * ξ) := Real.cosh_pos _
  have h2 : (2 : ℝ) * ((1 / 2 : ℝ) * ξ) = ξ := by ring
  have hsinh2 : Real.sinh ξ = 2 * Real.sinh ((1 / 2 : ℝ) * ξ) * Real.cosh ((1 / 2 : ℝ) * ξ) := by
    have := Real.sinh_two_mul ((1 / 2 : ℝ) * ξ)
    rwa [h2] at this
  have hcosh2 : Real.cosh ξ = 2 * Real.cosh ((1 / 2 : ℝ) * ξ) ^ 2 - 1 := by
    have h1 := Real.cosh_two_mul ((1 / 2 : ℝ) * ξ)
    have hsq := Real.cosh_sq_sub_sinh_sq ((1 / 2 : ℝ) * ξ)
    rw [h2] at h1
    nlinarith only [h1, hsq]
  have hratio : Real.cosh ((1 / 2 : ℝ) * ξ) / Real.sinh ((1 / 2 : ℝ) * ξ) =
      (Real.cosh ξ + 1) / Real.sinh ξ := by
    rw [hcosh2, hsinh2]
    field_simp [hsh.ne', hch.ne']
    ring
  rw [hratio, cosh_arccoth hw, sinh_arccoth hw]
  have hsq : 0 < Real.sqrt (w ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  field_simp [hsq.ne']

/-- Exact half-power formula: ell(w, 1/2) = w / sqrt(w² - 1). -/
theorem ell_half {w : ℝ} (hw : 1 < w) :
    ell w (1 / 2) = w / Real.sqrt (w ^ 2 - 1) := by
  unfold ell
  rw [coth_half_arccoth hw]
  have hsq : 0 < w ^ 2 - 1 := by nlinarith
  have hsqrt : Real.sqrt (w ^ 2 - 1) ^ 2 = w ^ 2 - 1 := Real.sq_sqrt hsq.le
  have hne : Real.sqrt (w ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hsq).ne'
  rw [div_eq_div_iff hsq.ne' hne]
  calc (w * (w + Real.sqrt (w ^ 2 - 1)) - w ^ 2) * Real.sqrt (w ^ 2 - 1)
      = w * Real.sqrt (w ^ 2 - 1) ^ 2 := by ring
    _ = w * (w ^ 2 - 1) := by rw [hsqrt]

/-- Lemma 1(b), identity (10): for any n-mode Gaussian covariance V = S D Sᵀ
with symplectic S and symplectic spectrum in {w, 1} (w > 1), the normalized s-power
covariance equals (1 + ell) V - ell Ω V⁻¹ Ωᵀ. -/
theorem power_covariance_identity {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix (n ⊕ n) (n ⊕ n) ℝ) (hS : S * sympForm n * Sᵀ = sympForm n)
    (spec : n → ℝ) {w s : ℝ} (hw : 1 < w) (_hs : 0 < s)
    (hspec : ∀ i, spec i = w ∨ spec i = 1) :
    let D : Matrix (n ⊕ n) (n ⊕ n) ℝ := Matrix.diagonal (Sum.elim spec spec)
    let cw := Real.cosh (s * arccoth w) / Real.sinh (s * arccoth w)
    let Ds : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
      Matrix.diagonal (Sum.elim (fun i => if spec i = 1 then 1 else cw)
        (fun i => if spec i = 1 then 1 else cw))
    let V := S * D * Sᵀ
    S * Ds * Sᵀ =
      (1 + ell w s) • V - ell w s • (sympForm n * V⁻¹ * (sympForm n)ᵀ) := by
  intro D cw Ds V
  have hspec_pos : ∀ i, 0 < spec i := by
    intro i; rcases hspec i with hi | hi <;> linarith
  have hspec_ne : ∀ i, spec i ≠ 0 := fun i => (hspec_pos i).ne'
  have hS_unit : IsUnit S := by
    have h1 : IsUnit (S * sympForm n * Sᵀ) := by rw [hS]; exact sympForm_isUnit n
    have h2 : IsUnit (S * (sympForm n * Sᵀ)) := by simpa [Matrix.mul_assoc] using h1
    exact isUnit_of_mul_isUnit_left h2
  have hST_unit : IsUnit Sᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hS_unit
  have hD_unit : IsUnit D := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    refine IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun x _ => ?_)
    cases x with
    | inl i => exact hspec_ne i
    | inr i => exact hspec_ne i
  have hS_inv : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det _).mp hS_unit)
  have hS_inv' : S⁻¹ * S = 1 :=
    Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det _).mp hS_unit)
  have hST_inv : Sᵀ * Sᵀ⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Sᵀ ((Matrix.isUnit_iff_isUnit_det _).mp hST_unit)
  have hΩSTinv : sympForm n * Sᵀ⁻¹ = S * sympForm n := by
    calc
      sympForm n * Sᵀ⁻¹ = (S * sympForm n * Sᵀ) * Sᵀ⁻¹ := by rw [hS]
      _ = S * sympForm n * (Sᵀ * Sᵀ⁻¹) := by simp [Matrix.mul_assoc]
      _ = S * sympForm n := by rw [hST_inv, Matrix.mul_one]
  have hSinvΩT : S⁻¹ * (sympForm n)ᵀ = (sympForm n)ᵀ * Sᵀ := by
    have h3 : S⁻¹ * sympForm n = sympForm n * Sᵀ := by
      calc
        S⁻¹ * sympForm n = S⁻¹ * (S * sympForm n * Sᵀ) := by rw [hS]
        _ = (S⁻¹ * S) * sympForm n * Sᵀ := by simp [Matrix.mul_assoc]
        _ = sympForm n * Sᵀ := by rw [hS_inv', Matrix.one_mul]
    rw [sympForm_transpose, Matrix.mul_neg, Matrix.neg_mul, h3]
  have hD_inv : D⁻¹ = Matrix.diagonal (Sum.elim (fun i => (spec i)⁻¹) (fun i => (spec i)⁻¹)) := by
    have hmul : D * Matrix.diagonal (Sum.elim (fun i => (spec i)⁻¹) (fun i => (spec i)⁻¹)) = 1 := by
      ext (i | i) (j | j)
      · by_cases hij : i = j
        · subst hij; simp [D, Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply, hspec_ne]
        · simp [D, Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply, hij]
      · simp [D, Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      · simp [D, Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      · by_cases hij : i = j
        · subst hij; simp [D, Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply, hspec_ne]
        · simp [D, Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply, hij]
    exact Matrix.inv_eq_right_inv hmul
  have hV_inv : V⁻¹ = Sᵀ⁻¹ * D⁻¹ * S⁻¹ := by
    have hmul : V * (Sᵀ⁻¹ * D⁻¹ * S⁻¹) = 1 := by
      have hDmul : D * D⁻¹ = 1 :=
        Matrix.mul_nonsing_inv D ((Matrix.isUnit_iff_isUnit_det _).mp hD_unit)
      calc
        V * (Sᵀ⁻¹ * D⁻¹ * S⁻¹) = S * D * (Sᵀ * Sᵀ⁻¹) * D⁻¹ * S⁻¹ := by
          simp [V, Matrix.mul_assoc]
        _ = S * (D * D⁻¹) * S⁻¹ := by rw [hST_inv, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = S * S⁻¹ := by rw [hDmul, Matrix.mul_one]
        _ = 1 := hS_inv
    exact Matrix.inv_eq_right_inv hmul
  have hΩDinv : sympForm n * D⁻¹ * (sympForm n)ᵀ = D⁻¹ := by
    rw [hD_inv]
    have hdiag : Matrix.diagonal (Sum.elim (fun i => (spec i)⁻¹) (fun i => (spec i)⁻¹)) =
        Matrix.fromBlocks (Matrix.diagonal fun i => (spec i)⁻¹) 0 0
          (Matrix.diagonal fun i => (spec i)⁻¹) := by
      ext (i | i) (j | j) <;> simp [Matrix.diagonal_apply]
    rw [hdiag, sympForm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp
  have hΩVinv : sympForm n * V⁻¹ * (sympForm n)ᵀ = S * D⁻¹ * Sᵀ := by
    calc
      sympForm n * V⁻¹ * (sympForm n)ᵀ
          = (sympForm n * Sᵀ⁻¹) * D⁻¹ * (S⁻¹ * (sympForm n)ᵀ) := by
              rw [hV_inv]; simp [Matrix.mul_assoc]
      _ = (S * sympForm n) * D⁻¹ * ((sympForm n)ᵀ * Sᵀ) := by rw [hΩSTinv, hSinvΩT]
      _ = S * (sympForm n * D⁻¹ * (sympForm n)ᵀ) * Sᵀ := by simp [Matrix.mul_assoc]
      _ = S * D⁻¹ * Sᵀ := by rw [hΩDinv]
  have hDs : Ds = (1 + ell w s) • D - ell w s • D⁻¹ := by
    rw [hD_inv]
    have hw2 : w ^ 2 - 1 ≠ 0 := by nlinarith
    have hw0 : w ≠ 0 := by linarith
    have hell : (1 + ell w s) * w - ell w s * w⁻¹ = cw := by
      dsimp [ell, cw]
      field_simp [hw2, hw0]
      ring
    ext (i | i) (j | j)
    · by_cases hij : i = j
      · subst hij
        simp only [Ds, D, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
          Sum.elim_inl, smul_eq_mul]
        rcases hspec i with hi | hi
        · have hwne : w ≠ 1 := by linarith
          simp only [hi, hwne, ↓reduceIte]
          exact hell.symm
        · simp only [hi, ↓reduceIte, inv_one, mul_one]
          ring
      · simp [Ds, D, hij]
    · simp [Ds, D]
    · simp [Ds, D]
    · by_cases hij : i = j
      · subst hij
        simp only [Ds, D, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
          Sum.elim_inr, smul_eq_mul]
        rcases hspec i with hi | hi
        · have hwne : w ≠ 1 := by linarith
          simp only [hi, hwne, ↓reduceIte]
          exact hell.symm
        · simp only [hi, ↓reduceIte, inv_one, mul_one]
          ring
      · simp [Ds, D, hij]
  rw [hΩVinv, hDs]
  simp [V, Matrix.mul_sub, Matrix.sub_mul]

/-- Auxiliary: sinh u > u for all u > 0. -/
theorem sinh_gt_self {u : ℝ} (hu : 0 < u) : u < Real.sinh u := by
  let f : ℝ → ℝ := fun x => Real.sinh x - x
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < deriv f x := by
    intro x hx
    have hf : HasDerivAt f (Real.cosh x - 1) x := (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
    rw [hf.deriv]
    have hch : 1 < Real.cosh x := by
      have hsq := Real.cosh_sq_sub_sinh_sq x
      have hsh : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
      have hcp : 0 < Real.cosh x := Real.cosh_pos x
      nlinarith
    linarith
  have hcont : ContinuousOn f (Set.Ici 0) := by dsimp [f]; fun_prop
  have hstrict : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont ?_
    intro x hx
    rw [interior_Ici] at hx
    exact hderiv x hx
  have h0 : f 0 < f u := hstrict (le_rfl : (0 : ℝ) ≤ 0) hu.le hu
  dsimp [f] at h0
  rw [Real.sinh_zero] at h0
  linarith

/-- Auxiliary: sinh(r * ξ) < r * sinh ξ for r ∈ (0, 1) and ξ > 0. -/
theorem sinh_mul_lt_mul_sinh {r ξ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hξ : 0 < ξ) :
    Real.sinh (r * ξ) < r * Real.sinh ξ := by
  let g : ℝ → ℝ := fun x => Real.sinh x / x
  have hnum_pos : ∀ x > 0, 0 < x * Real.cosh x - Real.sinh x := by
    intro x hx
    let h : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
    have hh : StrictMonoOn h (Set.Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by dsimp [h]; fun_prop) ?_
      intro t ht
      rw [interior_Ici] at ht
      have h1 : HasDerivAt (fun y => y * Real.cosh y) (1 * Real.cosh t + t * Real.sinh t) t :=
        (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
      have h2 : HasDerivAt h (t * Real.sinh t) t := by
        convert h1.sub (Real.hasDerivAt_sinh t) using 1
        ring
      rw [h2.deriv]
      exact mul_pos ht (Real.sinh_pos_iff.mpr ht)
    have h0 : h 0 < h x := hh (le_rfl : (0 : ℝ) ≤ 0) hx.le hx
    dsimp [h] at h0
    rw [zero_mul, Real.sinh_zero] at h0
    linarith
  have hg : StrictMonoOn g (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun x hx => (Real.continuous_sinh.continuousWithinAt).div continuousWithinAt_id
        (Set.mem_Ioi.mp hx).ne') ?_
    intro x hx
    rw [interior_Ioi] at hx
    have h1 : HasDerivAt g ((Real.cosh x * x - Real.sinh x * 1) / x ^ 2) x :=
      (Real.hasDerivAt_sinh x).div (hasDerivAt_id x) hx.ne'
    rw [h1.deriv]
    have hpos := hnum_pos x hx
    exact div_pos (by linarith) (sq_pos_of_pos hx)
  have hrx : 0 < r * ξ := mul_pos hr0 hξ
  have hrx_lt : r * ξ < ξ := by nlinarith
  have hlt : g (r * ξ) < g ξ := hg hrx hξ hrx_lt
  dsimp [g] at hlt
  rw [div_lt_div_iff₀ hrx hξ] at hlt
  have hmul : Real.sinh (r * ξ) * ξ < r * Real.sinh ξ * ξ := by linarith
  exact lt_of_mul_lt_mul_right hmul hξ.le

/-- Lemma 1(b), inequality (11): ell(w, s) > w arccoth(w) (1/s - 1) for w > 1, s ∈ (0, 1). -/
theorem ell_gt_arccoth_mul {w s : ℝ} (hw : 1 < w) (hs0 : 0 < s) (hs1 : s < 1) :
    w * arccoth w * (1 / s - 1) < ell w s := by
  set ξ := arccoth w
  have hξ : 0 < ξ := arccoth_pos_of_one_lt hw
  have hshξ : 0 < Real.sinh ξ := Real.sinh_pos_iff.mpr hξ
  have hchξ : 0 < Real.cosh ξ := Real.cosh_pos ξ
  have hell_eq : ell w s =
      Real.sinh ξ * Real.cosh ξ *
        (Real.cosh (s * ξ) / Real.sinh (s * ξ) - Real.cosh ξ / Real.sinh ξ) := by
    unfold ell
    have hsq := sinh_arccoth_sq hw
    have hc := coth_arccoth hw
    have hch : Real.cosh ξ = w * Real.sinh ξ := (div_eq_iff hshξ.ne').mp hc
    have hinv : 1 / (w ^ 2 - 1) = Real.sinh ξ ^ 2 := hsq.symm
    calc
      (w * (Real.cosh (s * ξ) / Real.sinh (s * ξ)) - w ^ 2) / (w ^ 2 - 1)
          = (1 / (w ^ 2 - 1)) * (w * (Real.cosh (s * ξ) / Real.sinh (s * ξ)) - w ^ 2) := by ring
      _ = Real.sinh ξ ^ 2 * (w * (Real.cosh (s * ξ) / Real.sinh (s * ξ)) - w ^ 2) := by rw [hinv]
      _ = Real.sinh ξ * Real.cosh ξ *
            (Real.cosh (s * ξ) / Real.sinh (s * ξ) - Real.cosh ξ / Real.sinh ξ) := by
          rw [hc, hch]; ring
  rw [hell_eq]
  let h : ℝ → ℝ := fun t =>
    Real.sinh ξ * (Real.cosh (t * ξ) / Real.sinh (t * ξ)) - (ξ / Real.sinh ξ) * t⁻¹
  have h_deriv : ∀ t > 0, HasDerivAt h
      (Real.sinh ξ * (-ξ / Real.sinh (t * ξ) ^ 2) - (ξ / Real.sinh ξ) * (-(t ^ 2)⁻¹)) t := by
    intro t ht0
    have hst : 0 < Real.sinh (t * ξ) := Real.sinh_pos_iff.mpr (mul_pos ht0 hξ)
    have h_coth : HasDerivAt (fun x => Real.cosh (x * ξ) / Real.sinh (x * ξ))
        (-ξ / Real.sinh (t * ξ) ^ 2) t := by
      have hc' : HasDerivAt (fun x => Real.cosh (x * ξ)) (Real.sinh (t * ξ) * ξ) t := by
        have := (Real.hasDerivAt_cosh (t * ξ)).comp t ((hasDerivAt_id t).mul_const ξ)
        simpa [Function.comp_def] using this
      have hs' : HasDerivAt (fun x => Real.sinh (x * ξ)) (Real.cosh (t * ξ) * ξ) t := by
        have := (Real.hasDerivAt_sinh (t * ξ)).comp t ((hasDerivAt_id t).mul_const ξ)
        simpa [Function.comp_def] using this
      have hdiv := hc'.div hs' hst.ne'
      convert hdiv using 1
      have hsq := Real.cosh_sq_sub_sinh_sq (t * ξ)
      field_simp [hst.ne']
      rw [mul_comm ξ t]; linarith
    have h_inv : HasDerivAt (fun x : ℝ => x⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht0.ne'
    exact (h_coth.const_mul (Real.sinh ξ)).sub (h_inv.const_mul (ξ / Real.sinh ξ))
  have hcont : ContinuousOn h (Set.Ioc 0 1) := fun t ht =>
    (h_deriv t ht.1).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn h (Set.Ioc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1) hcont ?_
    intro t ht
    rw [interior_Ioc] at ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have hst : 0 < Real.sinh (t * ξ) := Real.sinh_pos_iff.mpr (mul_pos ht0 hξ)
    rw [(h_deriv t ht0).deriv]
    have hlt := sinh_mul_lt_mul_sinh ht0 ht1 hξ
    have hsq_lt : Real.sinh (t * ξ) ^ 2 < (t * Real.sinh ξ) ^ 2 :=
      pow_lt_pow_left₀ hlt hst.le (by norm_num)
    have hrew : Real.sinh ξ * (-ξ / Real.sinh (t * ξ) ^ 2) - (ξ / Real.sinh ξ) * (-(t ^ 2)⁻¹) =
        ξ * (Real.sinh (t * ξ) ^ 2 - (t * Real.sinh ξ) ^ 2) /
          (t ^ 2 * Real.sinh ξ * Real.sinh (t * ξ) ^ 2) := by
      field_simp [ht0.ne', hshξ.ne', hst.ne']
      ring
    rw [hrew]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hξ (sub_neg.mpr hsq_lt)) (by positivity)
  have hgt : h 1 < h s := hanti ⟨hs0, hs1.le⟩ ⟨by norm_num, le_rfl⟩ hs1
  dsimp [h] at hgt
  rw [one_mul, inv_one, mul_one] at hgt
  have hmul := mul_lt_mul_of_pos_left hgt hchξ
  have hc := coth_arccoth hw
  have hch : Real.cosh ξ = w * Real.sinh ξ := (div_eq_iff hshξ.ne').mp hc
  have hlhs : Real.cosh ξ * (Real.sinh ξ * (Real.cosh (s * ξ) / Real.sinh (s * ξ)) -
      ξ / Real.sinh ξ * s⁻¹) -
      Real.cosh ξ * (Real.sinh ξ * (Real.cosh ξ / Real.sinh ξ) - ξ / Real.sinh ξ) =
      Real.sinh ξ * Real.cosh ξ *
        (Real.cosh (s * ξ) / Real.sinh (s * ξ) - Real.cosh ξ / Real.sinh ξ) -
        w * ξ * (1 / s - 1) := by
    rw [hch]
    field_simp [hshξ.ne', hs0.ne']
    ring
  linarith

/-- Lower bound w arccoth(w) - 1 > 1 / (3 w²) for all w > 1. -/
theorem w_arccoth_sub_one_gt_inv_three_sq {w : ℝ} (hw : 1 < w) :
    1 / (3 * w ^ 2) < w * arccoth w - 1 := by
  have hw0 : 0 < w := by linarith
  set t := 1 / w
  have ht0 : 0 < t := div_pos one_pos hw0
  have ht1 : t < 1 := (div_lt_one hw0).mpr hw
  let f : ℝ → ℝ := fun x => Real.log ((1 + x) / (1 - x)) / 2 - x - x ^ 3 / 3
  have hf_d : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt f (x ^ 4 / (1 - x ^ 2)) x := by
    intro x hx
    have h1m : 0 < 1 - x := sub_pos.mpr hx.2
    have h1p : 0 < 1 + x := by linarith [hx.1]
    have h1sq : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    have hdiv : HasDerivAt (fun y => (1 + y) / (1 - y)) (2 / (1 - x) ^ 2) x := by
      have ha : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)
      have hb : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
      have h := ha.fun_div hb h1m.ne'
      convert h using 1; ring
    have hd_log : HasDerivAt (fun y => Real.log ((1 + y) / (1 - y)) / 2)
        (1 / (1 - x ^ 2)) x := by
      have hl := (hdiv.log (div_pos h1p h1m).ne').div_const 2
      convert hl using 1
      field_simp [h1m.ne', h1p.ne', h1sq]
      ring
    have hd_poly : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (x ^ 2) x := by
      have h := (hasDerivAt_pow 3 x).div_const 3
      convert h using 1; ring
    have hsub := (hd_log.fun_sub (hasDerivAt_id' x)).fun_sub hd_poly
    convert hsub using 1
    field_simp [h1sq]; ring
  have hcont : ContinuousOn f (Set.Ico 0 1) := fun x hx =>
    (hf_d x hx).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn f (Set.Ico 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) hcont ?_
    intro x hx
    rw [interior_Ico] at hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := hx.2
    rw [(hf_d x ⟨hx0.le, hx1⟩).deriv]
    exact div_pos (by positivity) (by nlinarith)
  have hpos : f 0 < f t := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0.le, ht1⟩ ht0
  dsimp [f] at hpos
  have hf0 : Real.log ((1 + 0) / (1 - 0)) / 2 - 0 - 0 ^ 3 / 3 = 0 := by norm_num
  rw [hf0] at hpos
  have harc : Real.log ((1 + t) / (1 - t)) / 2 = arccoth w := by
    unfold arccoth
    congr 2
    dsimp [t]
    field_simp [hw0.ne', (sub_pos.mpr hw).ne']
  rw [harc] at hpos
  have hmul := mul_lt_mul_of_pos_left hpos hw0
  dsimp [t] at hmul
  have hr : w * (arccoth w - 1 / w - (1 / w) ^ 3 / 3) = w * arccoth w - 1 - 1 / (3 * w ^ 2) := by
    field_simp [hw0.ne']
  linarith

/-- Consequence: w arccoth(w) > 1 for all w > 1. -/
theorem one_lt_w_arccoth {w : ℝ} (hw : 1 < w) : 1 < w * arccoth w := by
  have h := w_arccoth_sub_one_gt_inv_three_sq hw
  have hpos : 0 < 1 / (3 * w ^ 2) := by positivity
  linarith

/-- Consequence of Lemma 1(b): ell(w, s) > 1/s - 1 for w > 1, s ∈ (0, 1). -/
theorem ell_gt_inv_sub_one {w s : ℝ} (hw : 1 < w) (hs0 : 0 < s) (hs1 : s < 1) :
    1 / s - 1 < ell w s := by
  have h1 := ell_gt_arccoth_mul hw hs0 hs1
  have h2 := one_lt_w_arccoth hw
  have h3 : 0 < 1 / s - 1 := by
    rw [sub_pos, lt_div_iff₀ hs0]
    linarith
  nlinarith

/-- Lemma 1(b): w ↦ w arccoth(w) - 1 is strictly decreasing on (1, ∞). -/
theorem w_arccoth_sub_one_strictAnti :
    StrictAntiOn (fun w => w * arccoth w - 1) (Set.Ioi 1) := by
  have hd_all : ∀ w > (1 : ℝ),
      HasDerivAt (fun x => x * arccoth x - 1) (arccoth w - w / (w ^ 2 - 1)) w := by
    intro w hw
    have hw1 : 0 < w - 1 := sub_pos.mpr hw
    have hw2 : 0 < w + 1 := by linarith
    have hdiv : HasDerivAt (fun x => (x + 1) / (x - 1)) (-2 / (w - 1) ^ 2) w := by
      have ha : HasDerivAt (fun x : ℝ => x + 1) 1 w := by
        simpa using (hasDerivAt_id' w).fun_add (hasDerivAt_const w (1 : ℝ))
      have hb : HasDerivAt (fun x : ℝ => x - 1) 1 w := by
        simpa using (hasDerivAt_id' w).fun_sub (hasDerivAt_const w (1 : ℝ))
      have h := ha.fun_div hb hw1.ne'
      convert h using 1; ring
    have harc : HasDerivAt arccoth (-1 / (w ^ 2 - 1)) w := by
      have h := (hdiv.log (div_pos hw2 hw1).ne').div_const 2
      have h' : HasDerivAt (fun x => Real.log ((x + 1) / (x - 1)) / 2) (-1 / (w ^ 2 - 1)) w := by
        convert h using 1
        field_simp [hw1.ne', hw2.ne', (show w ^ 2 - 1 ≠ 0 by nlinarith)]
        ring
      exact h'
    have h := ((hasDerivAt_id' w).fun_mul harc).fun_sub (hasDerivAt_const w (1 : ℝ))
    convert h using 1; ring
  refine strictAntiOn_of_deriv_neg (convex_Ioi 1)
    (fun w hw => (hd_all w hw).continuousAt.continuousWithinAt) ?_
  intro w hw
  rw [interior_Ioi] at hw
  have hw' : 1 < w := hw
  rw [(hd_all w hw').deriv]
  set ξ := arccoth w
  have hξ : 0 < ξ := arccoth_pos_of_one_lt hw'
  have hterm : w / (w ^ 2 - 1) = Real.sinh (2 * ξ) / 2 := by
    rw [Real.sinh_two_mul, sinh_arccoth hw', cosh_arccoth hw']
    have hsq : 0 < w ^ 2 - 1 := by nlinarith
    have hsqrt : Real.sqrt (w ^ 2 - 1) ^ 2 = w ^ 2 - 1 := Real.sq_sqrt hsq.le
    have hne : Real.sqrt (w ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hsq).ne'
    field_simp [hsq.ne', hne]
    exact hsqrt
  rw [hterm]
  have hlt := sinh_gt_self (show 0 < 2 * ξ by positivity)
  linarith

end
end InfoTheory.PaperProofs.BosonicGaussianMixtureThresholds
