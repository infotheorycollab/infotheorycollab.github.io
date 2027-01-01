module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-!
# Andréief integration and the scalar modified-Bessel moment

Andréief's identity reduces product-measure integrals of determinants to determinants of
pairwise integrals. The positive-real integral representation of the modified Bessel function
of the second kind then evaluates the unshifted scalar moments.
-/

public section

noncomputable section

namespace InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoff

open MeasureTheory Set Equiv

local notation "ε " σ:arg => ((Equiv.Perm.sign σ : ℤ) : ℝ)

/-- Andréief's integral identity over a product of copies of the same measure. -/
theorem integral_det_mul_det {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [SigmaFinite μ] (f g : ι → Ω → ℝ)
    (hi : ∀ i j, Integrable (fun x ↦ f i x * g j x) μ) :
    ∫ x : ι → Ω, (Matrix.of fun i j ↦ f i (x j)).det * (Matrix.of fun i j ↦ g i (x j)).det
        ∂Measure.pi (fun _ ↦ μ) =
      (Fintype.card ι).factorial * (Matrix.of fun i j ↦ ∫ x, f i x * g j x ∂μ).det := by
  let a : Matrix ι ι ℝ := Matrix.of fun i j ↦ ∫ x, f i x * g j x ∂μ
  let h (σ τ : Perm ι) (x : ι → Ω) :=
    (ε σ * ε τ) * ∏ i, f (σ i) (x i) * g (τ i) (x i)
  have hInt (σ τ : Perm ι) : Integrable (h σ τ) (Measure.pi (fun _ ↦ μ)) :=
    (Integrable.fintype_prod (fun i ↦ hi (σ i) (τ i))).const_mul _
  have hEval (σ τ : Perm ι) :
      ∫ x, h σ τ x ∂Measure.pi (fun _ ↦ μ) = (ε σ * ε τ) * ∏ i, a (σ i) (τ i) := by
    dsimp only [h, a, Matrix.of_apply]
    rw [integral_const_mul, integral_fintype_prod_eq_prod (fun i x ↦ f (σ i) x * g (τ i) x)]
  have hReindex (τ : Perm ι) :
      ∑ σ : Perm ι, (ε σ * ε τ) * ∏ i, a (σ i) (τ i) = a.det := by
    rw [Matrix.det_apply']
    apply Fintype.sum_equiv (Equiv.mulRight τ⁻¹)
    intro σ
    change (ε σ * ε τ) * (∏ i, a (σ i) (τ i)) =
      ε (σ * τ⁻¹) * ∏ i, a ((σ * τ⁻¹) i) i
    have hSign : ε (σ * τ⁻¹) = ε σ * ε τ := by
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, Units.val_mul, Int.cast_mul]
    rw [hSign, ← Equiv.prod_comp τ (fun i ↦ a ((σ * τ⁻¹) i) i)]
    simp
  calc
    _ = ∫ x, (∑ τ : Perm ι, (∑ σ : Perm ι, h σ τ x)) ∂Measure.pi (fun _ ↦ μ) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [Matrix.det_apply', Matrix.det_apply', Finset.sum_mul]
      simp only [Finset.mul_sum, h, Matrix.of_apply, Finset.prod_mul_distrib]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun σ _ ↦ by ring
    _ = ∑ τ : Perm ι, (∑ σ : Perm ι, (ε σ * ε τ) * ∏ i, a (σ i) (τ i)) := by
      rw [integral_finsetSum _ (fun τ _ ↦ integrable_finsetSum _ (fun σ _ ↦ hInt σ τ))]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [integral_finsetSum _ (fun σ _ ↦ hInt σ τ)]
      exact Finset.sum_congr rfl fun σ _ ↦ hEval σ τ
    _ = _ := by
      simp_rw [hReindex]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

/-- Modified Bessel function of the second kind, defined by the positive-real integral
representation DLMF 10.32.10 for positive arguments. -/
def modifiedBesselK (ν ζ : ℝ) : ℝ :=
  (1 / 2) * (ζ / 2) ^ ν *
    ∫ t in Ioi (0 : ℝ), t ^ (-ν - 1) * Real.exp (-t - ζ^2 / (4 * t))

/-- The scalar moment giving the entries of the unshifted matrix-GIG Hankel determinant. -/
theorem gig_scalar_moment_bessel (ν : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x in Ioi (0 : ℝ), x ^ (ν - 1) * Real.exp (-α * x - β / x) =
      2 * (Real.sqrt (β / α)) ^ ν * modifiedBesselK ν (2 * Real.sqrt (α * β)) := by
  let ζ := 2 * Real.sqrt (α * β)
  let f : ℝ → ℝ := fun x ↦ x ^ (ν - 1) * Real.exp (-α * x - β / x)
  have hImage : (fun t : ℝ ↦ β / t) '' Ioi 0 = Ioi 0 := by
    ext x
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact div_pos hβ ht
    · intro hx
      exact ⟨β / x, div_pos hβ hx, by field_simp⟩
  have hDeriv (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt (fun x : ℝ ↦ β / x) (-(β / t^2)) (Ioi 0) t := by
    have ht' : t ≠ 0 := ne_of_gt ht
    simpa [div_eq_mul_inv, mul_neg] using
      ((hasDerivAt_inv ht').const_mul β).hasDerivWithinAt (s := Ioi 0)
  have hInj : InjOn (fun t : ℝ ↦ β / t) (Ioi 0) := by
    intro x hx y hy h
    have hx' : x ≠ 0 := ne_of_gt hx
    have hy' : y ≠ 0 := ne_of_gt hy
    field_simp at h
    exact h.symm
  have hSub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hDeriv hInj f
  rw [hImage] at hSub
  have hζsq : ζ^2 = 4 * (α * β) := by
    dsimp [ζ]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hα.le hβ.le)]
    norm_num
  have hScale : Real.sqrt (β / α) * (ζ / 2) = β := by
    have hprod : β / α * (α * β) = β^2 := by field_simp
    rw [show ζ / 2 = Real.sqrt (α * β) by dsimp [ζ]; ring, ← Real.sqrt_mul (div_nonneg hβ.le hα.le),
      hprod, Real.sqrt_sq hβ.le]
  change (∫ x in Ioi (0 : ℝ), f x) = 2 * (Real.sqrt (β / α)) ^ ν * modifiedBesselK ν ζ
  rw [hSub, modifiedBesselK]
  have hPrefactor :
      2 * (Real.sqrt (β / α)) ^ ν * ((1 / 2) * (ζ / 2) ^ ν) = β ^ ν := by
    calc
      _ = (Real.sqrt (β / α)) ^ ν * (ζ / 2) ^ ν := by ring
      _ = (Real.sqrt (β / α) * (ζ / 2)) ^ ν := by
        rw [Real.mul_rpow (Real.sqrt_nonneg _) (by positivity)]
      _ = _ := by rw [hScale]
  rw [← mul_assoc, hPrefactor, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht' : 0 < t := ht
  have hExp : -α * (β / t) - β / (β / t) = -t - ζ^2 / (4 * t) := by
    rw [hζsq]
    field_simp
    ring
  have hPow : (β / t^2) * (β / t) ^ (ν - 1) = β ^ ν * t ^ (-ν - 1) := by
    calc
      _ = β ^ (1 : ℝ) * β ^ (ν - 1) / (t ^ (2 : ℝ) * t ^ (ν - 1)) := by
        rw [Real.rpow_one, Real.rpow_two, Real.div_rpow hβ.le ht'.le, div_mul_div_comm]
      _ = _ := by
        rw [← Real.rpow_add hβ, ← Real.rpow_add ht']
        rw [show 1 + (ν - 1) = ν by ring, show 2 + (ν - 1) = -(-ν - 1) by ring,
          Real.rpow_neg ht'.le, div_inv_eq_mul]
  dsimp only [f]
  rw [smul_eq_mul, abs_neg, abs_of_pos (div_pos hβ (sq_pos_of_pos ht')), hExp, ← mul_assoc, hPow]
  ring

/-- Andréief's identity for the positive-half-line eigenvalue integral in the matrix-GIG
partition function. The result includes the factorial for unordered eigenvalues. -/
theorem integral_vandermonde_sq_eq_hankel (M : ℕ) (w : ℝ → ℝ)
    (hint : ∀ i j : Fin M, IntegrableOn (fun x ↦ x^(i.val + j.val) * w x) (Ioi 0)) :
    ∫ x : Fin M → ℝ, (Matrix.vandermonde x).det^2 * (∏ i, w (x i))
        ∂Measure.pi (fun _ : Fin M ↦ volume.restrict (Ioi 0)) =
      (M.factorial : ℝ) * (Matrix.of fun i j : Fin M ↦
        ∫ x in Ioi (0 : ℝ), x^(i.val + j.val) * w x).det := by
  have hFG (i j : Fin M) (x : ℝ) :
      (x^i.val * w x) * x^j.val = x^(i.val + j.val) * w x := by
    rw [pow_add, mul_right_comm]
  have h := integral_det_mul_det (μ := volume.restrict (Ioi (0 : ℝ)))
    (fun i : Fin M ↦ fun x : ℝ ↦ x^i.val * w x) (fun j : Fin M ↦ fun x : ℝ ↦ x^j.val)
    (fun i j ↦ by simpa only [hFG, IntegrableOn] using hint i j)
  have hMul (x : Fin M → ℝ) :
      (Matrix.of fun i j : Fin M ↦ (x j)^i.val * w (x j)) =
        (Matrix.vandermonde x).transpose * Matrix.diagonal (w ∘ x) := by
    ext i j
    simp [Matrix.vandermonde, Matrix.mul_diagonal]
  have hTrans (x : Fin M → ℝ) :
      (Matrix.of fun i j : Fin M ↦ (x j)^i.val) = (Matrix.vandermonde x).transpose := rfl
  simp_rw [hMul, hTrans, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose, hFG,
    Fintype.card_fin, Function.comp_apply] at h
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards with x
  ring

/-- Scalar moments with the shifted inverse penalty are integrable, including at shift zero. -/
theorem integrable_shifted_gig_moment (n : ℕ) {α β δ : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) :
    IntegrableOn (fun x : ℝ ↦ x^n * Real.exp (-α * x - β / (x + δ))) (Ioi 0) := by
  let g : ℝ → ℝ := fun x ↦ x^n * Real.exp (-α * x)
  have hG : IntegrableOn g (Ioi 0) := by
    simpa only [g, Real.rpow_one, Real.rpow_natCast] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 1)
        (by linarith [Nat.cast_nonneg (α := ℝ) n]) zero_lt_one hα
  rw [IntegrableOn] at hG ⊢
  refine hG.mono ?_ ?_
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
    have hx' : 0 < x := hx
    simp only [Real.norm_eq_abs, g, abs_of_nonneg
      (mul_nonneg (pow_nonneg hx'.le _) (Real.exp_nonneg _))]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hx'.le _)
    exact sub_le_self _ (div_nonneg hβ (add_nonneg hx'.le hδ))

/-- Exact shifted Hankel determinant after reduction to positive eigenvalues. -/
theorem shifted_gig_eigenvalue_hankel (M T : ℕ) {α β δ : ℝ} (hα : 0 < α)
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) :
    ∫ x : Fin M → ℝ, (Matrix.vandermonde x).det^2 *
        (∏ i, (x i)^(T-M) * Real.exp (-α * x i - β / (x i + δ)))
        ∂Measure.pi (fun _ : Fin M ↦ volume.restrict (Ioi 0)) =
      (M.factorial : ℝ) * (Matrix.of fun i j : Fin M ↦
        ∫ x in Ioi (0 : ℝ), x^(T-M + i.val + j.val) * Real.exp (-α * x - β / (x + δ))).det := by
  let w : ℝ → ℝ := fun x ↦ x^(T-M) * Real.exp (-α * x - β / (x + δ))
  have heq (i j : Fin M) (x : ℝ) :
      x^(i.val + j.val) * w x = x^(T-M + i.val + j.val) * Real.exp (-α * x - β / (x + δ)) := by
    dsimp only [w]
    simp only [pow_add]
    ring
  have h := integral_vandermonde_sq_eq_hankel M w
    (fun i j ↦ by
      simpa only [heq] using
        (integrable_shifted_gig_moment (T-M + i.val + j.val) hα hβ hδ))
  simpa only [heq, w] using h

/-- At zero shift, the moment determinant factors into the modified-Bessel Hankel
determinant and the exact scalar factor appearing in the matrix-GIG normalization. -/
theorem gig_hankel_bessel_det (M T : ℕ) (hMT : M ≤ T) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    (Matrix.of fun i j : Fin M ↦
      ∫ x in Ioi (0 : ℝ), x^(T-M + i.val + j.val) * Real.exp (-α * x - β / x)).det =
      (2 : ℝ)^M * (Real.sqrt (β / α))^(M*T) *
        (Matrix.of fun i j : Fin M ↦ modifiedBesselK ((T-M + i.val + j.val + 1 : ℕ) : ℝ)
           (2 * Real.sqrt (α * β))).det := by
  let s := Real.sqrt (β / α)
  let ζ := 2 * Real.sqrt (α * β)
  let L := Matrix.diagonal (fun i : Fin M ↦ s^i.val)
  let R := Matrix.diagonal (fun j : Fin M ↦ 2 * s^(T-M + 1 + j.val))
  let B : Matrix (Fin M) (Fin M) ℝ :=
    Matrix.of fun i j ↦ modifiedBesselK ((T-M + i.val + j.val + 1 : ℕ) : ℝ) ζ
  have hfact :
      (Matrix.of fun i j : Fin M ↦
        ∫ x in Ioi (0 : ℝ), x^(T-M + i.val + j.val) * Real.exp (-α * x - β / x)) = L * B * R := by
    ext i j
    dsimp only [L, R, B]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, Matrix.of_apply]
    let n := T-M + i.val + j.val
    have hmoment := gig_scalar_moment_bessel ((n + 1 : ℕ) : ℝ) hα hβ
    have hcast : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    simp only [hcast, Real.rpow_natCast] at hmoment
    change (∫ x in Ioi (0 : ℝ), x^n * Real.exp (-α * x - β / x)) =
      2 * s^(n+1) * modifiedBesselK ((n+1 : ℕ) : ℝ) ζ at hmoment
    change (∫ x in Ioi (0 : ℝ), x^n * Real.exp (-α * x - β / x)) =
      s^i.val * modifiedBesselK ((n + 1 : ℕ) : ℝ) ζ * (2 * s^(T-M + 1 + j.val))
    have hn : n + 1 = i.val + (T-M + 1 + j.val) := by unfold n; omega
    rw [hmoment, hn, pow_add]
    ring
  rw [hfact, Matrix.det_mul, Matrix.det_mul]
  dsimp only [L, R]
  rw [Matrix.det_diagonal, Matrix.det_diagonal, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  have hProd :
      (∏ i : Fin M, s^i.val) * (∏ i : Fin M, s^(T-M + 1 + i.val)) = s^(M*T) := by
    rw [← Equiv.prod_comp (Fin.revPerm : Fin M ≃ Fin M) (fun i ↦ s^i.val), ← Finset.prod_mul_distrib]
    have hsum (i : Fin M) : (Fin.revPerm i).val + (T-M + 1 + i.val) = T := by
      have hi := i.isLt
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    simp_rw [← pow_add, hsum, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← pow_mul, Nat.mul_comm T M]
  change (∏ i : Fin M, s^i.val) * B.det * (2^M * ∏ j : Fin M, s^(T-M + 1 + j.val)) =
    2^M * s^(M*T) * B.det
  rw [← hProd]
  ring

end InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoff
