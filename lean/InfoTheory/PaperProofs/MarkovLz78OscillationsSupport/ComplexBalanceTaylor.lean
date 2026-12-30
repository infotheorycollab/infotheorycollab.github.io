import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.ComplexBalanceStep

/-! Taylor expansion of the complex balance objective with its exact
linear mark correction and a quadratic entropy remainder. -/

noncomputable section

open Complex

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- The fixed-point equation replaces the linear entropy displacement by
the centered mark profiles. Bounded values and derivatives then control
the remaining changes of weights and logarithmic arguments. -/
theorem norm_complexBalance_taylor_error_le {s : ℕ} {ε r B L : ℝ}
    (hε : 0 < ε) (hr : 0 ≤ r) (hrε : r ≤ ε / 2) (hL : 0 ≤ L)
    (t : Fin s → ℝ) (ht : ∀ i, ε ≤ t i) (htSum : ∑ i, t i = 1)
    (q b : Fin s → ℂ) (hq : ∀ i, ‖q i - (t i : ℂ)‖ ≤ r) (hqSum : ∑ i, q i = 1)
    (H : Fin s → ℂ → ℂ) (R : Fin s → ℂ → Fin s → ℂ) (z : ℂ)
    (hFix : complexBalanceStep (fun i => (t i : ℂ)) R z q = q) :
    let ell := fun i => Complex.log (t i : ℂ) + b i
    let K := fun i w => H i w + ∑ j, R i w j * ell j
    (∀ i, ‖K i (z + Complex.log (q i))‖ ≤ B) →
    (∀ i, ‖K i (z + Complex.log (q i)) - K i (z + Complex.log (t i : ℂ))‖ ≤
      L * ‖Complex.log (q i) - Complex.log (t i : ℂ)‖) →
    ‖(∑ i, q i * (Complex.log (q i) + b i + H i (z + Complex.log (q i)))) -
      (∑ i, (t i : ℂ) * ell i) - (∑ i, (t i : ℂ) * K i (z + Complex.log (t i : ℂ)))‖ ≤
      (s : ℝ) * ((ε / 2)⁻¹ * r ^ 2 + r * B) + L * (ε / 2)⁻¹ * r := by
  intro ell K hK hKdiff
  let T : Fin s → ℂ := fun i => (t i : ℂ)
  let Z₀ := fun i => z + Complex.log (q i)
  let Z₁ := fun i => z + Complex.log (T i)
  let E := fun i => q i * Complex.log (q i) - T i * Complex.log (T i) -
    (Complex.log (T i) + 1) * (q i - T i)
  have hε' : 0 < ε / 2 := by positivity
  have hTC : (∑ i, T i) = 1 := by
    change (∑ i, (t i : ℂ)) = 1
    rw [← Complex.ofReal_sum, htSum, Complex.ofReal_one]
  have hqRe (i : Fin s) : ε / 2 ≤ (q i).re := by
    have h := (Complex.abs_re_le_norm (q i - T i)).trans (hq i)
    simp only [T, Complex.sub_re, Complex.ofReal_re] at h
    linarith only [h, neg_le_abs ((q i).re - t i), ht i, hrε]
  have hLog (i : Fin s) : ‖Complex.log (q i) - Complex.log (T i)‖ ≤ (ε / 2)⁻¹ * r := by
    have hFloor : ε / 2 ≤ (T i).re := by change ε / 2 ≤ t i; linarith [ht i]
    exact (norm_complexLog_sub_le hε' (hqRe i) hFloor).trans
      (mul_le_mul_of_nonneg_left (hq i) (inv_nonneg.mpr hε'.le))
  have hE (i : Fin s) : ‖E i‖ ≤ (ε / 2)⁻¹ * r ^ 2 := by
    have hRadius : r ≤ t i - ε / 2 := by linarith [ht i, hrε]
    refine (norm_mul_complexLog_taylor_error_le hε' ((hq i).trans hRadius)).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hq i) _) (inv_nonneg.mpr hε'.le)
  have hZeroMass : (∑ i, (q i - T i)) = 0 := by rw [Finset.sum_sub_distrib, hqSum, hTC, sub_self]
  have hFixedDelta (j : Fin s) : q j - T j = ∑ i, q i * R i (Z₀ i) j := by
    have h := congrFun hFix j
    simp only [complexBalanceStep, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    change q j - (t j : ℂ) = _
    rw [← h, add_sub_cancel_left]
  have hMark : (∑ j, (q j - T j) * ell j) = ∑ i, q i * ∑ j, R i (Z₀ i) j * ell j := by
    simp_rw [hFixedDelta, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum, mul_assoc]
  have hEnt (i : Fin s) : q i * (Complex.log (q i) + b i) =
      T i * ell i + E i + (q i - T i) * ell i + (q i - T i) := by
    dsimp only [ell, E, T]
    ring
  have hRewrite : (∑ i, q i * (Complex.log (q i) + b i + H i (Z₀ i))) -
      (∑ i, T i * ell i) - (∑ i, T i * K i (Z₁ i)) =
      (∑ i, E i) + (∑ i, (q i - T i) * K i (Z₀ i)) +
        (∑ i, T i * (K i (Z₀ i) - K i (Z₁ i))) := by
    have hObj : (∑ i, q i * (Complex.log (q i) + b i + H i (Z₀ i))) =
        (∑ i, q i * (Complex.log (q i) + b i)) + ∑ i, q i * H i (Z₀ i) := by
      simp only [mul_add, Finset.sum_add_distrib]
    have hEntSum : (∑ i, q i * (Complex.log (q i) + b i)) =
        (∑ i, T i * ell i) + (∑ i, E i) + ∑ i, (q i - T i) * ell i := by
      simp_rw [hEnt, Finset.sum_add_distrib, hZeroMass, add_zero]
    rw [hObj, hEntSum, hMark]
    simp only [K, mul_add, mul_sub, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    abel
  have hKchange (i : Fin s) : ‖K i (Z₀ i) - K i (Z₁ i)‖ ≤ L * (ε / 2)⁻¹ * r :=
    (hKdiff i).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hLog i) hL)
  have hErrEntropy : ‖∑ i, E i‖ ≤ (s : ℝ) * ((ε / 2)⁻¹ * r ^ 2) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hE i).trans_eq ?_)
    simp
  have hErrWeight : ‖∑ i, (q i - T i) * K i (Z₀ i)‖ ≤ (s : ℝ) * (r * B) := by
    have hTerm (i : Fin s) : ‖(q i - T i) * K i (Z₀ i)‖ ≤ r * B := by
      rw [norm_mul]
      exact mul_le_mul (hq i) (hK i) (norm_nonneg _) hr
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hTerm i).trans_eq ?_)
    simp
  have hErrArg : ‖∑ i, T i * (K i (Z₀ i) - K i (Z₁ i))‖ ≤ L * (ε / 2)⁻¹ * r := by
    have hTerm (i : Fin s) : ‖T i * (K i (Z₀ i) - K i (Z₁ i))‖ ≤ t i * (L * (ε / 2)⁻¹ * r) := by
      dsimp only [T]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hε.le.trans (ht i))]
      exact mul_le_mul_of_nonneg_left (hKchange i) (hε.le.trans (ht i))
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hTerm i).trans_eq ?_)
    rw [← Finset.sum_mul, htSum, one_mul]
  change ‖(∑ i, q i * (Complex.log (q i) + b i + H i (Z₀ i))) -
      (∑ i, T i * ell i) - (∑ i, T i * K i (Z₁ i))‖ ≤ _
  rw [hRewrite]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  exact (add_le_add (add_le_add hErrEntropy hErrWeight) hErrArg).trans_eq (by ring)

end InfoTheory.PaperProofs.MarkovLz78Oscillations
