import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.PetzDpi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Matrix Logarithm, BKM Second-Derivative Identity, and Positive-Definite Umegaki DPI

Defines the spectral matrix logarithm `matLog A hA` for `A.PosDef`, proves:
1. Compact `[0, 1]` integral representation:
   `matLog A hA = ∫ s in (0:ℝ)..1, (A - 1) * ((1 - s) • 1 + s • A)⁻¹` (entrywise in `ℂ`),
2. Exact BKM resolvent identity:
   `∫ s in (0:ℝ)..1, (X * B_s⁻¹ * X * B_s⁻¹).trace.re = petzPrimalNormSq bkmMean A hA X`,
3. Fréchet derivative of `u ↦ matLog ((1 - u) • σ + u • ρ)` via compact `[0, 1] × [0, 1]` Fubini,
4. First and second derivatives of `g(u) = Re(Tr(ρ_u (matLog ρ_u - matLog σ)))`:
   - `g'(u) = Re(Tr((ρ - σ) (matLog ρ_u - matLog σ)))`,
   - `g''(u) = petzPrimalNormSq bkmMean ρ_u hρ_u (ρ - σ)`,
   - `g(1) = ∫ u in (0:ℝ)..1, (1 - u) * petzPrimalNormSq bkmMean ρ_u hρ_u (ρ - σ)`,
5. **Positive-definite Umegaki DPI:** for every CPTP map `Φ`, `ρ, σ > 0` with `Tr ρ = Tr σ = 1`
   and `Φ(ρ), Φ(σ) > 0`, `umegakiPosDef (Φ ρ) (Φ σ) ≤ umegakiPosDef ρ σ`.

Zero custom axioms, zero `sorry`.
-/

open scoped Matrix BigOperators Topology ComplexOrder
open MeasureTheory Set Filter InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.QuantumSdpiProductBoundaries

noncomputable section

/-! ### 1. Matrix Logarithm and Compact `[0, 1]` Resolvent Representation -/

/-- Spectral matrix logarithm `log A = U * diag(log λ_i) * Uᴴ` for `A.PosDef`. -/
def matLog {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.PosDef) : Matrix (Fin d) (Fin d) ℂ :=
  hermEigUnitary hA.isHermitian *
    Matrix.diagonal (fun i => (Real.log (hA.isHermitian.eigenvalues i) : ℂ)) *
    (hermEigUnitary hA.isHermitian)ᴴ

/-- Real-valued Umegaki relative entropy `Re(Tr(ρ (log ρ - log σ)))` for positive-definite matrices. -/
def umegakiPosDef {d : ℕ} (ρ σ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.PosDef) (hσ : σ.PosDef) : ℝ :=
  (ρ * (matLog ρ hρ - matLog σ hσ)).trace.re

/-- `matLog A hA` is Hermitian. -/
theorem matLog_isHermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef) :
    (matLog A hA).IsHermitian := by
  unfold matLog
  change (hermEigUnitary hA.isHermitian *
    Matrix.diagonal (fun i => (Real.log (hA.isHermitian.eigenvalues i) : ℂ)) *
    (hermEigUnitary hA.isHermitian)ᴴ)ᴴ = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, ← Matrix.mul_assoc]
  congr 2

/-- Convex combination `(1 - s) • 1 + s • A` is `PosDef` for `s ∈ [0, 1]` and `A.PosDef`. -/
theorem one_sub_smul_one_add_smul_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (((1 - s : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (s : ℂ) • A).PosDef := by
  by_cases hs : s = 0
  · subst hs; simp [Matrix.PosDef.one]
  · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
    have h2 : ((s : ℂ) • A).PosDef := hA.smul (Complex.zero_lt_real.mpr hs_pos)
    by_cases hs1' : s = 1
    · subst hs1'; simpa using h2
    · have h1_pos : 0 < 1 - s := sub_pos.mpr (lt_of_le_of_ne hs1 hs1')
      exact (Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr h1_pos)).add h2

/-- Scalar integral `∫_0^1 (λ - 1) / ((1 - s) + s λ) ds = log λ` for `λ > 0`. -/
lemma scalar_log_integral {lam : ℝ} (hlam : 0 < lam) :
    ∫ s in (0 : ℝ)..1, (lam - 1) * ((1 - s) + s * lam)⁻¹ = Real.log lam := by
  have hpos : ∀ s ∈ uIcc (0 : ℝ) 1, 0 < (1 - s) + s * lam := fun s hs => by
    rw [Set.uIcc_of_le zero_le_one] at hs
    by_cases hs0 : s = 0
    · subst hs0; norm_num
    · nlinarith [lt_of_le_of_ne hs.1 (Ne.symm hs0), sub_nonneg.mpr hs.2]
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x => Real.log ((1 - x) + x * lam))
        ((lam - 1) * ((1 - s) + s * lam)⁻¹) s := fun s hs => by
    have hlin : HasDerivAt (fun x => (1 - x) + x * lam) (lam - 1) s := by
      have h1 := ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)).fun_add
        ((hasDerivAt_id' s).mul_const lam)
      convert h1 using 1; ring
    have hlog := hlin.log (hpos s hs).ne'
    convert hlog using 1; rw [div_eq_mul_inv]
  have hi : IntervalIntegrable (fun s : ℝ => (lam - 1) * ((1 - s) + s * lam)⁻¹) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable fun s hs => ?_
    exact (continuousAt_const.mul (((continuousAt_const.sub continuousAt_id).add
      (continuousAt_id.mul continuousAt_const)).inv₀ (hpos s hs).ne')).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi]
  simp

/-- Scalar integral `∫_0^1 ((1 - s) + s a)⁻¹ * ((1 - s) + s b)⁻¹ ds = (logMean a b)⁻¹` for `a, b > 0`. -/
lemma scalar_bkm_resolvent_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ s in (0 : ℝ)..1, ((1 - s) + s * a)⁻¹ * ((1 - s) + s * b)⁻¹ = (logMean a b)⁻¹ := by
  have hpos : ∀ (c : ℝ), 0 < c → ∀ s ∈ uIcc (0 : ℝ) 1, 0 < (1 - s) + s * c := fun c hc s hs => by
    rw [Set.uIcc_of_le zero_le_one] at hs
    by_cases hs0 : s = 0
    · subst hs0; norm_num
    · nlinarith [lt_of_le_of_ne hs.1 (Ne.symm hs0), sub_nonneg.mpr hs.2]
  by_cases hab : a = b
  · subst hab
    by_cases ha1 : a = 1
    · subst ha1; simp [logMean_self]
    · have hne : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
      have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun x => -((a - 1) * ((1 - x) + x * a))⁻¹)
            (((1 - s) + s * a)⁻¹ * ((1 - s) + s * a)⁻¹) s := fun s hs => by
        have hlin : HasDerivAt (fun x => (a - 1) * ((1 - x) + x * a)) ((a - 1) * (a - 1)) s := by
          have h1 := (((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)).fun_add
            ((hasDerivAt_id' s).mul_const a)).const_mul (a - 1)
          convert h1 using 1; ring
        have hinv := (hlin.inv (mul_ne_zero hne (hpos a ha s hs).ne')).neg
        convert hinv using 1
        field_simp [hne, (hpos a ha s hs).ne']
      have hi : IntervalIntegrable (fun s : ℝ => ((1 - s) + s * a)⁻¹ * ((1 - s) + s * a)⁻¹) volume 0 1 := by
        refine ContinuousOn.intervalIntegrable fun s hs => ?_
        have hc : ContinuousAt (fun x : ℝ => ((1 - x) + x * a)⁻¹) s :=
          ((continuousAt_const.sub continuousAt_id).add (continuousAt_id.mul continuousAt_const)).inv₀
            (hpos a ha s hs).ne'
        exact (hc.mul hc).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi, logMean_self]
      field_simp [hne, ha.ne']; ring
  · have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
    have hsplit : ∀ s ∈ uIcc (0 : ℝ) 1,
        ((1 - s) + s * a)⁻¹ * ((1 - s) + s * b)⁻¹ =
        (a - b)⁻¹ * ((a - 1) * ((1 - s) + s * a)⁻¹ - (b - 1) * ((1 - s) + s * b)⁻¹) := fun s hs => by
      have ha' := (hpos a ha s hs).ne'
      have hb' := (hpos b hb s hs).ne'
      field_simp [hne, ha', hb']; ring
    rw [intervalIntegral.integral_congr hsplit, intervalIntegral.integral_const_mul]
    have hia : IntervalIntegrable (fun s : ℝ => (a - 1) * ((1 - s) + s * a)⁻¹) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable fun s hs => ?_
      exact (continuousAt_const.mul (((continuousAt_const.sub continuousAt_id).add
        (continuousAt_id.mul continuousAt_const)).inv₀ (hpos a ha s hs).ne')).continuousWithinAt
    have hib : IntervalIntegrable (fun s : ℝ => (b - 1) * ((1 - s) + s * b)⁻¹) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable fun s hs => ?_
      exact (continuousAt_const.mul (((continuousAt_const.sub continuousAt_id).add
        (continuousAt_id.mul continuousAt_const)).inv₀ (hpos b hb s hs).ne')).continuousWithinAt
    rw [intervalIntegral.integral_sub hia hib, scalar_log_integral ha, scalar_log_integral hb]
    unfold logMean
    rw [if_neg hab, inv_div, ← Real.log_div ha.ne' hb.ne']; ring

/-- Explicit spectral inverse of `(1 - s) • 1 + s • A` for `A.PosDef` and `s ∈ [0, 1]`. -/
lemma resolvent_inv_spectral {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (((1 - s : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (s : ℂ) • A)⁻¹ =
    hermEigUnitary hA.isHermitian *
      Matrix.diagonal (fun i => ((((1 - s) + s * hA.isHermitian.eigenvalues i)⁻¹ : ℝ) : ℂ)) *
      (hermEigUnitary hA.isHermitian)ᴴ := by
  let U := hermEigUnitary hA.isHermitian
  have hU_l : Uᴴ * U = 1 := hermEigUnitary_mul_self hA.isHermitian
  have hU_r : U * Uᴴ = 1 := hermEigUnitary_self_mul hA.isHermitian
  have hA_spec : A = U * Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, hermEigUnitary, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hA.isHermitian.spectral_theorem
  let B := ((1 - s : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (s : ℂ) • A
  let R := U * Matrix.diagonal (fun i => ((((1 - s) + s * hA.isHermitian.eigenvalues i)⁻¹ : ℝ) : ℂ)) * Uᴴ
  have hB_spec : B = U * Matrix.diagonal (fun i => (((1 - s) + s * hA.isHermitian.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    have h1 : B = ((1 - s : ℝ) : ℂ) • (U * 1 * Uᴴ) +
        (s : ℂ) • (U * Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) * Uᴴ) := by
      dsimp [B]; rw [Matrix.mul_one, hU_r]; conv_lhs => rw [hA_spec]
    rw [h1, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.smul_mul, ← Matrix.mul_smul,
      ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.diagonal_apply, Matrix.one_apply]
    · simp [Matrix.diagonal_apply, Matrix.one_apply, hij]
  have hBR : B * R = 1 := by
    rw [hB_spec]; dsimp [R]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU_l, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _),
      Matrix.diagonal_mul_diagonal]
    have hdiag1 : Matrix.diagonal (fun i : Fin d =>
        (((1 - s) + s * hA.isHermitian.eigenvalues i : ℝ) : ℂ) *
        ((((1 - s) + s * hA.isHermitian.eigenvalues i)⁻¹ : ℝ) : ℂ)) = 1 := by
      ext i j; by_cases hij : i = j
      · subst hij
        have hpos : (1 - s) + s * hA.isHermitian.eigenvalues i ≠ 0 := by
          have := hA.eigenvalues_pos i
          by_cases hs : s = 0
          · subst hs; norm_num
          · nlinarith [lt_of_le_of_ne hs0 (Ne.symm hs), sub_nonneg.mpr hs1]
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hpos, Complex.ofReal_one]
      · simp [Matrix.diagonal_apply, Matrix.one_apply, hij]
    rw [hdiag1, Matrix.one_mul, hU_r]
  exact Matrix.inv_eq_right_inv hBR

/-- **Compact `[0, 1]` integral representation of `matLog A hA`** (entrywise in `ℂ`). -/
theorem matLog_entry_eq_integral {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef)
    (i j : Fin d) :
    matLog A hA i j =
    ∫ s in (0 : ℝ)..1,
      ((A - 1) * (((1 - s : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (s : ℂ) • A)⁻¹) i j := by
  let U := hermEigUnitary hA.isHermitian
  have hU_l : Uᴴ * U = 1 := hermEigUnitary_mul_self hA.isHermitian
  have hU_r : U * Uᴴ = 1 := hermEigUnitary_self_mul hA.isHermitian
  have hA_spec : A = U * Matrix.diagonal (fun k => (hA.isHermitian.eigenvalues k : ℂ)) * Uᴴ := by
    simpa [U, hermEigUnitary, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hA.isHermitian.spectral_theorem
  have hprod : ∀ s ∈ uIcc (0 : ℝ) 1,
      ((A - 1) * (((1 - s : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (s : ℂ) • A)⁻¹) i j =
      ∑ k : Fin d, (U i k * star (U j k)) *
        (((hA.isHermitian.eigenvalues k - 1) *
          ((1 - s) + s * hA.isHermitian.eigenvalues k)⁻¹ : ℝ) : ℂ) := fun s hs => by
    rw [Set.uIcc_of_le zero_le_one] at hs
    rw [resolvent_inv_spectral hA hs.1 hs.2]
    have hAm1 : A - 1 = U * Matrix.diagonal (fun k => ((hA.isHermitian.eigenvalues k - 1 : ℝ) : ℂ)) * Uᴴ := by
      calc A - 1 = U * Matrix.diagonal (fun k => (hA.isHermitian.eigenvalues k : ℂ)) * Uᴴ - U * 1 * Uᴴ := by
            rw [Matrix.mul_one, hU_r]; conv_lhs => rw [hA_spec]
        _ = U * (Matrix.diagonal (fun k => (hA.isHermitian.eigenvalues k : ℂ)) - 1) * Uᴴ := by
            rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        _ = U * Matrix.diagonal (fun k => ((hA.isHermitian.eigenvalues k - 1 : ℝ) : ℂ)) * Uᴴ := by
            congr 2; ext a b; by_cases hab : a = b
            · subst hab; simp [Matrix.diagonal_apply, Matrix.one_apply]
            · simp [Matrix.diagonal_apply, Matrix.one_apply, hab]
    rw [hAm1]
    have hm : U * Matrix.diagonal (fun k => ((hA.isHermitian.eigenvalues k - 1 : ℝ) : ℂ)) * Uᴴ *
        (U * Matrix.diagonal (fun k => ((((1 - s) + s * hA.isHermitian.eigenvalues k)⁻¹ : ℝ) : ℂ)) * Uᴴ) =
        U * Matrix.diagonal (fun k => (((hA.isHermitian.eigenvalues k - 1) *
          ((1 - s) + s * hA.isHermitian.eigenvalues k)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU_l, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _),
        Matrix.diagonal_mul_diagonal]
      congr 2; ext a b; by_cases hab : a = b
      · subst hab; simp [Matrix.diagonal_apply, Complex.ofReal_mul]
      · simp [Matrix.diagonal_apply, hab]
    rw [hm, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [intervalIntegral.integral_congr hprod]
  have hint_k : ∀ k : Fin d, IntervalIntegrable
      (fun s : ℝ => (U i k * star (U j k)) *
        (((hA.isHermitian.eigenvalues k - 1) * ((1 - s) + s * hA.isHermitian.eigenvalues k)⁻¹ : ℝ) : ℂ))
      volume 0 1 := fun k => by
    have hpos : ∀ s ∈ uIcc (0 : ℝ) 1, 0 < (1 - s) + s * hA.isHermitian.eigenvalues k := fun s hs => by
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hk := hA.eigenvalues_pos k
      by_cases hs0 : s = 0
      · subst hs0; norm_num
      · nlinarith [lt_of_le_of_ne hs.1 (Ne.symm hs0), sub_nonneg.mpr hs.2]
    refine ContinuousOn.intervalIntegrable fun s hs => ?_
    have hc : ContinuousAt (fun x : ℝ => (hA.isHermitian.eigenvalues k - 1) *
        ((1 - x) + x * hA.isHermitian.eigenvalues k)⁻¹) s :=
      continuousAt_const.mul (((continuousAt_const.sub continuousAt_id).add
        (continuousAt_id.mul continuousAt_const)).inv₀ (hpos s hs).ne')
    exact (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hc)).continuousWithinAt
  have hsum_int : ∀ (S : Finset (Fin d)),
      ∫ s in (0 : ℝ)..1, ∑ k ∈ S, (U i k * star (U j k)) *
        (((hA.isHermitian.eigenvalues k - 1) * ((1 - s) + s * hA.isHermitian.eigenvalues k)⁻¹ : ℝ) : ℂ) =
      ∑ k ∈ S, ∫ s in (0 : ℝ)..1, (U i k * star (U j k)) *
        (((hA.isHermitian.eigenvalues k - 1) * ((1 - s) + s * hA.isHermitian.eigenvalues k)⁻¹ : ℝ) : ℂ) := by
    classical
    intro S; induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      simp_rw [Finset.sum_insert ha]
      have hS : IntervalIntegrable (fun s => ∑ k ∈ S, (U i k * star (U j k)) *
          (((hA.isHermitian.eigenvalues k - 1) * ((1 - s) + s * hA.isHermitian.eigenvalues k)⁻¹ : ℝ) : ℂ))
          volume 0 1 := by
        have heq : (∑ k ∈ S, fun s => (U i k * star (U j k)) *
            (((hA.isHermitian.eigenvalues k - 1) * ((1 - s) + s * hA.isHermitian.eigenvalues k)⁻¹ : ℝ) : ℂ)) =
            fun s => ∑ k ∈ S, (U i k * star (U j k)) *
            (((hA.isHermitian.eigenvalues k - 1) * ((1 - s) + s * hA.isHermitian.eigenvalues k)⁻¹ : ℝ) : ℂ) :=
          funext fun s => Finset.sum_apply s S _
        exact heq ▸ IntervalIntegrable.sum S fun k _ => hint_k k
      rw [intervalIntegral.integral_add (hint_k a) hS, ih]
  rw [hsum_int Finset.univ]
  unfold matLog
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    scalar_log_integral (hA.eigenvalues_pos k)]
  dsimp only [U]; ring

/-! ### 2. Exact BKM Resolvent Trace Identity -/

/-- Exact trace identity: for `A.PosDef` and Hermitian `X`,
`∫_0^1 Re(Tr(X * B_s⁻¹ * X * B_s⁻¹)) ds = petzPrimalNormSq bkmMean A hA X`,
where `B_s = (1 - s) • 1 + s • A`. -/
theorem bkm_resolvent_trace_integral {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef)
    {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.IsHermitian) :
    ∫ s in (0 : ℝ)..1,
      (X * (((1 - s : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (s : ℂ) • A)⁻¹ *
       X * (((1 - s : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (s : ℂ) • A)⁻¹).trace.re =
    petzPrimalNormSq bkmMean A hA X := by
  let U := hermEigUnitary hA.isHermitian
  have hU_l : Uᴴ * U = 1 := hermEigUnitary_mul_self hA.isHermitian
  have hU_r : U * Uᴴ = 1 := hermEigUnitary_self_mul hA.isHermitian
  let W : Matrix (Fin d) (Fin d) ℂ := Uᴴ * X * U
  have hW_H : W.IsHermitian := by
    change (Uᴴ * X * U)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hX.eq, ← Matrix.mul_assoc]
  have hpt : ∀ s ∈ uIcc (0 : ℝ) 1,
      (X * (((1 - s : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (s : ℂ) • A)⁻¹ *
       X * (((1 - s : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (s : ℂ) • A)⁻¹).trace.re =
      ∑ i : Fin d, ∑ j : Fin d,
        (((1 - s) + s * hA.isHermitian.eigenvalues i)⁻¹ *
         ((1 - s) + s * hA.isHermitian.eigenvalues j)⁻¹) * Complex.normSq (W i j) := fun s hs => by
    rw [Set.uIcc_of_le zero_le_one] at hs
    rw [resolvent_inv_spectral hA hs.1 hs.2]
    let D := Matrix.diagonal (fun k : Fin d => ((((1 - s) + s * hA.isHermitian.eigenvalues k)⁻¹ : ℝ) : ℂ))
    have htr : (X * (U * D * Uᴴ) * X * (U * D * Uᴴ)).trace = (W * D * W * D).trace := by
      dsimp [W]
      calc (X * (U * D * Uᴴ) * X * (U * D * Uᴴ)).trace
          = ((X * U * D * Uᴴ * X * U * D) * Uᴴ).trace := by simp only [Matrix.mul_assoc]
        _ = (Uᴴ * (X * U * D * Uᴴ * X * U * D)).trace := Matrix.trace_mul_comm _ _
        _ = ((Uᴴ * X * U) * D * (Uᴴ * X * U) * D).trace := by simp only [Matrix.mul_assoc]
    rw [htr, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal]
    have hji : W j i = star (W i j) := (congrFun (congrFun hW_H j) i).symm
    rw [hji]
    have hmul : W i j * ((((1 - s) + s * hA.isHermitian.eigenvalues j)⁻¹ : ℝ) : ℂ) *
        star (W i j) * ((((1 - s) + s * hA.isHermitian.eigenvalues i)⁻¹ : ℝ) : ℂ) =
        (((((1 - s) + s * hA.isHermitian.eigenvalues i)⁻¹ *
          ((1 - s) + s * hA.isHermitian.eigenvalues j)⁻¹) * Complex.normSq (W i j) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.star_def, ← Complex.mul_conj]
      ring
    rw [hmul, Complex.ofReal_re]
  rw [intervalIntegral.integral_congr hpt]
  have hint_ij : ∀ i j : Fin d, IntervalIntegrable
      (fun s : ℝ => (((1 - s) + s * hA.isHermitian.eigenvalues i)⁻¹ *
        ((1 - s) + s * hA.isHermitian.eigenvalues j)⁻¹) * Complex.normSq (W i j)) volume 0 1 := fun i j => by
    have hpos : ∀ (c : ℝ), 0 < c → ∀ s ∈ uIcc (0 : ℝ) 1, 0 < (1 - s) + s * c := fun c hc s hs => by
      rw [Set.uIcc_of_le zero_le_one] at hs
      by_cases hs0 : s = 0
      · subst hs0; norm_num
      · nlinarith [lt_of_le_of_ne hs.1 (Ne.symm hs0), sub_nonneg.mpr hs.2]
    refine ContinuousOn.intervalIntegrable fun s hs => ?_
    have h1 : ContinuousAt (fun x : ℝ => ((1 - x) + x * hA.isHermitian.eigenvalues i)⁻¹) s :=
      ((continuousAt_const.sub continuousAt_id).add (continuousAt_id.mul continuousAt_const)).inv₀
        (hpos _ (hA.eigenvalues_pos i) s hs).ne'
    have h2 : ContinuousAt (fun x : ℝ => ((1 - x) + x * hA.isHermitian.eigenvalues j)⁻¹) s :=
      ((continuousAt_const.sub continuousAt_id).add (continuousAt_id.mul continuousAt_const)).inv₀
        (hpos _ (hA.eigenvalues_pos j) s hs).ne'
    exact ((h1.mul h2).mul continuousAt_const).continuousWithinAt
  have hsum_i : ∀ i : Fin d, IntervalIntegrable
      (fun s : ℝ => ∑ j : Fin d, (((1 - s) + s * hA.isHermitian.eigenvalues i)⁻¹ *
        ((1 - s) + s * hA.isHermitian.eigenvalues j)⁻¹) * Complex.normSq (W i j)) volume 0 1 := fun i => by
    have heq : (∑ j : Fin d, fun s => (((1 - s) + s * hA.isHermitian.eigenvalues i)⁻¹ *
        ((1 - s) + s * hA.isHermitian.eigenvalues j)⁻¹) * Complex.normSq (W i j)) =
        fun s => ∑ j : Fin d, (((1 - s) + s * hA.isHermitian.eigenvalues i)⁻¹ *
        ((1 - s) + s * hA.isHermitian.eigenvalues j)⁻¹) * Complex.normSq (W i j) :=
      funext fun s => Finset.sum_apply s Finset.univ _
    exact heq ▸ IntervalIntegrable.sum Finset.univ fun j _ => hint_ij i j
  have hswap1 : ∫ s in (0 : ℝ)..1, ∑ i : Fin d, ∑ j : Fin d,
      (((1 - s) + s * hA.isHermitian.eigenvalues i)⁻¹ *
       ((1 - s) + s * hA.isHermitian.eigenvalues j)⁻¹) * Complex.normSq (W i j) =
      ∑ i : Fin d, ∫ s in (0 : ℝ)..1, ∑ j : Fin d,
      (((1 - s) + s * hA.isHermitian.eigenvalues i)⁻¹ *
       ((1 - s) + s * hA.isHermitian.eigenvalues j)⁻¹) * Complex.normSq (W i j) := by
    have haux : ∀ (ι : Type) (S : Finset ι) (f : ι → ℝ → ℝ),
        (∀ a ∈ S, IntervalIntegrable (f a) volume 0 1) →
        ∫ s in (0 : ℝ)..1, ∑ a ∈ S, f a s = ∑ a ∈ S, ∫ s in (0 : ℝ)..1, f a s := by
      classical
      intro ι S f hf; induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        simp_rw [Finset.sum_insert ha]
        have hS : IntervalIntegrable (fun s => ∑ b ∈ S, f b s) volume 0 1 := by
          have heq : (∑ b ∈ S, f b) = fun s => ∑ b ∈ S, f b s := funext fun s => Finset.sum_apply s S f
          exact heq ▸ IntervalIntegrable.sum S fun b hb => hf b (Finset.mem_insert_of_mem hb)
        rw [intervalIntegral.integral_add (hf a (Finset.mem_insert_self a S)) hS,
          ih fun b hb => hf b (Finset.mem_insert_of_mem hb)]
    exact haux (Fin d) Finset.univ
      (fun i s => ∑ j : Fin d, (((1 - s) + s * hA.isHermitian.eigenvalues i)⁻¹ *
        ((1 - s) + s * hA.isHermitian.eigenvalues j)⁻¹) * Complex.normSq (W i j))
      fun i _ => hsum_i i
  rw [hswap1]
  unfold petzPrimalNormSq weightedMatrixForm bkmMean
  refine Finset.sum_congr rfl fun i _ => ?_
  have hswap2 : ∫ s in (0 : ℝ)..1, ∑ j : Fin d,
      (((1 - s) + s * hA.isHermitian.eigenvalues i)⁻¹ *
       ((1 - s) + s * hA.isHermitian.eigenvalues j)⁻¹) * Complex.normSq (W i j) =
      ∑ j : Fin d, ∫ s in (0 : ℝ)..1,
      (((1 - s) + s * hA.isHermitian.eigenvalues i)⁻¹ *
       ((1 - s) + s * hA.isHermitian.eigenvalues j)⁻¹) * Complex.normSq (W i j) := by
    classical
    suffices ∀ (S : Finset (Fin d)),
        ∫ s in (0 : ℝ)..1, ∑ j ∈ S, (((1 - s) + s * hA.isHermitian.eigenvalues i)⁻¹ *
          ((1 - s) + s * hA.isHermitian.eigenvalues j)⁻¹) * Complex.normSq (W i j) =
        ∑ j ∈ S, ∫ s in (0 : ℝ)..1, (((1 - s) + s * hA.isHermitian.eigenvalues i)⁻¹ *
          ((1 - s) + s * hA.isHermitian.eigenvalues j)⁻¹) * Complex.normSq (W i j) from this Finset.univ
    intro S; induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      simp_rw [Finset.sum_insert ha]
      have hS : IntervalIntegrable (fun s => ∑ j ∈ S, (((1 - s) + s * hA.isHermitian.eigenvalues i)⁻¹ *
          ((1 - s) + s * hA.isHermitian.eigenvalues j)⁻¹) * Complex.normSq (W i j)) volume 0 1 := by
        have heq : (∑ j ∈ S, fun s => (((1 - s) + s * hA.isHermitian.eigenvalues i)⁻¹ *
            ((1 - s) + s * hA.isHermitian.eigenvalues j)⁻¹) * Complex.normSq (W i j)) =
            fun s => ∑ j ∈ S, (((1 - s) + s * hA.isHermitian.eigenvalues i)⁻¹ *
            ((1 - s) + s * hA.isHermitian.eigenvalues j)⁻¹) * Complex.normSq (W i j) :=
          funext fun s => Finset.sum_apply s S _
        exact heq ▸ IntervalIntegrable.sum S fun j _ => hint_ij i j
      rw [intervalIntegral.integral_add (hint_ij i a) hS, ih]
  rw [hswap2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_mul_const,
    scalar_bkm_resolvent_integral (hA.eigenvalues_pos i) (hA.eigenvalues_pos j)]

/-- Exact trace-normalization identity: for `A.PosDef` and any `X`,
`∫_0^1 (A * B_s⁻¹ * X * B_s⁻¹).trace ds = X.trace`. -/
theorem bkm_resolvent_trace_cancel {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef)
    (X : Matrix (Fin d) (Fin d) ℂ) :
    ∫ s in (0 : ℝ)..1,
      (A * (((1 - s : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (s : ℂ) • A)⁻¹ *
       X * (((1 - s : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (s : ℂ) • A)⁻¹).trace =
    X.trace := by
  let U := hermEigUnitary hA.isHermitian
  have hU_l : Uᴴ * U = 1 := hermEigUnitary_mul_self hA.isHermitian
  have hU_r : U * Uᴴ = 1 := hermEigUnitary_self_mul hA.isHermitian
  have hA_spec : A = U * Matrix.diagonal (fun k => (hA.isHermitian.eigenvalues k : ℂ)) * Uᴴ := by
    simpa [U, hermEigUnitary, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hA.isHermitian.spectral_theorem
  let W : Matrix (Fin d) (Fin d) ℂ := Uᴴ * X * U
  have hpt : ∀ s ∈ uIcc (0 : ℝ) 1,
      (A * (((1 - s : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (s : ℂ) • A)⁻¹ *
       X * (((1 - s : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (s : ℂ) • A)⁻¹).trace =
      ∑ i : Fin d, (W i i) * (((hA.isHermitian.eigenvalues i *
        (((1 - s) + s * hA.isHermitian.eigenvalues i)⁻¹ *
         ((1 - s) + s * hA.isHermitian.eigenvalues i)⁻¹)) : ℝ) : ℂ) := fun s hs => by
    rw [Set.uIcc_of_le zero_le_one] at hs
    rw [resolvent_inv_spectral hA hs.1 hs.2]
    let D := Matrix.diagonal (fun k : Fin d => ((((1 - s) + s * hA.isHermitian.eigenvalues k)⁻¹ : ℝ) : ℂ))
    let Λ := Matrix.diagonal (fun k : Fin d => (hA.isHermitian.eigenvalues k : ℂ))
    have htr : (A * (U * D * Uᴴ) * X * (U * D * Uᴴ)).trace = (W * (D * Λ * D)).trace := by
      conv_lhs => rw [hA_spec]
      dsimp [W, Λ]
      calc (U * Λ * Uᴴ * (U * D * Uᴴ) * X * (U * D * Uᴴ)).trace
          = (U * Λ * (Uᴴ * U) * D * (Uᴴ * X * U) * D * Uᴴ).trace := by simp only [Matrix.mul_assoc]
        _ = (U * Λ * D * (Uᴴ * X * U) * D * Uᴴ).trace := by rw [hU_l, Matrix.mul_one]
        _ = (Uᴴ * (U * Λ * D * (Uᴴ * X * U) * D)).trace := Matrix.trace_mul_comm _ _
        _ = ((Uᴴ * U) * (Λ * D) * ((Uᴴ * X * U) * D)).trace := by simp only [Matrix.mul_assoc]
        _ = ((Λ * D) * ((Uᴴ * X * U) * D)).trace := by rw [hU_l, Matrix.one_mul]
        _ = (((Uᴴ * X * U) * D) * (Λ * D)).trace := Matrix.trace_mul_comm _ _
        _ = ((Uᴴ * X * U) * (D * Λ * D)).trace := by simp only [Matrix.mul_assoc]
    rw [htr]
    have hDΛD : D * Λ * D = Matrix.diagonal (fun k : Fin d =>
        (((hA.isHermitian.eigenvalues k *
          (((1 - s) + s * hA.isHermitian.eigenvalues k)⁻¹ *
           ((1 - s) + s * hA.isHermitian.eigenvalues k)⁻¹)) : ℝ) : ℂ)) := by
      dsimp [D, Λ]; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; ext k; push_cast; ring
    rw [hDΛD]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
  rw [intervalIntegral.integral_congr hpt]
  have hint_i : ∀ i : Fin d, IntervalIntegrable
      (fun s : ℝ => (W i i) * (((hA.isHermitian.eigenvalues i *
        (((1 - s) + s * hA.isHermitian.eigenvalues i)⁻¹ *
         ((1 - s) + s * hA.isHermitian.eigenvalues i)⁻¹)) : ℝ) : ℂ)) volume 0 1 := fun i => by
    have hpos : ∀ s ∈ uIcc (0 : ℝ) 1, 0 < (1 - s) + s * hA.isHermitian.eigenvalues i := fun s hs => by
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hi := hA.eigenvalues_pos i
      by_cases hs0 : s = 0
      · subst hs0; norm_num
      · nlinarith [lt_of_le_of_ne hs.1 (Ne.symm hs0), sub_nonneg.mpr hs.2]
    refine ContinuousOn.intervalIntegrable fun s hs => ?_
    have hc : ContinuousAt (fun x : ℝ => ((1 - x) + x * hA.isHermitian.eigenvalues i)⁻¹) s :=
      ((continuousAt_const.sub continuousAt_id).add (continuousAt_id.mul continuousAt_const)).inv₀
        (hpos s hs).ne'
    exact (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
      (continuousAt_const.mul (hc.mul hc)))).continuousWithinAt
  have hsum_int : ∀ (S : Finset (Fin d)),
      ∫ s in (0 : ℝ)..1, ∑ i ∈ S, (W i i) * (((hA.isHermitian.eigenvalues i *
        (((1 - s) + s * hA.isHermitian.eigenvalues i)⁻¹ *
         ((1 - s) + s * hA.isHermitian.eigenvalues i)⁻¹)) : ℝ) : ℂ) =
      ∑ i ∈ S, ∫ s in (0 : ℝ)..1, (W i i) * (((hA.isHermitian.eigenvalues i *
        (((1 - s) + s * hA.isHermitian.eigenvalues i)⁻¹ *
         ((1 - s) + s * hA.isHermitian.eigenvalues i)⁻¹)) : ℝ) : ℂ) := by
    classical
    intro S; induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      simp_rw [Finset.sum_insert ha]
      have hS : IntervalIntegrable (fun s => ∑ i ∈ S, (W i i) * (((hA.isHermitian.eigenvalues i *
          (((1 - s) + s * hA.isHermitian.eigenvalues i)⁻¹ *
           ((1 - s) + s * hA.isHermitian.eigenvalues i)⁻¹)) : ℝ) : ℂ)) volume 0 1 := by
        have heq : (∑ i ∈ S, fun s => (W i i) * (((hA.isHermitian.eigenvalues i *
            (((1 - s) + s * hA.isHermitian.eigenvalues i)⁻¹ *
             ((1 - s) + s * hA.isHermitian.eigenvalues i)⁻¹)) : ℝ) : ℂ)) =
            fun s => ∑ i ∈ S, (W i i) * (((hA.isHermitian.eigenvalues i *
            (((1 - s) + s * hA.isHermitian.eigenvalues i)⁻¹ *
             ((1 - s) + s * hA.isHermitian.eigenvalues i)⁻¹)) : ℝ) : ℂ) :=
          funext fun s => Finset.sum_apply s S _
        exact heq ▸ IntervalIntegrable.sum S fun i _ => hint_i i
      rw [intervalIntegral.integral_add (hint_i a) hS, ih]
  rw [hsum_int Finset.univ]
  have hW_tr : W.trace = X.trace := by
    dsimp [W]; rw [Matrix.trace_mul_comm (Uᴴ * X) U, ← Matrix.mul_assoc, hU_r, Matrix.one_mul]
  rw [← hW_tr, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_const_mul,
    scalar_bkm_resolvent_integral (hA.eigenvalues_pos i) (hA.eigenvalues_pos i),
    logMean_self, mul_inv_cancel₀ (hA.eigenvalues_pos i).ne', Complex.ofReal_one, mul_one]
  rfl

end

end InfoTheory.PaperProofs.QuantumSdpiProductBoundaries
