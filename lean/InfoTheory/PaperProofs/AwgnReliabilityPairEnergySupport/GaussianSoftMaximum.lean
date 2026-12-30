import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Smooth approximation of the maximum likelihood ratio used in the AWGN
covariance comparison. -/

open Finset Filter MeasureTheory Topology
open scoped ENNReal

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

/-- The smooth approximation to the maximum of the exponentiated scores. -/
noncomputable def gaussianSoftMax {M : ℕ} (β : ℝ) (w : Fin M → ℝ) : ℝ :=
  (∑ i, Real.exp (β * w i)) ^ (1 / β)

theorem gaussianSoftMax_bounds {M : ℕ} (hM : 1 ≤ M) {β : ℝ} (hβ : 0 < β)
    (w : Fin M → ℝ) :
    Finset.univ.sup (fun i => ENNReal.ofReal (Real.exp (w i))) ≤
      ENNReal.ofReal (gaussianSoftMax β w) ∧
    ENNReal.ofReal (gaussianSoftMax β w) ≤ ENNReal.ofReal ((M : ℝ) ^ (1 / β)) *
      Finset.univ.sup (fun i => ENNReal.ofReal (Real.exp (w i))) := by
  have hNonempty : (Finset.univ : Finset (Fin M)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨j, hj, hMax⟩ := Finset.exists_max_image Finset.univ w hNonempty
  let e := Real.exp (w j)
  have he : 0 < e := Real.exp_pos _
  have hSup : Finset.univ.sup (fun i => ENNReal.ofReal (Real.exp (w i))) =
      ENNReal.ofReal e :=
    le_antisymm
      (Finset.sup_le fun i hi => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hMax i hi)))
      (Finset.le_sup (f := fun i => ENNReal.ofReal (Real.exp (w i))) hj)
  have hTerm (i : Fin M) : Real.exp (β * w i) = Real.exp (w i) ^ β := by
    rw [mul_comm β, Real.exp_mul]
  have hLower : e ^ β ≤ ∑ i, Real.exp (β * w i) := by
    rw [← hTerm j]
    exact Finset.single_le_sum (fun i _ => (Real.exp_pos (β * w i)).le) hj
  have hUpper : (∑ i, Real.exp (β * w i)) ≤ (M : ℝ) * e ^ β := by
    calc
      (∑ i, Real.exp (β * w i)) ≤ ∑ _i : Fin M, e ^ β := by
        apply Finset.sum_le_sum
        intro i hi
        rw [hTerm i]
        exact Real.rpow_le_rpow (Real.exp_pos _).le (Real.exp_le_exp.mpr (hMax i hi)) hβ.le
      _ = _ := by simp
  have hPower : (e ^ β) ^ (1 / β) = e := by
    have hUnit : β * (1 / β) = 1 := by field_simp [hβ.ne']
    rw [← Real.rpow_mul he.le, hUnit, Real.rpow_one]
  have hScale : 0 ≤ (M : ℝ) ^ (1 / β) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [hSup, ← ENNReal.ofReal_mul hScale]
  constructor
  · apply ENNReal.ofReal_le_ofReal
    rw [← hPower]
    exact Real.rpow_le_rpow (Real.rpow_nonneg he.le _) hLower (by positivity)
  · apply ENNReal.ofReal_le_ofReal
    unfold gaussianSoftMax
    calc
      ((∑ i, Real.exp (β * w i)) : ℝ) ^ (1 / β) ≤
          ((M : ℝ) * e ^ β) ^ (1 / β) :=
        Real.rpow_le_rpow (Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)) hUpper
          (by positivity)
      _ = _ := by rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg he.le _), hPower]

/-- Under a finite maximum-likelihood moment, the expected smooth maximum
converges to the expected likelihood maximum. -/
theorem tendsto_gaussianSoftMax_lintegral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {M : ℕ} (hM : 1 ≤ M) (w : Ω → Fin M → ℝ)
    (hFinite : (∫⁻ z, Finset.univ.sup (fun i => ENNReal.ofReal (Real.exp (w z i))) ∂μ) ≠ ⊤) :
    Tendsto (fun β : ℝ => (∫⁻ z, ENNReal.ofReal (gaussianSoftMax β (w z)) ∂μ).toReal)
      atTop (𝓝 (∫⁻ z, Finset.univ.sup (fun i => ENNReal.ofReal (Real.exp (w z i))) ∂μ).toReal) := by
  let f (z : Ω) := Finset.univ.sup (fun i => ENNReal.ofReal (Real.exp (w z i)))
  let A := ∫⁻ z, f z ∂μ
  have hA : A ≠ ⊤ := hFinite
  have hMPos : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hConst : Tendsto (fun β : ℝ => (M : ℝ) ^ (1 / β)) atTop (𝓝 1) := by
    have hInv : Tendsto (fun β : ℝ => 1 / β) atTop (𝓝 0) := by
      simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun β : ℝ => β⁻¹) atTop (𝓝 0))
    have hLog : Tendsto (fun β : ℝ => Real.log (M : ℝ) * (1 / β)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hInv.const_mul (Real.log (M : ℝ))
    simpa only [Real.rpow_def_of_pos hMPos, Real.exp_zero, Function.comp_def] using
      (Real.continuous_exp.tendsto 0).comp hLog
  have hUpperTendsto : Tendsto (fun β : ℝ => (M : ℝ) ^ (1 / β) * A.toReal) atTop (𝓝 A.toReal) := by
    simpa using hConst.mul_const A.toReal
  have hComparison (β : ℝ) (hβ : 0 < β) :
      A.toReal ≤ (∫⁻ z, ENNReal.ofReal (gaussianSoftMax β (w z)) ∂μ).toReal ∧
      (∫⁻ z, ENNReal.ofReal (gaussianSoftMax β (w z)) ∂μ).toReal ≤ (M : ℝ) ^ (1 / β) * A.toReal := by
    let c := ENNReal.ofReal ((M : ℝ) ^ (1 / β))
    have hBound : (∫⁻ z, ENNReal.ofReal (gaussianSoftMax β (w z)) ∂μ) ≤ c * A := by
      rw [← lintegral_const_mul' c f ENNReal.ofReal_ne_top]
      exact lintegral_mono fun z => (gaussianSoftMax_bounds hM hβ (w z)).2
    have hcA : c * A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA
    have hLower := ENNReal.toReal_mono (ne_top_of_le_ne_top hcA hBound)
      (lintegral_mono fun z => (gaussianSoftMax_bounds hM hβ (w z)).1)
    have hUpper := ENNReal.toReal_mono hcA hBound
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hMPos.le _)] at hUpper
    exact ⟨hLower, hUpper⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpperTendsto
    ((eventually_gt_atTop 0).mono fun β hβ => (hComparison β hβ).1)
    ((eventually_gt_atTop 0).mono fun β hβ => (hComparison β hβ).2)


theorem gaussianScoreMass_pos {M : ℕ} (hM : 1 ≤ M) (β : ℝ) (w : Fin M → ℝ) :
    0 < ∑ i, Real.exp (β * w i) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩

private theorem hasDerivAt_gaussianScoreExp {M : ℕ} (β : ℝ)
    (w v : Fin M → ℝ) (t : ℝ) (i : Fin M) :
    HasDerivAt (fun s => Real.exp (β * (w i + s * v i)))
      (Real.exp (β * (w i + t * v i)) * (β * v i)) t := by
  have hLine := (hasDerivAt_const t (w i)).add ((hasDerivAt_id t).mul_const (v i))
  simpa only [id_eq, one_mul, zero_add, Pi.add_apply] using (hLine.const_mul β).exp

private theorem hasDerivAt_gaussianScoreMass {M : ℕ} (β : ℝ)
    (w v : Fin M → ℝ) (t : ℝ) :
    HasDerivAt (fun s => ∑ i, Real.exp (β * (w i + s * v i)))
      (β * ∑ i, Real.exp (β * (w i + t * v i)) * v i) t := by
  convert HasDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => hasDerivAt_gaussianScoreExp β w v t i) using 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The normalized exponential weight of an individual likelihood score. -/
noncomputable def gaussianSoftMaxWeight {M : ℕ} (β : ℝ) (w : Fin M → ℝ) (i : Fin M) : ℝ :=
  Real.exp (β * w i) / ∑ j, Real.exp (β * w j)

/-- The weighted mean of a direction at the given score vector. -/
noncomputable def gaussianSoftMaxMean {M : ℕ} (β : ℝ) (w v : Fin M → ℝ) : ℝ :=
  (∑ i, Real.exp (β * w i) * v i) / ∑ i, Real.exp (β * w i)

/-- Along a line in score space, the derivative of the smooth maximum is its
value times the exponential-weighted mean of the line direction. -/
theorem hasDerivAt_gaussianSoftMax_affine {M : ℕ} (hM : 1 ≤ M) {β : ℝ} (hβ : 0 < β)
    (w v : Fin M → ℝ) (t : ℝ) :
    let wAt := fun i => w i + t * v i
    HasDerivAt (fun s => gaussianSoftMax β (fun i => w i + s * v i))
      (gaussianSoftMax β wAt * gaussianSoftMaxMean β wAt v) t := by
  dsimp only
  have hZ := gaussianScoreMass_pos hM β (fun i => w i + t * v i)
  unfold gaussianSoftMax gaussianSoftMaxMean
  convert (hasDerivAt_gaussianScoreMass β w v t).rpow_const
    (p := 1 / β) (Or.inl hZ.ne') using 1
  rw [Real.rpow_sub_one hZ.ne']
  field_simp [hβ.ne', hZ.ne']

/-- The derivative of a weighted smooth maximum gives the Hessian action used
in the Gaussian covariance interpolation. -/
theorem hasDerivAt_gaussianSoftMax_weighted_affine {M : ℕ} (hM : 1 ≤ M)
    {β : ℝ} (hβ : 0 < β) (w v : Fin M → ℝ) (i : Fin M) (t : ℝ) :
    let wAt := fun j => w j + t * v j
    let bAt := gaussianSoftMaxWeight β wAt i
    HasDerivAt (fun s => gaussianSoftMax β (fun j => w j + s * v j) *
      gaussianSoftMaxWeight β (fun j => w j + s * v j) i)
      (gaussianSoftMax β wAt * bAt * (β * v i + (1 - β) * gaussianSoftMaxMean β wAt v)) t := by
  let u (s : ℝ) := fun j => w j + s * v j
  have hZ := gaussianScoreMass_pos hM β (u t)
  have hWeight :
      HasDerivAt (fun s => gaussianSoftMaxWeight β (u s) i)
        (β * gaussianSoftMaxWeight β (u t) i * (v i - gaussianSoftMaxMean β (u t) v)) t := by
    unfold gaussianSoftMaxWeight gaussianSoftMaxMean u
    convert (hasDerivAt_gaussianScoreExp β w v t i).div
      (hasDerivAt_gaussianScoreMass β w v t) hZ.ne' using 1
    dsimp [u] at hZ
    generalize (∑ j, Real.exp (β * (w j + t * v j))) = Z at hZ ⊢
    generalize (∑ j, Real.exp (β * (w j + t * v j)) * v j) = S
    field_simp [hZ.ne']
  convert (hasDerivAt_gaussianSoftMax_affine hM hβ w v t).mul hWeight using 1
  dsimp only [u]
  ring


theorem gaussianSoftMaxWeight_bounds {M : ℕ} (hM : 1 ≤ M)
    (β : ℝ) (w : Fin M → ℝ) (i : Fin M) :
    0 ≤ gaussianSoftMaxWeight β w i ∧ gaussianSoftMaxWeight β w i ≤ 1 := by
  unfold gaussianSoftMaxWeight
  have hMass := gaussianScoreMass_pos hM β w
  refine ⟨div_nonneg (Real.exp_pos _).le hMass.le, (div_le_one hMass).mpr ?_⟩
  exact Finset.single_le_sum (fun j _ => (Real.exp_pos (β * w j)).le) (Finset.mem_univ i)

theorem abs_gaussianSoftMaxMean_le {M : ℕ} (hM : 1 ≤ M)
    (β : ℝ) (w v : Fin M → ℝ) :
    |gaussianSoftMaxMean β w v| ≤ ∑ i, |v i| := by
  have hMass := gaussianScoreMass_pos hM β w
  rw [gaussianSoftMaxMean, abs_div, abs_of_pos hMass]
  apply (div_le_iff₀ hMass).mpr
  refine (Finset.abs_sum_le_sum_abs _ Finset.univ).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le, mul_comm (∑ j, |v j|)]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i))
    (Real.exp_pos _).le

theorem gaussianSoftMax_le_exp_sum {M : ℕ} (hM : 1 ≤ M) {β : ℝ} (hβ : 0 < β)
    (u : Fin M → ℝ) :
    gaussianSoftMax β u ≤ (M : ℝ) ^ (1 / β) * ∑ i, Real.exp (u i) := by
  let A := (M : ℝ) ^ (1 / β)
  have hA : 0 ≤ A := Real.rpow_nonneg (Nat.cast_nonneg M) _
  have hSum : Finset.univ.sup (fun i => ENNReal.ofReal (Real.exp (u i))) ≤
      ENNReal.ofReal (∑ i, Real.exp (u i)) :=
    Finset.sup_le fun i hi => ENNReal.ofReal_le_ofReal
      (Finset.single_le_sum (fun j _ => (Real.exp_pos (u j)).le) hi)
  have hMultiply :
      ENNReal.ofReal A * Finset.univ.sup (fun i => ENNReal.ofReal (Real.exp (u i))) ≤
        ENNReal.ofReal A * ENNReal.ofReal (∑ i, Real.exp (u i)) := by gcongr
  have hSoft := (gaussianSoftMax_bounds hM hβ u).2.trans hMultiply
  rwa [← ENNReal.ofReal_mul hA, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hSoft

private theorem gaussianSoftMax_affine_bound {M : ℕ} (hM : 1 ≤ M) {β : ℝ} (hβ : 0 < β)
    (w v : Fin M → ℝ) (t : ℝ) :
    gaussianSoftMax β (fun i => w i + t * v i) ≤
      ((M : ℝ) ^ (1 / β) * ∑ i, Real.exp (w i)) * Real.exp ((∑ i, |v i|) * |t|) := by
  let u (i : Fin M) := w i + t * v i
  let K := ∑ i, |v i|
  let A := (M : ℝ) ^ (1 / β)
  have hA : 0 ≤ A := Real.rpow_nonneg (Nat.cast_nonneg M) _
  refine (gaussianSoftMax_le_exp_sum hM hβ u).trans ?_
  change A * ∑ i, Real.exp (u i) ≤ (A * ∑ i, Real.exp (w i)) * Real.exp (K * |t|)
  calc
    A * ∑ i, Real.exp (u i) ≤ A * ∑ i, Real.exp (w i) * Real.exp (K * |t|) := by
      apply mul_le_mul_of_nonneg_left _ hA
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hDir : |v i| ≤ K :=
        Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)
      have hProd : t * v i ≤ K * |t| := by
        calc t * v i ≤ |t * v i| := le_abs_self _
          _ = |v i| * |t| := by rw [abs_mul, mul_comm]
          _ ≤ K * |t| := mul_le_mul_of_nonneg_right hDir (abs_nonneg t)
      exact add_le_add (le_rfl : w i ≤ w i) hProd
    _ = _ := by rw [← Finset.sum_mul, mul_assoc]

/-- A weighted smooth maximum and the derivative along any score line have
a common exponential bound. -/
theorem gaussianSoftMax_weighted_affine_exp_bound {M : ℕ}
    (hM : 1 ≤ M) {β : ℝ} (hβ : 0 < β) (w v : Fin M → ℝ) (i : Fin M) :
    ∃ C K : ℝ, 0 ≤ C ∧
      (∀ t, let u := fun j => w j + t * v j
        |gaussianSoftMax β u * gaussianSoftMaxWeight β u i| ≤ C * Real.exp (K * |t|)) ∧
      (∀ t, let u := fun j => w j + t * v j
        |gaussianSoftMax β u * gaussianSoftMaxWeight β u i *
          (β * v i + (1 - β) * gaussianSoftMaxMean β u v)| ≤ C * Real.exp (K * |t|)) := by
  let K := ∑ i, |v i|
  let A := (M : ℝ) ^ (1 / β) * ∑ i, Real.exp (w i)
  let D := (β + |1 - β|) * K
  have hK : 0 ≤ K := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hD : 0 ≤ D := mul_nonneg (add_nonneg hβ.le (abs_nonneg _)) hK
  have hWeighted (t : ℝ) :
      |gaussianSoftMax β (fun j => w j + t * v j) *
        gaussianSoftMaxWeight β (fun j => w j + t * v j) i| ≤ A * Real.exp (K * |t|) := by
    let u (j : Fin M) := w j + t * v j
    have hSoft : 0 ≤ gaussianSoftMax β u := by unfold gaussianSoftMax; positivity
    obtain ⟨hWeight₀, hWeight₁⟩ := gaussianSoftMaxWeight_bounds hM β u i
    change |gaussianSoftMax β u * gaussianSoftMaxWeight β u i| ≤ _
    rw [abs_of_nonneg (mul_nonneg hSoft hWeight₀)]
    exact (mul_le_of_le_one_right hSoft hWeight₁).trans
      (gaussianSoftMax_affine_bound hM hβ w v t)
  refine ⟨A * (1 + D), K, mul_nonneg hA (by linarith), ?_, ?_⟩
  · intro t
    refine (hWeighted t).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    exact le_mul_of_one_le_right hA (by linarith)
  · intro t
    let u (j : Fin M) := w j + t * v j
    have hDir : |v i| ≤ K :=
      Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)
    have hSlope : |β * v i + (1 - β) * gaussianSoftMaxMean β u v| ≤ D := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hβ.le, show D = β * K + |1 - β| * K by dsimp [D]; ring]
      exact add_le_add (mul_le_mul_of_nonneg_left hDir hβ.le)
        (mul_le_mul_of_nonneg_left (abs_gaussianSoftMaxMean_le hM β u v) (abs_nonneg _))
    change |gaussianSoftMax β u * gaussianSoftMaxWeight β u i *
      (β * v i + (1 - β) * gaussianSoftMaxMean β u v)| ≤ _
    rw [abs_mul]
    calc
      _ ≤ (A * Real.exp (K * |t|)) * D :=
        mul_le_mul (hWeighted t) hSlope (abs_nonneg _) (mul_nonneg hA (Real.exp_pos _).le)
      _ = (A * D) * Real.exp (K * |t|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hA)
        (Real.exp_pos _).le

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
