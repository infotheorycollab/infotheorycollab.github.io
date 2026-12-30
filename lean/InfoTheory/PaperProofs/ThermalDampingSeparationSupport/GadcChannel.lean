import InfoTheory.Bridge.Quantum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Generalized Amplitude Damping Channel (`GadcChannel`)

Exact Kraus representation, matrix action, Choi matrix positivity, bit-flip symmetry,
convex-mixture decomposition, fixed-bath composition, ground-state post-processing,
and the rescaled parameter `K = (1 - 2g) / (g^2 p (1 - p))` for the qubit
generalized amplitude damping (GAD) channel `𝒜_{g,p}`.
-/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.ThermalDampingSeparationSupport.GadcChannel

open InfoTheory InfoTheory.Bridge

/-- Kraus operator `E_0 = √(1 - p) diag(1, √(1 - g))`. -/
noncomputable def gadcE0 (g p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.sqrt (1 - p) : ℂ), 0; 0, (Real.sqrt (1 - p) * Real.sqrt (1 - g) : ℂ)]

/-- Kraus operator `E_1 = √(g(1 - p)) |0⟩⟨1|`. -/
noncomputable def gadcE1 (g p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, (Real.sqrt (g * (1 - p)) : ℂ); 0, 0]

/-- Kraus operator `E_2 = √p diag(√(1 - g), 1)`. -/
noncomputable def gadcE2 (g p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.sqrt p * Real.sqrt (1 - g) : ℂ), 0; 0, (Real.sqrt p : ℂ)]

/-- Kraus operator `E_3 = √(gp) |1⟩⟨0|`. -/
noncomputable def gadcE3 (g p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 0; (Real.sqrt (g * p) : ℂ), 0]

/-- Kraus family for the GAD channel `𝒜_{g,p}` indexed by `Fin 4`. -/
noncomputable def gadcKraus (g p : ℝ) : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => gadcE0 g p
  | ⟨1, _⟩ => gadcE1 g p
  | ⟨2, _⟩ => gadcE2 g p
  | ⟨3, _⟩ => gadcE3 g p

private lemma ofReal_sqrt_mul_self {x : ℝ} (hx : 0 ≤ x) :
    ((Real.sqrt x : ℝ) : ℂ) * ((Real.sqrt x : ℝ) : ℂ) = (x : ℂ) := by
  exact_mod_cast Real.mul_self_sqrt hx

/-- The GAD channel `𝒜_{g,p}` as a CPTP `QuantumChannel 2 2`. -/
noncomputable def gadcChannel (g p : ℝ)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : QuantumChannel 2 2 where
  numKraus := 4
  kraus := gadcKraus g p
  tracePreserving := by
    have h1g : 0 ≤ 1 - g := by linarith
    have h1p : 0 ≤ 1 - p := by linarith
    have hgp : 0 ≤ g * p := mul_nonneg hg0 hp0
    have hg1p : 0 ≤ g * (1 - p) := mul_nonneg hg0 h1p
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_four, gadcKraus, gadcE0, gadcE1, gadcE2, gadcE3,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    · norm_cast
      have h1 := Real.mul_self_sqrt h1p
      have h2 := Real.mul_self_sqrt hp0
      have h3 := Real.mul_self_sqrt h1g
      have h4 := Real.mul_self_sqrt hgp
      nlinarith
    · norm_cast
      have h1 := Real.mul_self_sqrt h1p
      have h2 := Real.mul_self_sqrt hp0
      have h3 := Real.mul_self_sqrt h1g
      have h4 := Real.mul_self_sqrt hg1p
      nlinarith

/-- Explicit `2 × 2` matrix action of `𝒜_{g,p}` on any matrix `Y`. -/
theorem gadc_applyMat (g p : ℝ)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    (gadcChannel g p hg0 hg1 hp0 hp1).applyMat Y =
      !![((1 - g * p : ℝ) : ℂ) * Y 0 0 + ((g * (1 - p) : ℝ) : ℂ) * Y 1 1,
          ((Real.sqrt (1 - g) : ℝ) : ℂ) * Y 0 1;
         ((Real.sqrt (1 - g) : ℝ) : ℂ) * Y 1 0,
          ((g * p : ℝ) : ℂ) * Y 0 0 + ((1 - g * (1 - p) : ℝ) : ℂ) * Y 1 1] := by
  have h1g : 0 ≤ 1 - g := by linarith
  have h1p : 0 ≤ 1 - p := by linarith
  have hgp : 0 ≤ g * p := mul_nonneg hg0 hp0
  have hg1p : 0 ≤ g * (1 - p) := mul_nonneg hg0 h1p
  have hs1p : ((Real.sqrt (1 - p) : ℝ) : ℂ) * ((Real.sqrt (1 - p) : ℝ) : ℂ) = ((1 - p : ℝ) : ℂ) :=
    ofReal_sqrt_mul_self h1p
  have hsp : ((Real.sqrt p : ℝ) : ℂ) * ((Real.sqrt p : ℝ) : ℂ) = (p : ℂ) :=
    ofReal_sqrt_mul_self hp0
  have hs1g : ((Real.sqrt (1 - g) : ℝ) : ℂ) * ((Real.sqrt (1 - g) : ℝ) : ℂ) = ((1 - g : ℝ) : ℂ) :=
    ofReal_sqrt_mul_self h1g
  have hsgp : ((Real.sqrt (g * p) : ℝ) : ℂ) * ((Real.sqrt (g * p) : ℝ) : ℂ) = ((g * p : ℝ) : ℂ) :=
    ofReal_sqrt_mul_self hgp
  have hsg1p : ((Real.sqrt (g * (1 - p)) : ℝ) : ℂ) * ((Real.sqrt (g * (1 - p)) : ℝ) : ℂ) =
      ((g * (1 - p) : ℝ) : ℂ) :=
    ofReal_sqrt_mul_self hg1p
  push_cast at hs1p hsp hs1g hsgp hsg1p
  unfold QuantumChannel.applyMat gadcChannel
  dsimp only
  rw [Fin.sum_univ_four]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gadcKraus, gadcE0, gadcE1, gadcE2, gadcE3, Matrix.vecMul, dotProduct, Matrix.mul_apply,
      Fin.sum_univ_two]
  · linear_combination Y 0 0 * (hs1p + ((Real.sqrt (1 - g) : ℂ) ^ 2) * hsp + (p : ℂ) * hs1g) + Y 1 1 * hsg1p
  · linear_combination Y 0 1 * ((Real.sqrt (1 - g) : ℂ) * (hs1p + hsp))
  · linear_combination Y 1 0 * ((Real.sqrt (1 - g) : ℂ) * (hs1p + hsp))
  · linear_combination Y 0 0 * hsgp + Y 1 1 * (hsp + ((Real.sqrt (1 - g) : ℂ) ^ 2) * hs1p + (1 - (p : ℂ)) * hs1g)

/-- Bit-flip covariance: `𝒜_{g, 1 - p}(Y) = X 𝒜_{g, p}(X Y X) X`. -/
theorem gadc_bitflip (g p : ℝ)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    (gadcChannel g (1 - p) hg0 hg1 (by linarith) (by linarith)).applyMat Y =
      pauliX * (gadcChannel g p hg0 hg1 hp0 hp1).applyMat (pauliX * Y * pauliX) * pauliX := by
  rw [gadc_applyMat, gadc_applyMat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring

/-- Convex mixture decomposition: for `0 ≤ p < q ≤ 1/2`, `𝒜_{g, q} = (1 - w) 𝒜_{g, p} + w 𝒜_{g, 1-p}`
with `w = (q - p) / (1 - 2p)`. -/
theorem gadc_convex_mix (g p q : ℝ)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hp0 : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1 / 2)
    (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    let w := (q - p) / (1 - 2 * p)
    (gadcChannel g q hg0 hg1 (by linarith) (by linarith)).applyMat Y =
      ((1 - w : ℝ) : ℂ) • (gadcChannel g p hg0 hg1 hp0 (by linarith)).applyMat Y +
      (w : ℂ) • (gadcChannel g (1 - p) hg0 hg1 (by linarith) (by linarith)).applyMat Y := by
  intro w
  have h12p : (1 - 2 * p : ℝ) ≠ 0 := by linarith
  have hw_comb : (1 - w) * p + w * (1 - p) = q := by
    dsimp only [w]
    have hinv : (1 - 2 * p) * (1 - 2 * p)⁻¹ = 1 := mul_inv_cancel₀ h12p
    rw [div_eq_mul_inv]; linear_combination (q - p) * hinv
  rw [gadc_applyMat, gadc_applyMat, gadc_applyMat]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · have hA : (1 - w) * (1 - g * p) + w * (1 - g * (1 - p)) = 1 - g * q := by nlinarith
    have hB : (1 - w) * (g * (1 - p)) + w * (g * (1 - (1 - p))) = g * (1 - q) := by nlinarith
    have hAc : (1 - (w : ℂ)) * (1 - (g : ℂ) * (p : ℂ)) + (w : ℂ) * (1 - (g : ℂ) * (1 - (p : ℂ))) =
        1 - (g : ℂ) * (q : ℂ) := by exact_mod_cast hA
    have hBc : (1 - (w : ℂ)) * ((g : ℂ) * (1 - (p : ℂ))) + (w : ℂ) * ((g : ℂ) * (p : ℂ)) =
        (g : ℂ) * (1 - (q : ℂ)) := by exact_mod_cast (by linarith : (1 - w) * (g * (1 - p)) + w * (g * p) = g * (1 - q))
    linear_combination -Y 0 0 * hAc - Y 1 1 * hBc
  · ring
  · ring
  · have hA : (1 - w) * (g * p) + w * (g * (1 - p)) = g * q := by nlinarith
    have hB : (1 - w) * (1 - g * (1 - p)) + w * (1 - g * p) = 1 - g * (1 - q) := by nlinarith
    have hAc : (1 - (w : ℂ)) * ((g : ℂ) * (p : ℂ)) + (w : ℂ) * ((g : ℂ) * (1 - (p : ℂ))) =
        (g : ℂ) * (q : ℂ) := by exact_mod_cast hA
    have hBc : (1 - (w : ℂ)) * (1 - (g : ℂ) * (1 - (p : ℂ))) + (w : ℂ) * (1 - (g : ℂ) * (p : ℂ)) =
        1 - (g : ℂ) * (1 - (q : ℂ)) := by exact_mod_cast hB
    linear_combination -Y 0 0 * hAc - Y 1 1 * hBc

/-- Single-site branch difference: `(𝒜_{g,p} - 𝒜_{g,1-p})(Y) = g(1 - 2p) Tr(Y) Z`. -/
theorem gadc_diff (g p : ℝ)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    (gadcChannel g p hg0 hg1 hp0 hp1).applyMat Y -
      (gadcChannel g (1 - p) hg0 hg1 (by linarith) (by linarith)).applyMat Y =
    ((g * (1 - 2 * p) : ℝ) : ℂ) • (Y.trace • pauliZ) := by
  rw [gadc_applyMat, gadc_applyMat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliZ, Matrix.trace, Matrix.diag, Fin.sum_univ_two] <;> ring

/-- Fixed-bath composition: `𝒜_{g₁,p} ∘ 𝒜_{g₂,p} = 𝒜_{1 - (1 - g₁)(1 - g₂), p}`. -/
theorem gadc_comp_fixed_bath (g₁ g₂ p : ℝ)
    (hg10 : 0 ≤ g₁) (hg11 : g₁ ≤ 1) (hg20 : 0 ≤ g₂) (hg21 : g₂ ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    (gadcChannel g₁ p hg10 hg11 hp0 hp1).applyMat
      ((gadcChannel g₂ p hg20 hg21 hp0 hp1).applyMat Y) =
    (gadcChannel (1 - (1 - g₁) * (1 - g₂)) p
      (by nlinarith) (by nlinarith) hp0 hp1).applyMat Y := by
  rw [gadc_applyMat, gadc_applyMat, gadc_applyMat]
  have hsq : Real.sqrt (1 - g₁) * Real.sqrt (1 - g₂) = Real.sqrt ((1 - g₁) * (1 - g₂)) :=
    (Real.sqrt_mul (by linarith) (1 - g₂)).symm
  have hsqc : ((Real.sqrt (1 - g₁) : ℝ) : ℂ) * ((Real.sqrt (1 - g₂) : ℝ) : ℂ) =
      ((Real.sqrt ((1 - g₁) * (1 - g₂)) : ℝ) : ℂ) := by exact_mod_cast hsq
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · ring
  · linear_combination Y 0 1 * hsqc
  · linear_combination Y 1 0 * hsqc
  · ring

/-- Log-odds function `ℓ(t) = ln(t / (1 - t))`. -/
noncomputable def logOdds (t : ℝ) : ℝ := Real.log (t / (1 - t))

/-- Ground-state post-processing identity: `𝒜_{t,0} ∘ 𝒜_{g,q} = 𝒜_{g',p}` with
`t = g(q - p) / (p + g(q - p))`, `g' = gq / (p + g(q - p))`, and `ℓ(g') = ℓ(g) + ln(q/p)`. -/
theorem gadc_ground_postproc {g p q : ℝ}
    (hg0 : 0 < g) (hg1 : g < 1) (hp0 : 0 < p) (hpq : p < q) (hq1 : q ≤ 1)
    (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    let denom := p + g * (q - p)
    let t := g * (q - p) / denom
    let g' := g * q / denom
    0 < t ∧ t < 1 ∧ 0 < g' ∧ g' < 1 ∧
    (gadcChannel t 0 (by
        have hd : 0 < denom := by dsimp only [denom]; nlinarith
        dsimp only [t]; exact div_nonneg (by nlinarith) hd.le)
      (by
        have hd : 0 < denom := by dsimp only [denom]; nlinarith
        dsimp only [t]; rw [div_le_one hd]; dsimp only [denom]; linarith)
      le_rfl (by norm_num)).applyMat
        ((gadcChannel g q hg0.le hg1.le (by linarith) hq1).applyMat Y) =
      (gadcChannel g' p (by
        have hd : 0 < denom := by dsimp only [denom]; nlinarith
        dsimp only [g']; exact div_nonneg (by nlinarith) hd.le)
      (by
        have hd : 0 < denom := by dsimp only [denom]; nlinarith
        dsimp only [g']; rw [div_le_one hd]; dsimp only [denom]; nlinarith)
      hp0.le (by linarith)).applyMat Y ∧
    logOdds g' = logOdds g + Real.log (q / p) := by
  intro denom t g'
  have hq0 : 0 < q := by linarith
  have hqp : 0 < q - p := by linarith
  have h1g : 0 < 1 - g := by linarith
  have hd : 0 < denom := by dsimp only [denom]; nlinarith
  have ht0 : 0 < t := by dsimp only [t]; positivity
  have ht1 : t < 1 := by dsimp only [t]; rw [div_lt_one hd]; dsimp only [denom]; linarith
  have hg'0 : 0 < g' := by dsimp only [g']; positivity
  have hg'1 : g' < 1 := by dsimp only [g']; rw [div_lt_one hd]; dsimp only [denom]; nlinarith
  have h1g' : 1 - g' = (1 - t) * (1 - g) := by
    dsimp only [t, g', denom]; field_simp; ring
  have hg'p : g' * p = (1 - t) * (g * q) := by
    dsimp only [t, g', denom]; field_simp; ring
  refine ⟨ht0, ht1, hg'0, hg'1, ?_, ?_⟩
  · rw [gadc_applyMat, gadc_applyMat, gadc_applyMat]
    have hsq : Real.sqrt (1 - t) * Real.sqrt (1 - g) = Real.sqrt (1 - g') := by
      rw [← Real.sqrt_mul (by linarith), ← h1g']
    have hsqc : ((Real.sqrt (1 - t) : ℝ) : ℂ) * ((Real.sqrt (1 - g) : ℝ) : ℂ) =
        ((Real.sqrt (1 - g') : ℝ) : ℂ) := by exact_mod_cast hsq
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · have h00 : (1 - g * q) + t * (g * q) = 1 - g' * p := by linarith
      have h11 : g * (1 - q) + t * (1 - g * (1 - q)) = g' * (1 - p) := by
        dsimp only [t, g', denom]; field_simp; ring
      have h00c : (1 - (g : ℂ) * (q : ℂ)) + (t : ℂ) * ((g : ℂ) * (q : ℂ)) = 1 - (g' : ℂ) * (p : ℂ) := by
        exact_mod_cast h00
      have h11c : (g : ℂ) * (1 - (q : ℂ)) + (t : ℂ) * (1 - (g : ℂ) * (1 - (q : ℂ))) = (g' : ℂ) * (1 - (p : ℂ)) := by
        exact_mod_cast h11
      linear_combination Y 0 0 * h00c + Y 1 1 * h11c
    · linear_combination Y 0 1 * hsqc
    · linear_combination Y 1 0 * hsqc
    · have h00 : (1 - t) * (g * q) = g' * p := hg'p.symm
      have h11 : (1 - t) * (1 - g * (1 - q)) = 1 - g' * (1 - p) := by
        dsimp only [t, g', denom]; field_simp; ring
      have h00c : (1 - (t : ℂ)) * ((g : ℂ) * (q : ℂ)) = (g' : ℂ) * (p : ℂ) := by exact_mod_cast h00
      have h11c : (1 - (t : ℂ)) * (1 - (g : ℂ) * (1 - (q : ℂ))) = 1 - (g' : ℂ) * (1 - (p : ℂ)) := by
        exact_mod_cast h11
      linear_combination Y 0 0 * h00c + Y 1 1 * h11c
  · unfold logOdds
    have hratio : g' / (1 - g') = (g / (1 - g)) * (q / p) := by
      have h1g'pos : 0 < 1 - g' := by linarith
      rw [div_mul_div_comm, div_eq_div_iff h1g'pos.ne' (mul_pos h1g hp0).ne']
      have : g' * ((1 - g) * p) = (1 - g') * (g * q) := by
        dsimp only [g', denom]; field_simp; ring
      linarith
    rw [hratio, Real.log_mul (by positivity) (by positivity)]

/-- For `0 ≤ g < 1`, `𝒜_{g,p}` is injective as a linear map on `2 × 2` matrices. -/
theorem gadc_injective {g p : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Function.Injective (gadcChannel g p hg0 hg1.le hp0 hp1).applyMat := by
  intro Y₁ Y₂ h
  rw [gadc_applyMat, gadc_applyMat] at h
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h00 h01 h10 h11
  have h1g : ((1 - g : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show (1 - g : ℝ) ≠ 0 by linarith)
  have hsq : ((Real.sqrt (1 - g) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by linarith : 0 < 1 - g)).ne'
  have htr : Y₁ 0 0 + Y₁ 1 1 = Y₂ 0 0 + Y₂ 1 1 := by
    have hsum : (((1 - g * p : ℝ) : ℂ) * Y₁ 0 0 + ((g * (1 - p) : ℝ) : ℂ) * Y₁ 1 1) +
        (((g * p : ℝ) : ℂ) * Y₁ 0 0 + ((1 - g * (1 - p) : ℝ) : ℂ) * Y₁ 1 1) =
        (((1 - g * p : ℝ) : ℂ) * Y₂ 0 0 + ((g * (1 - p) : ℝ) : ℂ) * Y₂ 1 1) +
        (((g * p : ℝ) : ℂ) * Y₂ 0 0 + ((1 - g * (1 - p) : ℝ) : ℂ) * Y₂ 1 1) := by
      rw [h00, h11]
    push_cast at hsum
    linear_combination hsum
  have hd0 : Y₁ 0 0 = Y₂ 0 0 := by
    have hdiff : ((1 - g : ℝ) : ℂ) * (Y₁ 0 0 - Y₂ 0 0) = 0 := by
      push_cast at h00 ⊢
      linear_combination h00 - ((g : ℂ) * (1 - (p : ℂ))) * htr
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left h1g)
  have hd1 : Y₁ 1 1 = Y₂ 1 1 := by linear_combination htr - hd0
  ext i j
  fin_cases i <;> fin_cases j
  · exact hd0
  · exact mul_left_cancel₀ hsq h01
  · exact mul_left_cancel₀ hsq h10
  · exact hd1

/-- Unnormalized Choi matrix `J(g, p)` of `𝒜_{g, p}` (Eq. (2)). -/
noncomputable def gadcChoi (g p : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let η := 1 - g
  let a := g * (1 - p)
  let c := g * p
  let b := 1 - a
  let d := 1 - c
  !![(d : ℂ), 0, 0, (Real.sqrt η : ℂ);
     0, (c : ℂ), 0, 0;
     0, 0, (a : ℂ), 0;
     (Real.sqrt η : ℂ), 0, 0, (b : ℂ)]

/-- `gadcChoi g p` is Hermitian for `0 ≤ g ≤ 1`. -/
theorem gadcChoi_isHermitian (g p : ℝ) : (gadcChoi g p).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gadcChoi, Matrix.conjTranspose_apply]

/-- Explicit positive-definite lower bound on `gadcChoi g p`: for `0 < g < 1`, `0 < p < 1`,
`gadcChoi g p - ε I` is positive semidefinite for `ε = min (min (g*p) (g*(1-p))) (g^2*p*(1-p) / 2) > 0`. -/
theorem gadcChoi_sub_smul_posSemidef {g p : ℝ}
    (hg0 : 0 < g) (hg1 : g < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    let ε := min (min (g * p) (g * (1 - p))) (g ^ 2 * p * (1 - p) / 2)
    0 < ε ∧ (gadcChoi g p - (ε : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)).PosSemidef := by
  intro ε
  have h1g : 0 < 1 - g := by linarith
  have h1p : 0 < 1 - p := by linarith
  have hgp : 0 < g * p := mul_pos hg0 hp0
  have hg1p : 0 < g * (1 - p) := mul_pos hg0 h1p
  have hh : 0 < g ^ 2 * p * (1 - p) := by positivity
  have hε0 : 0 < ε := lt_min (lt_min hgp hg1p) (by positivity)
  have hε_gp : ε ≤ g * p := (min_le_left _ _).trans (min_le_left _ _)
  have hε_g1p : ε ≤ g * (1 - p) := (min_le_left _ _).trans (min_le_right _ _)
  have hε_h : ε ≤ g ^ 2 * p * (1 - p) / 2 := min_le_right _ _
  refine ⟨hε0, ?_⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [gadcChoi, Matrix.conjTranspose_apply]
  · intro x
    have hquad : star x ⬝ᵥ (gadcChoi g p - (ε : ℂ) • 1) *ᵥ x =
        (((1 - g * p - ε : ℝ) : ℂ) * (star (x 0) * x 0) +
         ((Real.sqrt (1 - g) : ℝ) : ℂ) * (star (x 0) * x 3 + star (x 3) * x 0) +
         ((1 - g * (1 - p) - ε : ℝ) : ℂ) * (star (x 3) * x 3)) +
        ((g * p - ε : ℝ) : ℂ) * (star (x 1) * x 1) +
        ((g * (1 - p) - ε : ℝ) : ℂ) * (star (x 2) * x 2) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, gadcChoi, Matrix.one_apply]
      ring
    rw [hquad]
    have hd_pos : 0 < 1 - g * p - ε := by nlinarith
    have hb_pos : 0 < 1 - g * (1 - p) - ε := by nlinarith
    have hdet : 0 ≤ (1 - g * p - ε) * (1 - g * (1 - p) - ε) - (1 - g) := by
      have hbase : (1 - g * p) * (1 - g * (1 - p)) - (1 - g) = g ^ 2 * p * (1 - p) := by ring
      have hsum_le : (1 - g * p) + (1 - g * (1 - p)) ≤ 2 := by nlinarith
      nlinarith
    have hcorner_nn : 0 ≤ ((1 - g * p - ε : ℝ) : ℂ) * (star (x 0) * x 0) +
        ((Real.sqrt (1 - g) : ℝ) : ℂ) * (star (x 0) * x 3 + star (x 3) * x 0) +
        ((1 - g * (1 - p) - ε : ℝ) : ℂ) * (star (x 3) * x 3) := by
      -- Complete the square in `x 0, x 3` using `a = 1 - gp - ε > 0`
      set A := 1 - g * p - ε
      set B := 1 - g * (1 - p) - ε
      set s := Real.sqrt (1 - g)
      have hident : (A : ℂ) * (star (x 0) * x 0) + (s : ℂ) * (star (x 0) * x 3 + star (x 3) * x 0) +
          (B : ℂ) * (star (x 3) * x 3) =
          (A : ℂ) * (star (x 0 + ((s / A : ℝ) : ℂ) * x 3) * (x 0 + ((s / A : ℝ) : ℂ) * x 3)) +
          (((A * B - (1 - g)) / A : ℝ) : ℂ) * (star (x 3) * x 3) := by
        have hsq : (s : ℂ) * (s : ℂ) = ((1 - g : ℝ) : ℂ) := ofReal_sqrt_mul_self h1g.le
        have hAc : (A : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
        simp only [map_add, map_mul, Complex.star_def, Complex.conj_ofReal]
        push_cast at hsq ⊢
        field_simp [hAc]
        linear_combination -((starRingEnd ℂ) (x 3)) * x 3 * hsq
      rw [hident]
      have h1 := mul_nonneg (Complex.zero_le_real.mpr hd_pos.le)
        (star_mul_self_nonneg (x 0 + ((s / A : ℝ) : ℂ) * x 3))
      have h2 := mul_nonneg (Complex.zero_le_real.mpr (div_nonneg hdet hd_pos.le))
        (star_mul_self_nonneg (x 3))
      exact add_nonneg h1 h2
    have h1_nn : (0 : ℂ) ≤ ((g * p - ε : ℝ) : ℂ) * (star (x 1) * x 1) :=
      mul_nonneg (Complex.zero_le_real.mpr (by linarith)) (star_mul_self_nonneg (x 1))
    have h2_nn : (0 : ℂ) ≤ ((g * (1 - p) - ε : ℝ) : ℂ) * (star (x 2) * x 2) :=
      mul_nonneg (Complex.zero_le_real.mpr (by linarith)) (star_mul_self_nonneg (x 2))
    exact add_nonneg (add_nonneg hcorner_nn h1_nn) h2_nn

/-- Rescaled parameter `K(g, p) = (1 - 2g) / (g^2 p (1 - p))`. -/
noncomputable def Kparam (g p : ℝ) : ℝ := (1 - 2 * g) / (g ^ 2 * (p * (1 - p)))

/-- Inverse map `g_K(p) = 1 / (1 + √(1 + K p (1 - p)))`. -/
noncomputable def gOfK (K p : ℝ) : ℝ := 1 / (1 + Real.sqrt (1 + K * (p * (1 - p))))

theorem gOfK_pos {K p : ℝ} (hK : 0 ≤ K) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 < gOfK K p := by
  unfold gOfK
  have : 0 ≤ Real.sqrt (1 + K * (p * (1 - p))) := Real.sqrt_nonneg _
  positivity

theorem gOfK_lt_half {K p : ℝ} (hK : 0 < K) (hp0 : 0 < p) (hp1 : p < 1) : gOfK K p < 1 / 2 := by
  unfold gOfK
  have hP : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  have h1 : 1 < Real.sqrt (1 + K * (p * (1 - p))) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
  linarith

theorem Kparam_gOfK {K p : ℝ} (hK : 0 < K) (hp0 : 0 < p) (hp1 : p < 1) :
    Kparam (gOfK K p) p = K := by
  have hP : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  set P := p * (1 - p)
  set R := Real.sqrt (1 + K * P)
  have hRsq : R ^ 2 = 1 + K * P := Real.sq_sqrt (by positivity)
  have hR1 : 1 < R := by rw [Real.lt_sqrt (by norm_num)]; nlinarith
  have hRpos : 0 < 1 + R := by linarith
  unfold Kparam gOfK
  change (1 - 2 * (1 / (1 + R))) / ((1 / (1 + R)) ^ 2 * P) = K
  field_simp [hRpos.ne', hP.ne']
  nlinarith

theorem gOfK_Kparam {g p : ℝ} (hg0 : 0 < g) (hg1 : g < 1 / 2) (hp0 : 0 < p) (hp1 : p < 1) :
    gOfK (Kparam g p) p = g := by
  have hP : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  have h1 : 1 + Kparam g p * (p * (1 - p)) = ((1 - g) / g) ^ 2 := by
    unfold Kparam; field_simp [hg0.ne', hP.ne']; ring
  unfold gOfK
  rw [h1, Real.sqrt_sq (div_nonneg (by linarith) hg0.le)]
  field_simp [hg0.ne']
  ring

theorem gOfK_strictAnti_K {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {K₁ K₂ : ℝ}
    (hK1 : 0 ≤ K₁) (hlt : K₁ < K₂) : gOfK K₂ p < gOfK K₁ p := by
  have hP : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  unfold gOfK
  have hsq : Real.sqrt (1 + K₁ * (p * (1 - p))) < Real.sqrt (1 + K₂ * (p * (1 - p))) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  exact one_div_lt_one_div_of_lt (by linarith [Real.sqrt_nonneg (1 + K₁ * (p * (1 - p)))]) (by linarith)

theorem gOfK_strictAnti_p {K : ℝ} (hK : 0 < K) {p₁ p₂ : ℝ}
    (hp1 : 0 < p₁) (hlt : p₁ < p₂) (hp2 : p₂ ≤ 1 / 2) : gOfK K p₂ < gOfK K p₁ := by
  have hP1 : 0 < p₁ * (1 - p₁) := mul_pos hp1 (by linarith)
  have hP : p₁ * (1 - p₁) < p₂ * (1 - p₂) := by nlinarith
  unfold gOfK
  have hsq : Real.sqrt (1 + K * (p₁ * (1 - p₁))) < Real.sqrt (1 + K * (p₂ * (1 - p₂))) :=
    Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  exact one_div_lt_one_div_of_lt (by linarith [Real.sqrt_nonneg (1 + K * (p₁ * (1 - p₁)))]) (by linarith)

/-- At fixed `K > 0`, `c(p) = g_K(p) * p` increases strictly with `p ∈ (0, 1/2]`. -/
theorem gOfK_mul_p_strictMono {K : ℝ} (hK : 0 < K) {p₁ p₂ : ℝ}
    (hp1 : 0 < p₁) (hlt : p₁ < p₂) (hp2 : p₂ ≤ 1 / 2) :
    gOfK K p₁ * p₁ < gOfK K p₂ * p₂ := by
  have hp2_pos : 0 < p₂ := by linarith
  have hP1 : 0 < p₁ * (1 - p₁) := mul_pos hp1 (by linarith)
  have hP2 : 0 < p₂ * (1 - p₂) := mul_pos hp2_pos (by linarith)
  unfold gOfK
  set R₁ := Real.sqrt (1 + K * (p₁ * (1 - p₁)))
  set R₂ := Real.sqrt (1 + K * (p₂ * (1 - p₂)))
  have hR1 : 0 < R₁ := Real.sqrt_pos.mpr (by nlinarith)
  have hR2 : 0 < R₂ := Real.sqrt_pos.mpr (by nlinarith)
  have hR1sq : R₁ ^ 2 = 1 + K * (p₁ * (1 - p₁)) := Real.sq_sqrt (by nlinarith)
  have hR2sq : R₂ ^ 2 = 1 + K * (p₂ * (1 - p₂)) := Real.sq_sqrt (by nlinarith)
  rw [one_div_mul_eq_div, one_div_mul_eq_div, div_lt_div_iff₀ (by linarith) (by linarith)]
  have hsq_lt : (p₁ * R₂) ^ 2 < (p₂ * R₁) ^ 2 := by
    rw [mul_pow, mul_pow, hR1sq, hR2sq]
    have hdiff : p₂ ^ 2 * (1 + K * (p₁ * (1 - p₁))) - p₁ ^ 2 * (1 + K * (p₂ * (1 - p₂))) =
        (p₂ - p₁) * (p₂ + p₁ + K * p₁ * p₂) := by ring
    have hpos : 0 < (p₂ - p₁) * (p₂ + p₁ + K * p₁ * p₂) :=
      mul_pos (by linarith) (by positivity)
    linarith
  have hprod_lt : p₁ * R₂ < p₂ * R₁ := by nlinarith [mul_pos hp1 hR2, mul_pos hp2_pos hR1]
  linarith

end InfoTheory.PaperProofs.ThermalDampingSeparationSupport.GadcChannel
