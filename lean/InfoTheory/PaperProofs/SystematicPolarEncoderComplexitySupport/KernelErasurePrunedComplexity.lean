import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelErasureLogarithmicCut
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelMixedDensityBounds

/-! The exact logarithmic erasure cutoff and its consequence for the parity circuit. -/

open Matrix

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

universe u

/-- On the actual erasure threshold code, upward closure permits the
    Bruhat-systematic parity map to use the stated logarithmic gate budget. -/
theorem kernelErasure_prunedComplexity {l : ℕ} (hl : 2 ≤ l) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type u} [Field F] (G : Matrix (Fin l) (Fin l) F), IsUnit G.det →
      (¬ ∃ σ : Equiv.Perm (Fin l), ∀ i j, j < i → G i (σ j) = 0) →
      ∀ {m : ℕ} {z f : ℝ}, 2 ≤ m → z ∈ Set.Icc (0 : ℝ) 1 → 1 ≤ f →
      let p : KernelWord l m → Prop := kernelErasureInformation G z f
      letI : DecidablePred p := Classical.decPred p
      let X := Real.logb 2 (m : ℝ) + Real.logb 2 f
      (∃ s : ℕ, (s : ℝ) ≤ C * X ∧
        (s < m → kernelMixedDensity p s ≤ 1 / (2 * (m : ℝ) ^ 2))) ∧
      ((∀ x y : KernelWord l m, x ≤ y → p x → p y) →
        ∃ θ : Equiv.Perm (Fin l),
          let σ := kernelWordPerm (m := m) θ
          let q (i : KernelWord l m) := p (σ.symm i)
          letI : DecidablePred q := Classical.decPred q
          let code := selectedKernelCode (kernelTensor m G.transpose) p
          ∃ hRead : Function.Bijective ((coordinateRead q).comp code.subtype),
            (fieldLinearGateComplexity (fun (x : {i // q i} → F) (j : {i // ¬q i}) =>
              coordinateSystematicProjection code q hRead (fun i => if h : q i then x ⟨i, h⟩ else 0) j.val) : ℝ) ≤
              C * (l : ℝ) ^ m * X) := by
  classical
  obtain ⟨D, hD, hLogCut⟩ := kernelErasure_mixed_at_logarithmic_depth.{u} hl
  let L : ℝ := l
  let B := Real.logb 2 L + 2
  let A := D * (Real.logb 2 B + 1)
  let C := (L - 1) * (A + 1)
  have hL₂ : 2 ≤ L := by dsimp only [L]; exact_mod_cast hl
  have hL₀ : 0 < L := by linarith only [hL₂]
  have hLogL : 1 ≤ Real.logb 2 L := by
    simpa only [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using
      Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < 2) hL₂
  have hB : 1 ≤ B := by dsimp [B]; linarith only [hLogL]
  have hLogB : 0 ≤ Real.logb 2 B := Real.logb_nonneg (by norm_num) hB
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 0 < C := by dsimp [C]; exact mul_pos (by linarith only [hL₂]) (by positivity)
  refine ⟨C, hC, ?_⟩
  intro F _ G hG hNo m z f hm hz hf
  dsimp only
  let M := (m : ℝ) * Real.logb 2 L + f + 2
  let X := Real.logb 2 (m : ℝ) + Real.logb 2 f
  let p : KernelWord l m → Prop := kernelErasureInformation G z f
  obtain ⟨s, hs, hsCut⟩ := hLogCut G hG hNo hm hz hf
  have hm₂ : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0 : ℝ) < m := by linarith only [hm₂]
  have hf₀ : 0 < f := zero_lt_one.trans_le hf
  have hX : 1 ≤ X := by
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < 2) hm₂
    rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h
    exact h.trans (le_add_of_nonneg_right (Real.logb_nonneg (by norm_num) hf))
  have hM₀ : 0 < M := by
    dsimp [M]
    linarith only [mul_nonneg hm₀.le (zero_le_one.trans hLogL), hf]
  have hM : M ≤ B * ((m : ℝ) * f) := by
    have h₁ := mul_nonneg (mul_nonneg hm₀.le (sub_nonneg.mpr hf)) (zero_le_one.trans hLogL)
    have h₂ := mul_nonneg (show 0 ≤ (m : ℝ) - 1 by linarith only [hm₂]) hf₀.le
    have h₃ := mul_nonneg (show 0 ≤ (m : ℝ) - 2 by linarith only [hm₂]) hf₀.le
    dsimp [M, B]
    nlinarith only [h₁, h₂, h₃, hf]
  have hLog : Real.logb 2 M ≤ (Real.logb 2 B + 1) * X := by
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) hM₀ hM
    rw [Real.logb_mul (zero_lt_one.trans_le hB).ne' (mul_ne_zero hm₀.ne' hf₀.ne'),
      Real.logb_mul hm₀.ne' hf₀.ne'] at h
    change _ ≤ Real.logb 2 B + X at h
    nlinarith only [h, mul_nonneg hLogB (sub_nonneg.mpr hX)]
  have hCutLen : (s : ℝ) ≤ A * X := by
    have h := mul_le_mul_of_nonneg_left hLog hD.le
    change (s : ℝ) ≤ D * Real.logb 2 M at hs
    convert hs.trans h using 1
    dsimp only [A]
    ring
  have hAtoC : A ≤ C := by
    dsimp only [C]
    nlinarith only [hL₂, hA, mul_nonneg (show 0 ≤ L - 2 by linarith only [hL₂]) hA]
  refine ⟨⟨s, hCutLen.trans (mul_le_mul_of_nonneg_right hAtoC (zero_le_one.trans hX)), hsCut⟩, ?_⟩
  intro hp
  have hTranspose : IsUnit G.transpose.det := by rwa [Matrix.det_transpose]
  obtain ⟨θ, _, _, _, _, _, _, _, _, hPruned⟩ := kernelBruhat_prunedSystematic hl G.transpose hTranspose
  obtain ⟨_, hRead, _, _, hCircuit, hCount, hBudget⟩ := hPruned m p hp
  refine ⟨θ, hRead, ?_⟩
  have hActual := fieldLinearGateComplexity_le hCircuit
  have hReal := Nat.cast_le (α := ℝ).mpr hActual
  rw [hCount] at hReal
  apply (hReal.trans hBudget).trans
  have hϕ := kernelMixedFunctional_le_cut (show 0 < l by omega) hm p hsCut
  have hCost := mul_le_mul_of_nonneg_left hϕ (show 0 ≤ L - 1 by linarith only [hL₂])
  apply hCost.trans
  have hSx : (s : ℝ) + 1 ≤ (A + 1) * X := by linarith only [hCutLen, hX]
  have hTotal := mul_le_mul_of_nonneg_left hSx
    (mul_nonneg (show 0 ≤ L - 1 by linarith only [hL₂]) (pow_nonneg hL₀.le m))
  dsimp only [C]
  convert hTotal using 1 <;> ring

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
