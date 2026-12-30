import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelErasureEndpointSuffix
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelErasureBranchDrift
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.EntropyContraction
import Mathlib.Data.Nat.Choose.Bounds

/-! The uniform endpoint entrance followed by a quadratic amplification stage. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

theorem sqrtEntropyPotential_lower_of_middle {δ x : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1 / 4)
    (hx : δ < x ∧ δ < 1 - x) : Real.sqrt δ / 2 ≤ sqrtEntropyPotential x := by
  have he₀ := mul_nonneg (hδ.trans hx.1.le) (hδ.trans hx.2.le)
  have he₁ := mul_nonneg (sub_nonneg.mpr hx.1.le) (sub_nonneg.mpr hx.2.le)
  have he₂ := mul_nonneg hδ (show 0 ≤ 3 / 4 - δ by linarith only [hδ₁])
  unfold sqrtEntropyPotential
  apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [div_pow, Real.sq_sqrt hδ, Real.sq_sqrt he₀]
  nlinarith only [he₁, he₂]

theorem sqrtEntropyPotential_max_half (x : ℝ) : sqrtEntropyPotential x ≤ 1 / 2 := by
  unfold sqrtEntropyPotential
  exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by nlinarith [sq_nonneg (x - 1 / 2)]⟩

/-- The two-stage estimate given sufficient entrance and suffix depths.
    Paths starting from either endpoint are included. -/
theorem kernelErasure_twoStage_fraction {F : Type*} [Field F] {l s n : ℕ} (hl : 2 ≤ l)
    (G : Matrix (Fin l) (Fin l) F) (hG : IsUnit G.det)
    (hNo : ¬ ∃ σ : Equiv.Perm (Fin l), ∀ i j, j < i → G i (σ j) = 0)
    {z M δ ρ : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (hM : 0 < M) (hδ : 0 < δ) (hδ₁ : δ ≤ 1 / 4)
    (hρ : 0 ≤ ρ)
    (hStep : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (∑ i, sqrtEntropyPotential (kernelSyntheticErasure G x i)) ≤ (l : ℝ) * ρ * sqrtEntropyPotential x)
    (hStart : (l : ℝ) ^ n * ((l : ℝ) ^ 2 * δ) ≤ 1 / 2)
    (hSuccess : Real.logb 2 M ≤ (n : ℝ) / (2 * l)) :
    kernelWordFraction (fun w : Fin (s + n) → Fin l =>
      Real.exp (-M * Real.log 2) ≤ kernelScalarPath (fun i x => kernelSyntheticErasure G x i) z w ∧
      Real.exp (-M * Real.log 2) ≤ 1 - kernelScalarPath (fun i x => kernelSyntheticErasure G x i) z w) ≤
      ρ ^ s / Real.sqrt δ + Real.exp (-(n : ℝ) / (8 * l)) := by
  let T (i : Fin l) (x : ℝ) := kernelSyntheticErasure G x i
  let T' (i : Fin l) (x : ℝ) := 1 - T i (1 - x)
  let A : ℝ := (l : ℝ) ^ 2
  let τ := Real.exp (-M * Real.log 2)
  let middle (u : Fin s → Fin l) := δ < kernelScalarPath T z u ∧ δ < 1 - kernelScalarPath T z u
  let failure (w : Fin (s + n) → Fin l) := τ ≤ kernelScalarPath T z w ∧ τ ≤ 1 - kernelScalarPath T z w
  have hl₀ : 0 < l := by omega
  have hL : (0 : ℝ) < l := by exact_mod_cast hl₀
  have hL₂ : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hA : 1 ≤ A := by dsimp [A]; nlinarith only [hL₂, sq_nonneg ((l : ℝ) - 2)]
  have hT (i : Fin l) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : T i x ∈ Set.Icc (0 : ℝ) 1 :=
    kernelSyntheticErasure_unit G hx i
  have hT' (i : Fin l) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : T' i x ∈ Set.Icc (0 : ℝ) 1 := by
    have h := hT i (1 - x) ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
    exact ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩
  obtain ⟨iGood, iBad, hDrift⟩ := kernelErasurePolarizing_branch_drift G hG hNo
  have hMiddle : kernelWordFraction middle ≤ ρ ^ s / Real.sqrt δ := by
    have hMarkov := kernelWordFraction_markov hl₀ middle (fun u => sqrtEntropyPotential (kernelScalarPath T z u))
      (show 0 < Real.sqrt δ / 2 by positivity) (fun _ => Real.sqrt_nonneg _)
      (fun u hu => sqrtEntropyPotential_lower_of_middle hδ.le hδ₁ hu)
    have hMean := kernelScalarPath_mean_le (n := s) hl₀ T sqrtEntropyPotential hρ hT hStep hz
    have hNorm : (∑ u : Fin s → Fin l, sqrtEntropyPotential (kernelScalarPath T z u)) / (l : ℝ) ^ s ≤
        ρ ^ s * (1 / 2) := by
      apply (div_le_iff₀ (pow_pos hL _)).mpr
      have h := hMean.trans (mul_le_mul_of_nonneg_left (sqrtEntropyPotential_max_half z) (by positivity))
      convert h using 1 <;> ring
    apply hMarkov.trans ((div_le_div_of_nonneg_right hNorm (by positivity)).trans_eq ?_)
    field_simp
  have hCountBound (b : Fin l) :
      kernelWordFraction (fun w : Fin n → Fin l => 2 * l * kernelBranchCount b w ≤ n) ≤
        Real.exp (-(n : ℝ) / (8 * l)) := by
    let cutoff (w : Fin n → Fin l) := 2 * l * kernelBranchCount b w ≤ n
    let decision : DecidablePred cutoff := fun w =>
      inferInstanceAs (Decidable (2 * l * kernelBranchCount b w ≤ n))
    have he : @Finset.filter _ cutoff (Classical.decPred cutoff) Finset.univ =
        @Finset.filter _ cutoff decision Finset.univ := by
      ext w
      simp only [Finset.mem_filter]
    change ((@Finset.filter _ cutoff (Classical.decPred cutoff) Finset.univ).card : ℝ) / (l : ℝ) ^ n ≤ _
    rw [he]
    exact kernelBranchCount_small_fraction b n
  apply kernelWordFraction_twoStage hl₀ middle failure (Real.exp_nonneg _) hMiddle
  intro u hu
  let x := kernelScalarPath T z u
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := kernelScalarPath_list_unit T hT hz (List.ofFn u)
  by_cases hGood : x ≤ δ
  · apply (kernelWordFraction_mono (q := fun w : Fin n → Fin l => 2 * l * kernelBranchCount iGood w ≤ n) ?_).trans
      (hCountBound iGood)
    intro v hv
    have hσ : τ ≤ kernelScalarPath T x v := by simpa [failure, kernelScalarPath_join, x] using hv.1
    apply kernelScalarPath_endpoint_suffix T iGood hA hM hx ?_ hT ?_
      (fun i y hy => ((hDrift y hy).2.2 i).1) hSuccess v hσ
    · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGood (zero_le_one.trans hA)) (by positivity)).trans hStart
    · intro y hy
      have h := mul_le_mul_of_nonneg_left (hDrift y hy).1 (zero_le_one.trans hA)
      have he := mul_nonneg (sub_nonneg.mpr hA) (mul_nonneg (zero_le_one.trans hA) (sq_nonneg y))
      nlinarith only [h, he]
  · have hBad : 1 - x ≤ δ := by
      by_contra! h
      exact hu ⟨lt_of_not_ge hGood, h⟩
    apply (kernelWordFraction_mono (q := fun w : Fin n → Fin l => 2 * l * kernelBranchCount iBad w ≤ n) ?_).trans
      (hCountBound iBad)
    intro v hv
    have hσ : τ ≤ kernelScalarPath T' (1 - x) v := by
      rw [show kernelScalarPath T' (1 - x) v = 1 - kernelScalarPath T x v from kernelScalarPath_complement T x v]
      simpa [failure, kernelScalarPath_join, x] using hv.2
    have hx' : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
    apply kernelScalarPath_endpoint_suffix T' iBad hA hM hx' ?_ hT' ?_ ?_ hSuccess v hσ
    · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBad (zero_le_one.trans hA)) (by positivity)).trans hStart
    · intro y hy
      have hy' : 1 - y ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hy.2, sub_le_self _ hy.1⟩
      have h := (hDrift (1 - y) hy').2.1
      change T' iBad y ≤ _ at h
      rw [sub_sub_cancel] at h
      have hChoose : (l.choose 2 : ℝ) ≤ A := by
        dsimp only [A]
        exact_mod_cast Nat.choose_le_pow l 2
      have h' := h.trans (mul_le_mul_of_nonneg_right hChoose (sq_nonneg y))
      have h'' := mul_le_mul_of_nonneg_left h' (zero_le_one.trans hA)
      nlinarith only [h'']
    · intro i y hy
      have hy' : 1 - y ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hy.2, sub_le_self _ hy.1⟩
      simpa [T', T] using ((hDrift (1 - y) hy').2.2 i).2

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
