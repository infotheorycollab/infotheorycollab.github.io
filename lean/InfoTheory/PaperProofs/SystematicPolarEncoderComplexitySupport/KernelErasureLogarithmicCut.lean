import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelErasureDepthChoices
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelErasureTwoStage
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelPruningMixedCount

/-! Converting endpoint polarization to an actual mixed-prefix cutoff. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

universe u

/-- The original threshold-selected word set for a linear erasure kernel. -/
def kernelErasureInformation {F : Type*} [Field F] {l m : ℕ}
    (G : Matrix (Fin l) (Fin l) F) (z f : ℝ) (w : KernelWord l m) : Prop :=
  kernelScalarPath (fun i x => kernelSyntheticErasure G x i) z w < Real.exp (-f * Real.log 2)

private theorem kernelMixedPrefix_imp_middle {F : Type*} [Field F] {l s t : ℕ}
    (G : Matrix (Fin l) (Fin l) F) (hG : IsUnit G.det)
    (hNo : ¬ ∃ σ : Equiv.Perm (Fin l), ∀ i j, j < i → G i (σ j) = 0)
    (hl : 2 ≤ l) {z f M : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (hf : 1 ≤ f)
    (hM : (t : ℝ) * Real.logb 2 (l : ℝ) + f ≤ M) (u : KernelWord l s)
    (hu : kernelMixedPrefix (kernelErasureInformation G z f) (Nat.le_add_right s t) u) :
    let x := kernelScalarPath (fun i y => kernelSyntheticErasure G y i) z u
    Real.exp (-M * Real.log 2) ≤ x ∧ Real.exp (-M * Real.log 2) ≤ 1 - x := by
  let T (i : Fin l) (x : ℝ) := kernelSyntheticErasure G x i
  let T' (i : Fin l) (x : ℝ) := 1 - T i (1 - x)
  let x := kernelScalarPath T z u
  let τ := Real.exp (-f * Real.log 2)
  let δ := Real.exp (-M * Real.log 2)
  have hL : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  obtain ⟨_, _, hDrift⟩ := kernelErasurePolarizing_branch_drift G hG hNo
  have hT (i : Fin l) (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) : T i y ∈ Set.Icc (0 : ℝ) 1 :=
    kernelSyntheticErasure_unit G hy i
  have hT' (i : Fin l) (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) : T' i y ∈ Set.Icc (0 : ℝ) 1 := by
    have h := hT i (1-y) ⟨sub_nonneg.mpr hy.2, sub_le_self _ hy.1⟩
    exact ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := kernelScalarPath_list_unit T hT hz (List.ofFn u)
  have hx' : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
  have hLog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hTarget : (l : ℝ) ^ t * δ ≤ τ := by
    dsimp [δ, τ]
    rw [← Real.exp_log hL, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right hM hLog₂.le
    rw [Real.logb, add_mul, mul_assoc, div_mul_cancel₀ _ hLog₂.ne'] at hh
    linarith only [hh]
  have hHalf : τ ≤ 1 / 2 := by
    calc
      _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by
        linarith only [mul_le_mul_of_nonneg_right hf hLog₂.le])
      _ = _ := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  obtain ⟨⟨v, hv⟩, ⟨w, hw⟩⟩ := (kernelMixedPrefix_iff_suffix (kernelErasureInformation G z f) u).mp hu
  constructor
  · by_contra! hSmall
    apply hw
    have hUpper := kernelScalarPath_linear_growth T hL.le hx hT (fun i y hy => ((hDrift y hy).2.2 i).1) w
    have h : kernelScalarPath T x w < τ := hUpper.trans_lt
      ((mul_lt_mul_of_pos_left hSmall (pow_pos hL _)).trans_le hTarget)
    simpa [kernelErasureInformation, kernelScalarPath_join, T, x, τ] using h
  · by_contra! hSmall
    have hLinear (i : Fin l) (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) : T' i y ≤ (l : ℝ) * y := by
      have hy' : 1 - y ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hy.2, sub_le_self _ hy.1⟩
      simpa [T', T] using ((hDrift (1 - y) hy').2.2 i).2
    have hUpper := kernelScalarPath_linear_growth T' hL.le hx' hT' hLinear v
    have h : kernelScalarPath T' (1 - x) v < τ := hUpper.trans_lt
      ((mul_lt_mul_of_pos_left hSmall (pow_pos hL _)).trans_le hTarget)
    rw [show kernelScalarPath T' (1 - x) v = 1 - kernelScalarPath T x v from kernelScalarPath_complement T x v] at h
    have hv' : kernelScalarPath T x v < τ := by
      simpa [kernelErasureInformation, kernelScalarPath_join, T, x, τ] using hv
    linarith only [h, hv', hHalf]

/-- A logarithmic cut of the actual erasure-kernel tree leaves mixed mass
    at most 1/(2m²) whenever the cut lies inside the tree. -/
theorem kernelErasure_mixed_at_logarithmic_depth {l : ℕ} (hl : 2 ≤ l) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type u} [Field F] (G : Matrix (Fin l) (Fin l) F), IsUnit G.det →
      (¬ ∃ σ : Equiv.Perm (Fin l), ∀ i j, j < i → G i (σ j) = 0) →
      ∀ {m : ℕ} {z f : ℝ}, 2 ≤ m → z ∈ Set.Icc (0 : ℝ) 1 → 1 ≤ f →
      ∃ s : ℕ, (s : ℝ) ≤ C * Real.logb 2 ((m : ℝ) * Real.logb 2 (l : ℝ) + f + 2) ∧
        (s < m → (kernelMixedCount (kernelErasureInformation G z f : KernelWord l m → Prop) s : ℝ) /
          (l : ℝ) ^ s ≤ 1 / (2 * (m : ℝ) ^ 2)) := by
  classical
  obtain ⟨C, hC, hDepth⟩ := kernelErasureDepths_log_bound hl
  refine ⟨C, hC, ?_⟩
  intro F _ G hG hNo m z f hm hz hf
  let M := (m : ℝ) * Real.logb 2 (l : ℝ) + f + 2
  let n := kernelErasureSuffixDepth l M
  let k := kernelErasureEntranceDepth l m n
  let s := k + n
  let δ := kernelErasureEntranceThreshold l n
  let ρ := kernelContractionFactor l
  let T (i : Fin l) (x : ℝ) := kernelSyntheticErasure G x i
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hL₂ : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hLogL : 1 ≤ Real.logb 2 (l : ℝ) := by
    simpa only [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using
      Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < 2) hL₂
  have hM : (m : ℝ) + 2 ≤ M := by
    dsimp [M]
    nlinarith only [hf, mul_nonneg (by positivity : (0 : ℝ) ≤ m) (sub_nonneg.mpr hLogL)]
  refine ⟨s, hDepth hmR hM, ?_⟩
  intro hsm
  let t := m - s
  have hst : s + t = m := by dsimp [t]; omega
  have htR : (t : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m s
  have hTarget : (t : ℝ) * Real.logb 2 (l : ℝ) + f ≤ M := by
    dsimp [M]
    linarith only [mul_le_mul_of_nonneg_right htR (zero_le_one.trans hLogL)]
  obtain ⟨hδ, hδ₁, hStart⟩ := kernelErasureEntranceThreshold_bounds hl n
  obtain ⟨hEntrance, hSuffix, hSuccess⟩ := kernelErasureDepths_probability_bounds hl hmR hM k le_rfl
  have hTwo := kernelErasure_twoStage_fraction (s := k) (n := n) hl G hG hNo hz
    (by linarith only [hmR, hM] : 0 < M) hδ hδ₁ (kernelContractionFactor_unit hl).1.le
    (kernelErasurePotential_mean_bound hl G hG hNo) hStart hSuccess
  let p : KernelWord l (s + t) → Prop := kernelErasureInformation G z f
  have hMixed := kernelWordFraction_mono (p := kernelMixedPrefix p (Nat.le_add_right s t))
    (fun u hu => kernelMixedPrefix_imp_middle G hG hNo hl hz hf hTarget u hu)
  have hResult : kernelWordFraction (kernelMixedPrefix p (Nat.le_add_right s t)) ≤ 1 / (2 * (m : ℝ) ^ 2) := by
    apply hMixed.trans (hTwo.trans ((add_le_add hEntrance hSuffix).trans_eq ?_))
    ring
  have hCount : (kernelMixedCount p s : ℝ) / (l : ℝ) ^ s ≤ 1 / (2 * (m : ℝ) ^ 2) := by
    rw [kernelMixedCount_eq_filter p (Nat.le_add_right s t)]
    exact hResult
  have hTransport {m' : ℕ} (hm' : s + t = m') :
      (kernelMixedCount (kernelErasureInformation G z f : KernelWord l m' → Prop) s : ℝ) /
        (l : ℝ) ^ s ≤ 1 / (2 * (m : ℝ) ^ 2) := by
    subst m'
    exact hCount
  exact hTransport hst

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
