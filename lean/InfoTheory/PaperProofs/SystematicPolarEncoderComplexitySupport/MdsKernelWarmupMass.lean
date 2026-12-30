import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelErasureTwoStage
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MdsKernelEndpointMass

/-! The constant-depth MDS warmup supplies the two exact capacity weights. -/

open Filter
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- For every fixed endpoint accuracy, a finite warmup attains both
    capacity-weighted endpoint masses. -/
theorem mdsKernel_warmup_masses {l : ℕ} (hl : 2 ≤ l) {z δ η : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 < δ) (hδ₁ : δ ≤ 1 / 4) (hη : 0 < η) :
    ∃ s : ℕ,
      1 - z - δ - η ≤ kernelWordFraction (fun u : Fin s → Fin l => mdsErasurePath z u ≤ δ) ∧
      z - δ - η ≤ kernelWordFraction (fun u : Fin s → Fin l => 1 - mdsErasurePath z u ≤ δ) := by
  let T (i : Fin l) (x : ℝ) := mdsErasureStep x i
  let ρ := kernelContractionFactor l
  have hρ := kernelContractionFactor_unit hl
  have hl₀ : 0 < l := by omega
  have hL : (0 : ℝ) < l := by exact_mod_cast hl₀
  have hsqrt : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hT (i : Fin l) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : T i x ∈ Set.Icc (0 : ℝ) 1 :=
    mdsErasureStep_unit x hx i
  have hStep : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (∑ i, sqrtEntropyPotential (T i x)) ≤ l * ρ * sqrtEntropyPotential x :=
    mdsKernelPotential_mean_bound hl
  obtain ⟨s, hs⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2).eventually
    (gt_mem_nhds (mul_pos hη hsqrt))).exists
  let f (u : Fin s → Fin l) := mdsErasurePath z u
  let middle (u : Fin s → Fin l) := δ < f u ∧ δ < 1 - f u
  have hRange (u : Fin s → Fin l) : f u ∈ Set.Icc (0 : ℝ) 1 :=
    kernelScalarPath_list_unit T hT hz (List.ofFn u)
  have hMean : (∑ u, f u) = (l : ℝ) ^ s * z :=
    kernelScalarPath_mean_eq (n := s) T id hT (fun x _ => mdsErasureStep_sum l x) hz
  have hMean' : (∑ u : Fin s → Fin l, (1 - f u)) = (l : ℝ) ^ s * (1 - z) := by
    rw [Finset.sum_sub_distrib, hMean]
    simp [nsmul_eq_mul]
    ring
  have hMiddle : kernelWordFraction middle ≤ η := by
    have hMarkov := kernelWordFraction_markov hl₀ middle (fun u => sqrtEntropyPotential (f u))
      (show 0 < Real.sqrt δ / 2 by positivity) (fun _ => Real.sqrt_nonneg _)
      (fun u hu => sqrtEntropyPotential_lower_of_middle hδ.le hδ₁ hu)
    have hMeanG := kernelScalarPath_mean_le (n := s) hl₀ T sqrtEntropyPotential hρ.1.le hT hStep hz
    have hBound : (∑ u : Fin s → Fin l, sqrtEntropyPotential (f u)) / (l : ℝ) ^ s ≤
        ρ ^ s * (1 / 2) := by
      apply (div_le_iff₀ (pow_pos hL _)).mpr
      have hNonneg : 0 ≤ (l : ℝ) ^ s * ρ ^ s := mul_nonneg (pow_nonneg hL.le _) (pow_nonneg hρ.1.le _)
      calc
        _ ≤ (l : ℝ) ^ s * ρ ^ s * (1 / 2) :=
          hMeanG.trans (mul_le_mul_of_nonneg_left (sqrtEntropyPotential_max_half z) hNonneg)
        _ = _ := by ring
    apply (hMarkov.trans (div_le_div_of_nonneg_right hBound (by positivity))).trans
    rw [div_le_iff₀ (by positivity : 0 < Real.sqrt δ / 2)]
    linarith only [hs]
  refine ⟨s, kernelWordFraction_lower_endpoint hl₀ f hδ.le hRange hMean hMiddle, ?_⟩
  have hBadRange (u : Fin s → Fin l) : 1 - f u ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (hRange u).2, sub_le_self _ (hRange u).1⟩
  have hSwap : (fun u => δ < 1 - f u ∧ δ < 1 - (1 - f u)) = middle := by
    funext u
    simp only [middle, sub_sub_cancel, and_comm]
  have h := kernelWordFraction_lower_endpoint (η := η) hl₀ (fun u => 1 - f u) hδ.le hBadRange hMean'
    (by rw [hSwap]; exact hMiddle)
  rwa [sub_sub_cancel] at h

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
