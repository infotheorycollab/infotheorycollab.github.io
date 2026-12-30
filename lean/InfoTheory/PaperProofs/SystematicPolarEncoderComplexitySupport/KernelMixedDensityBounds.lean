import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelWordAverages
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelBruhatPruning

/-! Monotone mixed-prefix densities and their finite depth sum. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

noncomputable def kernelMixedDensity {l m : ℕ} (p : KernelWord l m → Prop) (s : ℕ) : ℝ :=
  (kernelMixedCount p s : ℝ) / (l : ℝ) ^ s

theorem kernelMixedDensity_le_one {l m : ℕ} (hl : 0 < l) (p : KernelWord l m → Prop) (s : ℕ) :
    kernelMixedDensity p s ≤ 1 := by
  classical
  by_cases hs : s ≤ m
  · rw [kernelMixedDensity, kernelMixedCount_eq_filter p hs]
    exact kernelWordFraction_le_one hl _
  · simp [kernelMixedDensity, kernelMixedCount, hs]

theorem kernelInitialWord_initial_segment {l s t m : ℕ} (h : s + t ≤ m)
    (u : KernelWord l s) (v : KernelWord l t) (w : KernelWord l m)
    (hw : kernelInitialWord h (kernelJoinWords l s t (u, v)) w) :
    kernelInitialWord ((Nat.le_add_right s t).trans h) u w := by
  intro j
  have he : (j.castAdd t).castLE h = j.castLE ((Nat.le_add_right s t).trans h) := by
    ext
    rfl
  have hh := hw (j.castAdd t)
  rw [he] at hh
  simpa [kernelJoinWords] using hh

private theorem kernelMixedDensity_add_le {l s t m : ℕ} (hl : 0 < l) (h : s + t ≤ m)
    (p : KernelWord l m → Prop) : kernelMixedDensity p (s + t) ≤ kernelMixedDensity p s := by
  rw [kernelMixedDensity, kernelMixedDensity, kernelMixedCount_eq_filter p h,
    kernelMixedCount_eq_filter p ((Nat.le_add_right s t).trans h)]
  change kernelWordFraction (kernelMixedPrefix p h) ≤
    kernelWordFraction (kernelMixedPrefix p ((Nat.le_add_right s t).trans h))
  have hCylinder := kernelWordFraction_cylinder (t := t) hl
    (kernelMixedPrefix p ((Nat.le_add_right s t).trans h))
  rw [← hCylinder]
  apply kernelWordFraction_mono
  intro w hw
  obtain ⟨⟨u, v⟩, rfl⟩ := (kernelJoinWords l s t).surjective w
  simp only [Equiv.symm_apply_apply]
  obtain ⟨⟨x, hx, hp⟩, ⟨y, hy, hn⟩⟩ := hw
  exact ⟨⟨x, kernelInitialWord_initial_segment h u v x hx, hp⟩,
    ⟨y, kernelInitialWord_initial_segment h u v y hy, hn⟩⟩

theorem kernelMixedDensity_antitone {l m : ℕ} (hl : 0 < l) (p : KernelWord l m → Prop) :
    Antitone (kernelMixedDensity p) := by
  intro s j hsj
  by_cases hj : j ≤ m
  · have h : s + (j-s) = j := by omega
    simpa only [h] using kernelMixedDensity_add_le (s := s) (t := j - s) hl (by rwa [h]) p
  · simp only [kernelMixedDensity, kernelMixedCount, dite_eq_right hj, Nat.cast_zero, zero_div]
    positivity

/-- A small mixed fraction at a single cut controls the entire remaining
    depth sum by monotonicity. -/
theorem kernelMixedFunctional_le_cut {l m s : ℕ} (hl : 0 < l) (hm : 2 ≤ m)
    (p : KernelWord l m → Prop) (hCut : s < m → kernelMixedDensity p s ≤ 1 / (2 * (m : ℝ) ^ 2)) :
    kernelMixedFunctional p ≤ (l : ℝ) ^ m * ((s : ℝ) + 1) := by
  have hL : (0 : ℝ) < l := by exact_mod_cast hl
  unfold kernelMixedFunctional
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hL.le _)
  change (∑ j ∈ Finset.range m, kernelMixedDensity p j) ≤ s + 1
  by_cases hsm : s < m
  · let t := m - s
    have ht : s + t = m := by omega
    have hSplit : (∑ j ∈ Finset.range m, kernelMixedDensity p j) =
        (∑ j ∈ Finset.range s, kernelMixedDensity p j) +
          ∑ j ∈ Finset.range t, kernelMixedDensity p (s + j) := by
      calc
        _ = ∑ j ∈ Finset.range (s + t), kernelMixedDensity p j :=
          congrArg (fun size => ∑ j ∈ Finset.range size, kernelMixedDensity p j) ht.symm
        _ = _ := by rw [Finset.sum_range_add]
    rw [hSplit]
    have hFront : (∑ j ∈ Finset.range s, kernelMixedDensity p j) ≤ s := by
      calc
        _ ≤ ∑ _j ∈ Finset.range s, (1 : ℝ) := Finset.sum_le_sum fun j _ => kernelMixedDensity_le_one hl p j
        _ = _ := by simp
    have hBack : (∑ j ∈ Finset.range t, kernelMixedDensity p (s + j)) ≤ 1 := by
      calc
        _ ≤ ∑ _j ∈ Finset.range t, 1 / (2 * (m : ℝ) ^ 2) := Finset.sum_le_sum fun j _ =>
          (kernelMixedDensity_antitone hl p (Nat.le_add_right _ _)).trans (hCut hsm)
        _ = (t : ℝ) / (2 * (m : ℝ) ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]
        _ ≤ _ := by
          have htR : (t : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m s
          have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
          apply (div_le_iff₀ (by positivity)).mpr
          nlinarith only [htR, hmR, mul_nonneg (show 0 ≤ (m : ℝ) by positivity)
            (show 0 ≤ (m : ℝ) - 1 by linarith only [hmR])]
    exact add_le_add hFront hBack
  · have hms : (m : ℝ) ≤ s := by exact_mod_cast (Nat.le_of_not_gt hsm)
    calc
      _ ≤ ∑ _j ∈ Finset.range m, (1 : ℝ) := Finset.sum_le_sum fun j _ => kernelMixedDensity_le_one hl p j
      _ = (m : ℝ) := by simp
      _ ≤ _ := hms.trans (le_add_of_nonneg_right zero_le_one)

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
