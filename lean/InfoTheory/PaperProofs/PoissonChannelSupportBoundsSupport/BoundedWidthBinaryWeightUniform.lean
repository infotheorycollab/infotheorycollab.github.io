import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryStationarity
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryWeightRate

/-!
# Uniform rate for the centered Poisson binary weight

On every compact set of strictly positive widths, the equation equating the two
endpoint divergences has a solution within order (b^{-1}) of equal weights.
-/

open Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- Uniform existence and (b^{-1}) displacement for the stationary binary weight. -/
theorem centered_poisson_binary_stationary_weight_rate {a₀ A : ℝ}
    (ha₀ : 0 < a₀) (haA : a₀ ≤ A) :
    ∃ B C : ℝ, 0 < B ∧ 0 ≤ C ∧ ∀ {b a : ℝ}, B ≤ b → a ∈ Icc a₀ A →
      ∃ p : ℝ, p ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧
        centeredPoissonBinaryEndpointDifference b a p = 0 ∧ |p - 1 / 2| ≤ C / b ∧
        IsMaxOn (binaryMI (b ^ 2) (2 * b * a + a ^ 2)) (Icc (0 : ℝ) 1) p := by
  obtain ⟨K, hK, hcontrast⟩ := centered_poisson_binary_equal_weight_endpoint_difference (ha₀.le.trans haA)
  let m := 2 * (1 - Real.exp (-(a₀ ^ 2) / 2))
  have hm : 0 < m := by
    have h := Real.exp_lt_one_iff.mpr
      (div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos ha₀)) (by norm_num : (0 : ℝ) < 2))
    unfold m
    linarith
  let B := max (2 * A + 2) (4 * K / m)
  have hB : 0 < B := (show 0 < 2 * A + 2 by linarith).trans_le (le_max_left _ _)
  refine ⟨B, K / m, hB, div_nonneg hK hm.le, fun {b a} hb ha => ?_⟩
  have ha' : 0 < a := ha₀.trans_le ha.1
  have hb' : 0 < b := hB.trans_le hb
  have hbound : |centeredPoissonBinaryEndpointDifference b a (1 / 2)| ≤ K / b :=
    hcontrast ha'.le ha.2 ((le_max_left _ _).trans hb)
  have hcurvature : m ≤ 2 * (1 - Real.exp (-(a ^ 2) / 2)) := by
    have hpow := pow_le_pow_left₀ ha₀.le ha.1 2
    have he := Real.exp_le_exp.mpr (show -(a ^ 2) / 2 ≤ -(a₀ ^ 2) / 2 by linarith)
    unfold m
    linarith
  have hsmall : K / b ≤ m / 4 := by
    have h := (div_le_iff₀ hm).mp ((le_max_right (2 * A + 2) (4 * K / m)).trans hb)
    exact (div_le_div_iff₀ hb' (by norm_num : (0 : ℝ) < 4)).mpr (by linarith)
  obtain ⟨p, ⟨hp, hp0⟩, _⟩ := existsUnique_centered_poisson_binary_stationary_weight ha' hb'
    (hbound.trans (hsmall.trans (div_le_div_of_nonneg_right hcurvature (by norm_num))))
  have hp' : p ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  refine ⟨p, hp, hp0, ?_, (centered_poisson_binary_stationary_isMaxOn ha' hb' hp' hp0).1⟩
  have hdisp := centered_poisson_binary_stationary_weight_displacement ha' hb' hp hp0
  calc
    |p - 1 / 2| ≤ (K / b) / m := (le_div_iff₀ hm).2 (by
      calc
        |p - 1 / 2| * m = m * |p - 1 / 2| := mul_comm _ _
        _ ≤ (2 * (1 - Real.exp (-(a ^ 2) / 2))) * |p - 1 / 2| :=
          mul_le_mul_of_nonneg_right hcurvature (abs_nonneg _)
        _ ≤ K / b := hdisp.trans hbound)
    _ = (K / m) / b := by ring

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  let thm := ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centered_poisson_binary_stationary_weight_rate
  let axioms ← Lean.collectAxioms thm
  let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
  unless unexpected.isEmpty do
    throwError "{thm} depends on non-standard axioms: {unexpected}"
