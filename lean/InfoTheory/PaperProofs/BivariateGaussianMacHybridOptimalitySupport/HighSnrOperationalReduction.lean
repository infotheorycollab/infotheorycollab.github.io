import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.HighSnrLimit
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.HybridTimeSharing
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.HybridRepairState

/-! The operational equality follows from the scalar rate tests for the three states. -/

noncomputable section

open scoped ENNReal

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

structure GaussianHybridRateTests (s : GaussianHybridParameters) (ρ : ℝ) : Prop where
  finiteIndividual : ∀ i, s.individualSource ρ i ≠ ⊤ ∧ s.individualChannel ρ i ≠ ⊤
  finiteSum : s.sumSource ρ ≠ ⊤ ∧ s.sumChannel ρ ≠ ⊤
  strictIndividual : ∀ i, (s.individualSource ρ i).toReal < (s.individualChannel ρ i).toReal

theorem mac_exact_highSnr_of_rate_tests {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hCoding : GaussianHybridCodingAchievable)
    (hConvex : ConvexOn ℝ (Set.Ioi 0) (macOptimalDistortion ρ))
    (hLower : ∀ p, hybridThreshold ρ ≤ p → Φ ρ p ≤ macOptimalDistortion ρ p)
    (hRoles : ∀ {q : ℝ} (hq : 0 ≤ q) (hh : hybridThreshold ρ < q),
      let s := optimalHybridParameters hρ hρ₁ hq hh
      GaussianHybridRateTests s ρ ∧ s.sumSource ρ = s.sumChannel ρ ∧
        GaussianHybridRateTests s.swapped ρ ∧ s.swapped.sumSource ρ = s.swapped.sumChannel ρ)
    (hRepair : ∀ {η q : ℝ} (hη : 0 < η), η * (1 + η) < q →
      let s := repairHybridParameters hη q
      GaussianHybridRateTests s ρ ∧ (s.sumSource ρ).toReal < (s.sumChannel ρ).toReal) :
    ∀ p, hybridThreshold ρ ≤ p → macOptimalDistortion ρ p = Φ ρ p := by
  apply highSnr_of_hybrid_mixtures hρ hρ₁ hConvex hLower
  intro p q hThreshold hqp weight ε hWeight hWeightOne hε
  have hq := (hybridThreshold_pos hρ hρ₁).trans hThreshold
  let first := optimalHybridParameters hρ hρ₁ hq.le hThreshold
  let second := first.swapped
  obtain ⟨η, hη, hRate⟩ := repair_resolution_exists hq
  let repair := repairHybridParameters hη q
  obtain ⟨hFirst, hFirstSum, hSecond, hSecondSum⟩ := hRoles hq.le hThreshold
  obtain ⟨hThird, hThirdSum⟩ := hRepair hη hRate
  obtain ⟨hPowers, hDist⟩ := optimalHybrid_roles_power_distortion hρ hρ₁ hq.le hThreshold
  refine mac_hybrid_mixture_bound hCoding hρ hρ₁ (hq.trans hqp) hqp hWeight hWeightOne hε
    first second repair (fun i => ⟨hPowers i, repair_actual_power hρ hρ₁ hη hq.le i⟩)
    (fun i => ⟨(hDist i).1, (hDist i).2, repair.distortion_le_one hρ hρ₁ i⟩) ?_ ?_
    (fun i => ⟨hFirst.strictIndividual i, hSecond.strictIndividual i, hThird.strictIndividual i⟩)
    hFirstSum hSecondSum hThirdSum
  · intro s hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl
    exacts [hFirst.finiteIndividual, hSecond.finiteIndividual, hThird.finiteIndividual]
  · intro s hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl
    exacts [hFirst.finiteSum, hSecond.finiteSum, hThird.finiteSum]

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
