import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.UncodedAchievability
import Mathlib.Analysis.Convex.Function

/-! Power time sharing and convexity of the symmetric operational infimum. -/

noncomputable section

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

/-- The symmetric specialization of Lapidoth–Tinguely (2010), Remark II.1,
with fixed source and channel laws and averaging both power and distortion. -/
def GaussianMacPowerTimeSharing : Prop :=
  ∀ {ρ p q D E a b : ℝ},
    0 < ρ → ρ < 1 → 0 ≤ p → 0 ≤ q → 0 ≤ a → 0 ≤ b → a + b = 1 →
    MacDistortionsAchievable ρ p (fun _ => D) →
    MacDistortionsAchievable ρ q (fun _ => E) →
    MacDistortionsAchievable ρ (a * p + b * q) (fun _ => a * D + b * E)

theorem macOptimalDistortion_convex (hCited : GaussianMacPowerTimeSharing)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
    ConvexOn ℝ (Set.Ioi 0) (macOptimalDistortion ρ) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro p hp q hq a b ha hb hab
  change 0 < p at hp
  change 0 < q at hq
  change macOptimalDistortion ρ (a * p + b * q) ≤
    a * macOptimalDistortion ρ p + b * macOptimalDistortion ρ q
  by_contra! hBad
  let δ := (macOptimalDistortion ρ (a * p + b * q) -
    (a * macOptimalDistortion ρ p + b * macOptimalDistortion ρ q)) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hClose {s : ℝ} (hs : 0 ≤ s) :
      ∃ D, MacDistortionsAchievable ρ s (fun _ => D) ∧ D < macOptimalDistortion ρ s + δ := by
    have hNonempty : {D | MacDistortionsAchievable ρ s (fun _ => D)}.Nonempty :=
      ⟨_, uncodedMac_distortions_achievable hρ.le hρ₁.le hs⟩
    exact exists_lt_of_csInf_lt hNonempty (lt_add_of_pos_right _ hδ)
  obtain ⟨D, hD, hDδ⟩ := hClose hp.le
  obtain ⟨E, hE, hEδ⟩ := hClose hq.le
  have hMix := macOptimalDistortion_le (hCited hρ hρ₁ hp.le hq.le ha hb hab hD hE)
  have hApprox := add_le_add (mul_le_mul_of_nonneg_left hDδ.le ha)
    (mul_le_mul_of_nonneg_left hEδ.le hb)
  have hWeight : a * δ + b * δ = δ := by rw [← add_mul, hab, one_mul]
  rw [mul_add, mul_add, add_add_add_comm, hWeight] at hApprox
  have h := hMix.trans hApprox
  dsimp [δ] at h
  linarith

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
