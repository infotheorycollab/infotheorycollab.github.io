module
public import InfoTheory.PaperProofs.SharpComplexityPurePfOdeSupport.GaussianCancellation
public import Mathlib.Tactic.Module

@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.SharpComplexityPurePfOde

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem rk_affine_vector (A : E →ₗ[ℝ] E) (b x : E) (W M h : ℝ) :
    let v := fun y => A y + b
    (h + W) • v x - (2*W) • v (x+M • v x) + W • v (x+(2*M) • v x) = h • v x := by
  dsimp only
  simp only [map_add, map_smul]
  module

/-- Gaussian score cancellation expressed in terms of the actual inverse
covariance maps. This argument does not require diagonalization. -/
theorem gaussianVectorScoreDifference
    (C₁ C₂ B₁ B₂ : E →ₗ[ℝ] E) (m₁ m₂ x : E) (ρ : ℝ)
    (hC₁ : Function.LeftInverse C₁ B₁) (hB₂ : Function.LeftInverse B₂ C₂)
    (hcov : C₂ = ρ • C₁ - (ρ - 1) • LinearMap.id) :
    let S := fun z => B₁ (m₁ - z)
    let T := fun z => B₂ (m₂ - z)
    T (ρ • x + (ρ - 1) • S x) - S x = B₂ (m₂ - ρ • m₁) := by
  have hy : ρ • x + (ρ - 1) • B₁ (m₁ - x) =
      C₂ (B₁ (x - m₁)) + ρ • m₁ := by
    rw [hcov, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      LinearMap.id_apply, hC₁]
    simp only [map_sub]
    module
  dsimp only
  rw [hy, show m₂ - (C₂ (B₁ (x - m₁)) + ρ • m₁) =
    (m₂ - ρ • m₁) - C₂ (B₁ (x - m₁)) by module, map_sub, hB₂]
  simp only [map_sub]
  module

theorem gaussianVectorAdvance (C₁ C₂ B₁ B₂ : E →ₗ[ℝ] E) (x : E) (b : ℝ)
    (hC₁ : Function.LeftInverse C₁ B₁) (hB₂ : Function.LeftInverse B₂ C₂)
    (hcov : C₂ = (1 + b) • C₁ - b • LinearMap.id) :
    let v := x - B₁ x
    let y := x + b • v
    y - B₂ y = (1+b) • v := by
  dsimp only
  have hy : x + b • (x - B₁ x) = C₂ (B₁ x) := by
    rw [hcov, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      LinearMap.id_apply, hC₁]
    module
  calc
    _ = C₂ (B₁ x) - B₁ x := by rw [hy, hB₂]
    _ = _ := by rw [← hy]; module

theorem gaussianVectorDistinctTimeGadget
    (C₀ C₁ C₂ B₀ B₁ B₂ : E →ₗ[ℝ] E) (x : E) (b c h W h₂ : ℝ) (hb : b ≠ 0)
    (hC₀ : Function.LeftInverse C₀ B₀)
    (hB₁ : Function.LeftInverse B₁ C₁) (hB₂ : Function.LeftInverse B₂ C₂)
    (hcov₁ : C₁ = (1+b) • C₀ - b • LinearMap.id)
    (hcov₂ : C₂ = (1+c) • C₀ - c • LinearMap.id) :
    let a := beta b c h
    let v₀ := x - B₀ x
    let x₁ := x + b • v₀
    let v₁ := x₁ - B₁ x₁
    let x₂ := x₁ + (h-a) • v₀ + a • v₁
    let v₂ := x₂ - B₂ x₂
    (h-a) + a = h ∧ h₂ + W*((c-b)-c+b) = h₂ ∧
      x₂ + h₂ • v₂ + W • ((c-b) • v₀ - c • v₁ + b • v₂) = x₂ + h₂ • v₂ := by
  dsimp only
  have h₁ := gaussianVectorAdvance C₀ C₁ B₀ B₁ x b hC₀ hB₁ hcov₁
  have h₂' := gaussianVectorAdvance C₀ C₂ B₀ B₂ x c hC₀ hB₂ hcov₂
  dsimp only at h₁ h₂'
  refine ⟨by ring, by ring, ?_⟩
  rw [h₁]
  have hstate : x + b • (x - B₀ x) + (h - beta b c h) • (x - B₀ x) +
      beta b c h • ((1 + b) • (x - B₀ x)) = x + c • (x - B₀ x) := by
    have hbeta : b + (h - beta b c h) + beta b c h * (1 + b) = c := by
      unfold beta
      field_simp [hb]
      ring
    calc
      _ = x + (b + (h - beta b c h) + beta b c h * (1 + b)) • (x - B₀ x) := by module
      _ = _ := by rw [hbeta]
  rw [hstate, h₂']
  module

end InfoTheory.PaperProofs.SharpComplexityPurePfOde
