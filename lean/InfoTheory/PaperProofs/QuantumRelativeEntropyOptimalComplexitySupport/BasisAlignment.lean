module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic.Module

/-! Extending the basis alignment lemma to arbitrary matrices in the
Löwner interval. No positivity of σ or spectral gap is needed. -/

@[expose] public section
noncomputable section
open scoped Matrix MatrixOrder ComplexOrder
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity

variable {d : ℕ}
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
def pinching (A : Mat d) : Mat d := Matrix.diagonal (Matrix.diag A)

lemma pinching_mono {A B : Mat d} (h : A ≤ B) : pinching A ≤ pinching B := by
  rw [Matrix.le_iff, pinching, pinching, Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
  exact fun _ => (Matrix.le_iff.mp h).diag_nonneg

lemma rotate_mono {A B : Mat d} (V : Mat d) (h : A ≤ B) :
    Vᴴ * A * V ≤ Vᴴ * B * V := by
  rw [Matrix.le_iff, ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact (Matrix.le_iff.mp h).conjTranspose_mul_mul_same V

lemma diagonal_comparison {A B : Mat d} (hB : pinching B = B)
    (h₁ : A ≤ B) (h₂ : B ≤ (3 : ℝ) • A) :
    pinching A ≤ (3 : ℝ) • A ∧ A ≤ (3 : ℝ) • pinching A := by
  have hp := pinching_mono h₁
  have hq := pinching_mono h₂
  rw [hB] at hp hq
  rw [show pinching ((3 : ℝ) • A) = (3 : ℝ) • pinching A by
    simp only [pinching, Matrix.diag_smul, Matrix.diagonal_smul]] at hq
  exact ⟨hp.trans h₂, h₁.trans hq⟩

/-- Lemma 2. V may be any isometry diagonalizing the approximation H. -/
theorem basis_alignment (σ H V : Mat d) (α : ℝ)
    (hV : Vᴴ * V = 1) (hD : pinching (Vᴴ * H * V) = Vᴴ * H * V)
    (h₁ : (- (1/2 : ℝ)) • (σ + α • (1 : Mat d)) ≤ H - σ)
    (h₂ : H - σ ≤ (1/2 : ℝ) • (σ + α • (1 : Mat d))) :
    let A := Vᴴ * σ * V + α • (1 : Mat d)
    pinching A ≤ (3 : ℝ) • A ∧ A ≤ (3 : ℝ) • pinching A := by
  let A := σ + α • (1 : Mat d)
  let B := H + α • (1 : Mat d)
  have hAB : A ≤ B + B := by
    calc
      A = ((-(1/2 : ℝ)) • A + (-(1/2 : ℝ)) • A) + (A + A) := by module
      _ ≤ ((H - σ) + (H - σ)) + (A + A) := add_le_add_left (add_le_add h₁ h₁) _
      _ = B + B := by unfold A B; module
  have hBA : B + B ≤ (3 : ℝ) • A := by
    calc
      B + B = ((H - σ) + (H - σ)) + (A + A) := by unfold A B; module
      _ ≤ ((1/2 : ℝ) • A + (1/2 : ℝ) • A) + (A + A) := add_le_add_left (add_le_add h₂ h₂) _
      _ = (3 : ℝ) • A := by module
  have hr := rotate_mono V hAB
  have hs := rotate_mono V hBA
  simp only [A, B, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hV] at hr hs
  refine diagonal_comparison ?_ hr hs
  have hadd (X Y : Mat d) : pinching (X + Y) = pinching X + pinching Y := by
    simp only [pinching, Matrix.diag_add, Matrix.diagonal_add]; rfl
  have hI : pinching (α • (1 : Mat d)) = α • (1 : Mat d) := by
    simp [pinching, Matrix.diag_smul]
  rw [hadd, hadd, hI, hD]


end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity
end
