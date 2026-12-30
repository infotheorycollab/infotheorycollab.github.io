import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.AverageCoveringDistance
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GaussianCoveringThreshold

/-! The Gaussian soft-covering budget averaged over all messages in the actual book. -/

open MeasureTheory ProbabilityTheory Real

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

/-- An exponential expected budget holds for the message-weighted half-TV
distances, uniformly over the number and prior law of the messages. -/
theorem gaussian_covering_average {a b ρ c R : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hr : c^2 = 1-ρ^2)
    (hR : -log c < R) (hR₀ : 0 ≤ R) :
    ∃ β > 0, ∀ (n M : ℕ) (U : Measure (Fin M)) [IsProbabilityMeasure U]
      (m : ℕ), m = ⌊exp (n*R)⌋₊ →
      let μ := books (normalSD a) n
      let ν := books (normalSD b) n
      let L := fun p : (Fin n → ℝ) × (Fin n → ℝ) => exp (blockLog (gaussianIota a b ρ c) p)
      let W := Measure.pi (fun _ : Fin M × Fin m => μ)
      let f := fun w : Fin M × Fin m → Fin n → ℝ => ∑ j, (U {j}).toReal *
        (tvDist (coveredOutput ν L (fun i => w (j,i))) ν / 2)
      Integrable f W ∧ (∫ w, f w ∂W) ≤ 2 * exp (-(n:ℝ)*β) := by
  obtain ⟨β,hβ,hCover⟩ := gaussian_covering_threshold ha hb hc hr hR
  refine ⟨β,hβ,?_⟩
  intro n M U _ m hSize
  subst m
  intro μ ν L W f
  let m := ⌊exp (n*R)⌋₊
  have hm : 0 < m := (Nat.le_floor_iff (exp_pos _).le).mpr
    (one_le_exp (mul_nonneg (Nat.cast_nonneg _) hR₀))
  have hL : Measurable L := by unfold L blockLog gaussianIota; fun_prop
  have hI (x : Fin n → ℝ) : Integrable (fun y => L (y,x)) ν :=
    (gaussian_covering_normalization (a := a) hb hc hr x).1
  have h₁ (x : Fin n → ℝ) : (∫ y, L (y,x) ∂ν) = 1 :=
    (gaussian_covering_normalization (a := a) hb hc hr x).2
  have h₀ (y x : Fin n → ℝ) : 0 ≤ L (y,x) := (exp_pos _).le
  obtain ⟨hi,he⟩ := ensemble_coveredOutput_distance U hm μ ν L hL hI h₀ h₁
  refine ⟨hi,?_⟩
  change (∫ w, f w ∂W) = expectedTV μ ν m L at he
  rw [he, expectedTV_eq_coveredOutput_distance μ ν L hI h₀]
  exact hCover n

open Lean in
run_cmd do
  let ax ← Lean.collectAxioms ``gaussian_covering_average
  let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "gaussian_covering_average depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
