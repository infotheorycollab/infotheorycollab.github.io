import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.GaussianExpansion
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.LowSnrQuadraticBound

/-! The radial expansion of the conditional Gaussian sign amplitude in arbitrary dimensions. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Asymptotics Filter Real
open scoped Topology

variable {n r : ℕ}

/-- The scalar fourth-order expansion adds across all independent receive signs. -/
theorem gaussianSignAmplitude_radial_expansion (H : Fin r → Fin n → ℝ) (x : Fin n → ℝ) :
    (fun s => gaussianSignAmplitude H (s • x) -
      (s ^ 2 / π * (∑ i, rowReadout (H i) x ^ 2) -
        (π - 1) / (3 * π ^ 2) * s ^ 4 * (∑ i, rowReadout (H i) x ^ 4)))
      =O[𝓝 0] (fun s => s ^ 6) := by
  let m := fun i : Fin r => rowReadout (H i) x
  let c := (π - 1) / (3 * π ^ 2)
  let residual := fun i : Fin r => fun s : ℝ =>
    gaussianDivergence (s * m i) - ((s * m i) ^ 2 / π - c * (s * m i) ^ 4)
  have h (i : Fin r) : residual i =O[𝓝 0] (fun s : ℝ => s ^ 6) := by
    have ht : Tendsto (fun s : ℝ => s * m i) (𝓝 0) (𝓝 0) := by
      have hm : Tendsto (fun s : ℝ => s * m i) (𝓝 0) (𝓝 (0 * m i)) :=
        tendsto_id.mul tendsto_const_nhds
      simpa only [zero_mul] using hm
    have hs := gaussianDivergence_quartic_order.comp_tendsto ht
    have hm : (fun s : ℝ => (s * m i) ^ 6) =O[𝓝 0] (fun s : ℝ => s ^ 6) :=
      ((isBigO_refl (fun s : ℝ => s ^ 6) (𝓝 0)).const_mul_left (m i ^ 6)).congr_left
        (fun s => by simp only [mul_pow]; ring)
    exact hs.trans hm
  refine (IsBigO.sum (s := Finset.univ) (fun i _ => h i)).congr_left ?_
  intro s
  have h₂ : (∑ i, (s * m i) ^ 2 / π) = s ^ 2 / π * ∑ i, m i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h₄ : (∑ i, c * (s * m i) ^ 4) = c * s ^ 4 * ∑ i, m i ^ 4 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [Finset.sum_apply, residual, gaussianSignAmplitude, rowReadout_smul,
    Finset.sum_sub_distrib, h₂, h₄]
  rfl

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  let result := ``gaussianSignAmplitude_radial_expansion
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"
