import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

local notation "Plane" => Matrix (Fin 2) (Fin 2) ℝ

/-- The two entries of the traceless part, doubled. Its modulus is the
spectral gap of a real symmetric matrix. -/
noncomputable def planeAnisotropy (A : Plane) : ℂ :=
  ⟨A 0 0 - A 1 1, 2*A 0 1⟩

theorem plane_anisotropy_sq (A : Plane) (hA : A.IsHermitian) :
    ‖planeAnisotropy A‖^2 = A.trace^2 - 4*A.det := by
  have he : A 1 0 = A 0 1 := by simpa using hA.apply 0 1
  rw [Complex.sq_norm, Complex.normSq_apply, Matrix.trace_fin_two, Matrix.det_fin_two, he]
  change (A 0 0 - A 1 1)*(A 0 0 - A 1 1) + (2*A 0 1)*(2*A 0 1) = _
  ring

theorem plane_anisotropy_le (A : Plane) (hA : A.PosSemidef) :
    ‖planeAnisotropy A‖ ≤ A.trace := by
  nlinarith [hA.trace_nonneg, hA.det_nonneg, plane_anisotropy_sq A hA.1]

theorem plane_det_factors (A : Plane) (hA : A.IsHermitian) (s : ℝ) :
    (1 + s • A).det =
      (1+s*((A.trace + ‖planeAnisotropy A‖)/2)) *
      (1+s*((A.trace - ‖planeAnisotropy A‖)/2)) := by
  calc
    _ = 1 + s*A.trace + s^2*A.det := by
      simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.one_apply]
      ring
    _ = _ := by
      linear_combination s^2 / 4 * plane_anisotropy_sq A hA

/-- Planar Weyl monotonicity in determinant factor form. No simultaneous
diagonalization of the two covariance matrices is required. -/
theorem plane_ordered_factors (A B : Plane) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hAB : (A-B).PosSemidef) :
    ∃ a b c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ c ≤ a ∧ d ≤ b ∧ b ≤ a ∧ d ≤ c ∧
      a+b = A.trace ∧ c+d = B.trace ∧
      (∀ s : ℝ, (1 + s • A).det = (1+s*a)*(1+s*b)) ∧
      (∀ s : ℝ, (1 + s • B).det = (1+s*c)*(1+s*d)) := by
  have he : planeAnisotropy (A-B) = planeAnisotropy A - planeAnisotropy B := by
    apply Complex.ext <;> simp [planeAnisotropy] <;> ring
  have ht := plane_anisotropy_le (A-B) hAB
  rw [he, Matrix.trace_sub] at ht
  obtain ⟨hl,hr⟩ := abs_le.mp ((abs_norm_sub_norm_le (planeAnisotropy A)
    (planeAnisotropy B)).trans ht)
  refine ⟨(A.trace + ‖planeAnisotropy A‖)/2, (A.trace - ‖planeAnisotropy A‖)/2,
    (B.trace + ‖planeAnisotropy B‖)/2, (B.trace - ‖planeAnisotropy B‖)/2,
    ?_,?_,?_,?_,?_,?_,?_,?_,plane_det_factors A hA.1,plane_det_factors B hB.1⟩
  all_goals linarith [plane_anisotropy_le B hB, norm_nonneg (planeAnisotropy A),
    norm_nonneg (planeAnisotropy B)]

open Lean in
run_cmd do
  for decl in [``planeAnisotropy,``plane_anisotropy_sq,``plane_anisotropy_le,
      ``plane_det_factors,``plane_ordered_factors] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.FadingBcStochasticOrders
