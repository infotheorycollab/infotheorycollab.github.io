import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GaussianPeakPower

/-! The manuscript's strict-power scaling in Gaussian comparison coordinates. -/

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity.ComparisonLaw

/-- Shrinking the input leaves the state gain fixed, while the auxiliary
is multiplied by the same factor in the new Gaussian coordinates. -/
theorem shrink_comparison (h s Q k r ℓ : ℝ) (hs₀ : 0 ≤ s) (z : Space) :
    let k' := s*k+(1-s)*Real.sqrt Q
    let r' := s^2*r
    let ℓ' := s*ℓ+(1-s)*Real.sqrt Q
    U k' r' ℓ' z = s * U k r ℓ z ∧
    input Q k' r' z = s * input Q k r z ∧
    W k' r' h z = Real.sqrt h * (s * input Q k r z + Real.sqrt Q * G z) + z 2 := by
  intro k' r' ℓ'
  have hs : Real.sqrt r' = s*Real.sqrt r := by
    unfold r'
    rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs₀]
  constructor
  · unfold U T k' ℓ'
    rw [hs]
    ring
  · constructor
    · unfold input T k'
      rw [hs]
      ring
    · unfold W input T k'
      rw [hs]
      ring

/-- Standard deviations and correlation of the state likelihood model,
with its threshold expressed in the paper's mutual-information units. -/
theorem stateLikelihood_geometry {r : ℝ} (hr : 0 < r) (k ℓ : ℝ) :
    let u := r+(k-ℓ)^2
    let a := Real.sqrt u
    let ρ := (k-ℓ)/a
    let c := Real.sqrt (r/u)
    0 < a ∧ 0 < c ∧ c^2 = 1-ρ^2 ∧ -Real.log c = Real.log (u/r)/2 := by
  intro u a ρ c
  have hu : 0 < u := by unfold u; positivity
  have hru : 0 < r/u := div_pos hr hu
  refine ⟨Real.sqrt_pos.mpr hu,Real.sqrt_pos.mpr hru,?_,?_⟩
  · unfold c ρ
    rw [Real.sq_sqrt hru.le, div_pow, show a^2 = u from Real.sq_sqrt hu.le]
    field_simp [hu.ne']
    unfold u
    ring
  · unfold c
    rw [Real.log_sqrt hru.le, Real.log_div hr.ne' hu.ne', Real.log_div hu.ne' hr.ne']
    ring

open Lean in
run_cmd do
  for decl in #[``shrink_comparison, ``stateLikelihood_geometry] do
    let ax ← Lean.collectAxioms decl
    let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity.ComparisonLaw
