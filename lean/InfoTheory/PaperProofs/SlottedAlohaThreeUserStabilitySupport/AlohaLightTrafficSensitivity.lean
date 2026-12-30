import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaLightTrafficExpansion

/-! Strict finite-difference service monotonicity on the actual
light-traffic Bernoulli family. -/

open MeasureTheory

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

def alohaLightServiceCoefficient (P : Params3) (α₂ α₃ : ℝ) : ℝ :=
  P.p1*P.p2*P.p3*(1+P.p1)*α₂*α₃/(P.q1^2*(P.p2+P.p3-2*P.p2*P.p3))

/-- The covariance and service remainder constants depend on the
accesses and slopes, and are constant as the arrival rates scale. -/
theorem aloha_light_constants_eq_of_accesses {P P' : Params3}
    (hp₁ : P.p1 = P'.p1) (hp₂ : P.p2 = P'.p2) (hp₃ : P.p3 = P'.p3)
    (α₂ α₃ : ℝ) :
    alohaLightCovarianceConstant P α₂ α₃ = alohaLightCovarianceConstant P' α₂ α₃ ∧
    alohaLightServiceConstant P α₂ α₃ = alohaLightServiceConstant P' α₂ α₃ ∧
    alohaLightServiceCoefficient P α₂ α₃ = alohaLightServiceCoefficient P' α₂ α₃ := by
  simp [alohaLightCovarianceConstant, alohaLightServiceConstant, alohaLightServiceCoefficient,
    alohaLightTailConstant, alohaLightServiceFloor, Params3.r2, Params3.r3, Params3.s2,
    Params3.s3, Params3.q1, hp₁, hp₂, hp₃]

/-- Increasing only user 2's access strictly increases the coefficient
of the light-traffic service gap. -/
theorem aloha_light_service_coefficient_strict {P P' : Params3} {α₂ α₃ : ℝ}
    (hα₂ : 0 < α₂) (hα₃ : 0 < α₃) (hp₁ : 0 < P.p1)
    (hp₁eq : P.p1 = P'.p1) (hp₃eq : P.p3 = P'.p3)
    (hp₂ : P.p2 < P'.p2) :
    alohaLightServiceCoefficient P α₂ α₃ < alohaLightServiceCoefficient P' α₂ α₃ := by
  let a := P.p1*(1+P.p1)*α₂*α₃/P.q1^2
  have ha : 0 < a :=
    div_pos (mul_pos (mul_pos (mul_pos hp₁ (by linarith)) hα₂) hα₃)
      (sq_pos_of_pos P.q1_pos)
  have hc := aloha_light_access_coefficient_increases P.hp2_pos hp₂ P'.hp2_lt P.hp3_pos P.hp3_lt
  have hq : P.q1 = P'.q1 := congrArg (fun p : ℝ => 1-p) hp₁eq
  have h1 : alohaLightServiceCoefficient P α₂ α₃ = a*(P.p2*P.p3/(P.p2+P.p3-2*P.p2*P.p3)) := by
    unfold alohaLightServiceCoefficient a
    rw [div_mul_div_comm]
    ring
  have h2 : alohaLightServiceCoefficient P' α₂ α₃ =
      a*(P'.p2*P.p3/(P'.p2+P.p3-2*P'.p2*P.p3)) := by
    rw [hp₃eq]
    unfold alohaLightServiceCoefficient a
    rw [hp₁eq,hq,div_mul_div_comm]
    ring
  rw [h1,h2]
  exact mul_lt_mul_of_pos_left hc ha

/-- The common access parameters and arrival slopes determine a
positive interval on which the explicit cubic errors cannot erase the
strict service coefficient difference. -/
theorem aloha_light_sensitivity_threshold {P P' : Params3} {α₂ α₃ : ℝ}
    (hα₂ : 0 < α₂) (hα₃ : 0 < α₃) (hp₁ : 0 < P.p1)
    (hp₁eq : P.p1 = P'.p1) (hp₃eq : P.p3 = P'.p3)
    (hp₂ : P.p2 < P'.p2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      (alohaLightServiceConstant P α₂ α₃ + alohaLightServiceConstant P' α₂ α₃)*ε <
      alohaLightServiceCoefficient P' α₂ α₃-alohaLightServiceCoefficient P α₂ α₃ := by
  let K := alohaLightServiceConstant P α₂ α₃ + alohaLightServiceConstant P' α₂ α₃
  let D := alohaLightServiceCoefficient P' α₂ α₃-alohaLightServiceCoefficient P α₂ α₃
  have hD : 0 < D := sub_pos.mpr (aloha_light_service_coefficient_strict
    hα₂ hα₃ hp₁ hp₁eq hp₃eq hp₂)
  have hU : 0 < 1+|K| := by positivity
  refine ⟨D/(1+|K|), div_pos hD hU, ?_⟩
  intro ε hε hlt
  change K*ε < D
  have h1 := (lt_div_iff₀ hU).mp hlt
  have hk := mul_le_mul_of_nonneg_right (le_abs_self K) hε.le
  nlinarith only [h1,hk,hε]

/-- For any two invariant Bernoulli systems at the same small rates
and common outer service, a positive leading coefficient difference
dominates their explicit cubic remainders. -/
theorem aloha_light_actual_sensitivity
    (P P' : Params3) (π π' : PMF (ℕ × ℕ)) (A2 A3 A2' A3' : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (hinv' : π'.bind (alohaAccessBitSlotLaw P' A2' A3') = π')
    (hA2 : ∀ᵐ n ∂A2.toMeasure, n ≤ 1) (hA3 : ∀ᵐ n ∂A3.toMeasure, n ≤ 1)
    (hA2' : ∀ᵐ n ∂A2'.toMeasure, n ≤ 1) (hA3' : ∀ᵐ n ∂A3'.toMeasure, n ≤ 1)
    (h2 : Integrable (fun n : ℕ => (n : ℝ)) A2.toMeasure)
    (h3 : Integrable (fun n : ℕ => (n : ℝ)) A3.toMeasure)
    (h2' : Integrable (fun n : ℕ => (n : ℝ)) A2'.toMeasure)
    (h3' : Integrable (fun n : ℕ => (n : ℝ)) A3'.toMeasure)
    (hm2 : (∫ n, (n : ℝ) ∂A2.toMeasure) = P.lam2)
    (hm3 : (∫ n, (n : ℝ) ∂A3.toMeasure) = P.lam3)
    (hm2' : (∫ n, (n : ℝ) ∂A2'.toMeasure) = P'.lam2)
    (hm3' : (∫ n, (n : ℝ) ∂A3'.toMeasure) = P'.lam3)
    (hB : P.Branch1 ∨ P.Branch2) (hB' : P'.Branch1 ∨ P'.Branch2)
    (hp : P.p1 = P'.p1) (hr2 : P.lam2 = P'.lam2) (hr3 : P.lam3 = P'.lam3)
    {ε α₂ α₃ : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃)
    (hRate2 : P.lam2 = ε*α₂) (hRate3 : P.lam3 = ε*α₃)
    (hsmall : 16*(α₂+α₃)*ε ≤ alohaLightServiceFloor P)
    (hsmall' : 16*(α₂+α₃)*ε ≤ alohaLightServiceFloor P')
    (hgap : (alohaLightServiceConstant P α₂ α₃+alohaLightServiceConstant P' α₂ α₃)*ε <
      alohaLightServiceCoefficient P' α₂ α₃-alohaLightServiceCoefficient P α₂ α₃) :
    (alohaStationaryQuadrantsOfInvariant P' π' A2' A3' hinv' h2' h3' hm2' hm3' hB').mu1 <
      (alohaStationaryQuadrantsOfInvariant P π A2 A3 hinv h2 h3 hm2 hm3 hB).mu1 := by
  have hRate2' := hr2.symm.trans hRate2
  have hRate3' := hr3.symm.trans hRate3
  have ha := aloha_light_actual_service_cubic P π A2 A3 hinv hA2 hA3 h2 h3 hm2 hm3 hB
    hε hε₁ hα₂ hα₃ hRate2 hRate3 hsmall
  have ha' := aloha_light_actual_service_cubic P' π' A2' A3' hinv' hA2' hA3' h2' h3' hm2' hm3' hB'
    hε hε₁ hα₂ hα₃ hRate2' hRate3' hsmall'
  have hind := aloha_light_independent_service_eq hp hr2 hr3
  have hscale (X : Params3) (h2 : X.lam2 = ε*α₂) (h3 : X.lam3 = ε*α₃) :
      X.p1*X.p2*X.p3*(1+X.p1)*X.lam2*X.lam3/(X.q1^2*(X.p2+X.p3-2*X.p2*X.p3)) =
        alohaLightServiceCoefficient X α₂ α₃ * ε^2 := by
    unfold alohaLightServiceCoefficient
    rw [h2,h3]
    ring
  simp only [hscale P hRate2 hRate3] at ha
  simp only [hscale P' hRate2' hRate3', ←hind] at ha'
  exact aloha_light_strict_of_cubic_remainders hε hgap ha ha'

open Lean Elab Command in
run_cmd do
  for n in [``alohaLightServiceCoefficient, ``aloha_light_constants_eq_of_accesses,
      ``aloha_light_service_coefficient_strict,
      ``aloha_light_sensitivity_threshold, ``aloha_light_actual_sensitivity] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
