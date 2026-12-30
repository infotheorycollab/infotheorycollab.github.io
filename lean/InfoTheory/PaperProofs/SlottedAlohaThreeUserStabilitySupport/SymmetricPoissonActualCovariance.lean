import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricPoissonActualComparison
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricIndependentRoot
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricPoissonActualRoot
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaCanonicalOpenSigns

/-! The all-load Poisson barrier, the strict service gap, and the open
five-dimensional neighborhood for the canonical stationary queue law. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

open Set

theorem symmetric_poisson_canonical_barrier_and_gap (P : Params3)
    (hp : P.p3 = P.p2) (hl : P.lam3 = P.lam2) (hs2 : P.lam2 < P.s2)
    (hs3 : P.lam3 < P.s3) :
    let S := alohaCanonicalStationaryQuadrants P alohaPoissonFamily alohaPoissonFamily hs2 hs3
    let K₀ := P.lam2 / (P.s2*(1-P.lam2))
    let K₁ := P.lam2 / (P.s2-P.lam2)
    let T := P.q2Ind / (P.p2-P.q2Ind)
    ∃ y : ℝ,
      1 < y ∧ K₀*y^2+(2*P.p2-1)*K₀*K₁*y-K₁ = 0 ∧
      (∀ x : ℝ, 0 < x → K₀*x^2+(2*P.p2-1)*K₀*K₁*x-K₁ = 0 → x = y) ∧
      0 < 1-1/y ∧ 1-1/y < 1 ∧
      S.pi10/S.pi00 ≤ (1-P.p2)*K₀*y ∧ (1-P.p2)*K₀*y < T ∧
      0 < S.covI2I3 ∧ (0 < P.p1 → S.mu1 < P.mu1Ind) := by
  let π := alohaCanonicalStationaryLaw P alohaPoissonFamily alohaPoissonFamily hs2 hs3
  let S := alohaCanonicalStationaryQuadrants P alohaPoissonFamily alohaPoissonFamily hs2 hs3
  let K₀ := P.lam2 / (P.s2*(1-P.lam2))
  let K₁ := P.lam2 / (P.s2-P.lam2)
  let T := P.q2Ind / (P.p2-P.q2Ind)
  have hs : P.s2 = P.q1*P.p2*(1-P.p2) := by simp only [Params3.s2, hp]
  have hload : P.lam2 < P.q1*P.p2*(1-P.p2) := hs ▸ hs2
  have hroot := symmetric_barrier_actual_lt_independent .poisson
    P.q1_pos P.q1_le_one P.hp2_pos P.hp2_lt P.hlam2_pos hload
  simp only [symmetricBarrierConstants, ← hs, ← symmetric_q2Ind_eq_smaller_root P hl] at hroot
  obtain ⟨y, hy, hyEq, hyLt⟩ := hroot
  have hends := symmetric_barrier_actual_endpoints .poisson
    P.q1_pos P.q1_le_one P.hp2_pos P.hp2_lt P.hlam2_pos hload
  simp only [symmetricBarrierConstants, ← hs] at hends
  obtain ⟨hK₀, hK₁, hend⟩ := hends
  obtain ⟨y₀, hy₀, _, huniq⟩ := symmetric_barrier_endpoint_root P.p2 K₀ K₁ hK₀ hK₁ hend
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hyY := huniq y hy0 hyEq
  have hγ : 0 < 1 - 1/y := sub_pos.mpr ((div_lt_one hy0).2 hy)
  have hγ1 : 1 - 1/y < 1 := sub_lt_self _ (one_div_pos.mpr hy0)
  have hcmp := symmetric_poisson_canonical_barrier_compare P hp hl hs2 hs3 hy hyEq
  have h00 : S.pi00 = (π (0, 0)).toReal := by
    change π.toMeasure.real {(0, 0)} = (π (0, 0)).toReal
    rw [MeasureTheory.measureReal_def, π.toMeasure_apply_singleton _ (measurableSet_singleton _)]
  have h10 : S.pi10 = π.toMeasure.real alohaQuadrant10 := rfl
  have hSQ : S.pi10/S.pi00 ≤ (1-P.p2)*K₀*y := by
    rw [h00, h10]
    exact hcmp
  have hB := aloha_persistent_rectangle_branch_one P hs2 hs3
  have hCov := (prop1_part3_ratio_iff hB S).2.1.mpr (hSQ.trans_lt hyLt)
  exact ⟨y, hy, hyEq, fun x hx hxEq => (huniq x hx hxEq).trans hyY.symm, hγ, hγ1, hSQ, hyLt,
    hCov, fun h => (prop1_part3_cov_iff_mu1 h (Or.inl hB) S).1.mpr hCov⟩

theorem symmetric_poisson_canonical_covariance_and_gap (P : Params3)
    (hp : P.p3 = P.p2) (hl : P.lam3 = P.lam2) (hs2 : P.lam2 < P.s2)
    (hs3 : P.lam3 < P.s3) :
    let S := alohaCanonicalStationaryQuadrants P alohaPoissonFamily alohaPoissonFamily hs2 hs3
    0 < S.covI2I3 ∧ (0 < P.p1 → S.mu1 < P.mu1Ind) := by
  obtain ⟨_, _, _, _, _, _, _, _, hs⟩ :=
    symmetric_poisson_canonical_barrier_and_gap P hp hl hs2 hs3
  exact hs

theorem poisson_canonical_five_dimensional_sign_neighborhood :
    ∃ U : Set (Fin 5 → ℝ), IsOpen U ∧
      (∀ θ : alohaPositiveStableRectangle, θ.1 1 = θ.1 2 → θ.1 3 = θ.1 4 → θ.1 ∈ U) ∧
      ∀ v ∈ U, ∃ hv : v ∈ alohaPositiveStableRectangle,
        let Q := alohaRectangleQuadrants alohaPoissonFamily alohaPoissonFamily ⟨v,hv⟩
        0 < Q.covI2I3 ∧ Q.mu1 < (alohaRectangleParams ⟨v,hv⟩).mu1Ind := by
  apply aloha_canonical_five_dimensional_sign_neighborhood
  intro θ hp hl
  exact (symmetric_poisson_canonical_covariance_and_gap (alohaRectangleParams θ)
    hp.symm hl.symm θ.2.2.2.2.2.2.1 θ.2.2.2.2.2.2.2).1

open Lean Elab Command in
run_cmd do
  for n in [``symmetric_poisson_canonical_barrier_and_gap,
      ``symmetric_poisson_canonical_covariance_and_gap,
      ``poisson_canonical_five_dimensional_sign_neighborhood] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
