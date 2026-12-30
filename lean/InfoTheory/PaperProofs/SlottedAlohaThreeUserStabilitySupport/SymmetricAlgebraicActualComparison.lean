import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricAlgebraicContour
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricAlgebraicBarrierParameters
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricAlgebraicStationaryOblique
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricStationaryBarrierFunctions
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricObliqueComparison
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricPoissonActualRoot

/-! The matched barrier bounds the actual Bernoulli and geometric
stationary ratios at every symmetric stable load. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open Complex MeasureTheory Metric Set

theorem symmetric_algebraic_actual_comparison (law : ArrivalLaw) (P : Params3)
    (hp : P.p3 = P.p2) (hl : P.lam3 = P.lam2) (h2 : P.lam2 < P.s2) (h3 : P.lam3 < P.s3) :
    let F := alohaAlgebraicArrivalFamily law
    let S := alohaCanonicalStationaryQuadrants P F F h2 h3
    let K := symmetricBarrierConstants (algebraicSymmetricLaw law) P.lam2 P.s2
    ∃ y : ℝ, 1 < y ∧ K.1*y^2+(2*P.p2-1)*K.1*K.2*y-K.2=0 ∧
      (∀ v : ℝ, 0 < v → K.1*v^2+(2*P.p2-1)*K.1*K.2*v-K.2=0 → v=y) ∧
      S.pi10/S.pi00 ≤ (1-P.p2)*K.1*y ∧
      (1-P.p2)*K.1*y < P.q2Ind/(P.p2-P.q2Ind) ∧
      0 < S.covI2I3 ∧ (0 < P.p1 → S.mu1 < P.mu1Ind) := by
  let F := alohaAlgebraicArrivalFamily law
  let π := alohaCanonicalStationaryLaw P F F h2 h3
  let S := alohaCanonicalStationaryQuadrants P F F h2 h3
  let K := symmetricBarrierConstants (algebraicSymmetricLaw law) P.lam2 P.s2
  have h41 : P.s2 ≤ 1/4 := by
    unfold Params3.s2
    rw [hp, mul_assoc]
    have hle := mul_le_mul_of_nonneg_right P.q1_le_one
      (mul_nonneg P.hp2_pos.le (sub_nonneg.mpr P.hp2_lt.le))
    nlinarith only [hle, sq_nonneg (P.p2-1/2)]
  obtain ⟨y, hy, hyE, hyuniq, hγ0, hγ1, hR, hΨarc⟩ :=
    symmetric_algebraic_barrier_parameters law P hp h2
  let γ := 1-1/y
  let R := (1-P.p2)*K.1*y
  have hR' : R < P.q2Ind/(P.p2-P.q2Ind) := by
    rw [symmetric_q2Ind_eq_smaller_root P hl]
    exact hR
  obtain ⟨Y, hY, hY0, hY1, hYp, hcap, hupper, W, hWd, _, hWc, _, hW1, hWr, hWb⟩ :=
    symmetric_algebraic_actual_contour (p := P.p2) law P.hlam2_pos h2 h41
  let Ω := symmetricGraphDomain Y
  have ho := symmetricGraphDomain_open Y hY
  have hC := symmetricGraphDomain_closure Y hY hY0 hY1 hYp
  obtain ⟨hD, hDclosed⟩ := symmetric_graph_closed_unit_disk hYp hcap
  have hb := isBounded_ball.subset hD
  have hint (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : (x : ℂ) ∈ Ω := by
    exact ⟨by simpa only [ofReal_re] using hx, by
      simpa only [ofReal_re, ofReal_im, abs_zero] using hYp x hx⟩
  have hcl (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : (x : ℂ) ∈ closure Ω := by
    change (x : ℂ) ∈ closure (symmetricGraphDomain Y)
    rw [hC]
    refine ⟨by simpa only [ofReal_re] using hx, ?_⟩
    change |(x : ℂ).im| ≤ Y (x : ℂ).re
    simp only [ofReal_re, ofReal_im, abs_zero]
    rcases eq_or_lt_of_le hx.1 with h | h
    · rw [← h, hY0]
    rcases eq_or_lt_of_le hx.2 with h' | h'
    · rw [h', hY1]
    exact (hYp x ⟨h,h'⟩).le
  have hreal (z : ℂ) (hz : z ∈ closure Ω) (_ : z.im = 0) : z.re ∈ Icc (0 : ℝ) 1 :=
    ((show closure Ω = symmetricClosedGraphDomain Y from hC) ▸ hz).1
  obtain ⟨hHd, hHc, hH0, hHr, hH1⟩ := symmetric_stationary_boundary_functions π
  obtain ⟨hΨd, hΨc, hΨ0, hΨr, hΨ1⟩ := symmetric_rational_barrier_functions R γ hγ0.le hγ1
  have hHbd (z : ℂ) (hz : z ∈ frontier Ω) (hzi : 0 < z.im) :
      (stationaryNormalizedBoundary π z).im +
        (2*P.p2-1)*symmetricAlgebraicBoundaryKappa z*(stationaryNormalizedBoundary π z).re =
      (1-P.p2)*symmetricAlgebraicBoundaryKappa z := by
    obtain ⟨u, hu, rfl⟩ := hupper z hz hzi
    rw [(symmetric_algebraic_boundary_kappa_upper law P.hlam2_pos h2 h41 hu).1]
    exact aloha_algebraic_actual_stationary_oblique law P hp hl h2 hu
  have hΨbd (z : ℂ) (hz : z ∈ frontier Ω) (hzi : 0 < z.im) :
      (1-P.p2)*symmetricAlgebraicBoundaryKappa z ≤ (symmetricBarrierPsi R γ z).im +
        (2*P.p2-1)*symmetricAlgebraicBoundaryKappa z*(symmetricBarrierPsi R γ z).re := by
    obtain ⟨u, hu, rfl⟩ := hupper z hz hzi
    rw [(symmetric_algebraic_boundary_kappa_upper law P.hlam2_pos h2 h41 hu).1]
    exact hΨarc u hu
  have hWrr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (W t).im = 0 := by
    obtain ⟨r, _, he⟩ := hWr t (hcl t ht)
    rw [he, ofReal_im]
  have hComp := symmetric_oblique_compare ho hb hint hcl hreal hWd hWc hW1 hWrr
    (fun z hz _ => hWb z hz) (hHd.mono hD) (hHc.mono hDclosed) hH0
    (fun t _ => hHr t) hHbd (hΨd.mono hD) (hΨc.mono hDclosed) hΨ0
    (fun t _ => hΨr t) hΨbd
  rw [hH1, hΨ1, ofReal_re, ofReal_re] at hComp
  have h00 : S.pi00 = (π (0, 0)).toReal := by
    change π.toMeasure.real {(0, 0)} = (π (0, 0)).toReal
    rw [measureReal_def, π.toMeasure_apply_singleton _ (measurableSet_singleton _)]
  have hRatio : S.pi10/S.pi00 ≤ R := by
    rw [h00]
    exact hComp
  have hB := aloha_persistent_rectangle_branch_one P h2 h3
  have hCov : 0 < S.covI2I3 := (prop1_part3_ratio_iff hB S).2.1.mpr (hRatio.trans_lt hR')
  refine ⟨y, hy, hyE, hyuniq, hRatio, hR', hCov, ?_⟩
  intro hp1
  exact (prop1_part3_cov_iff_mu1 hp1 (Or.inl hB) S).1.mpr hCov

open Lean Elab Command in
run_cmd do
  let n := ``symmetric_algebraic_actual_comparison
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
