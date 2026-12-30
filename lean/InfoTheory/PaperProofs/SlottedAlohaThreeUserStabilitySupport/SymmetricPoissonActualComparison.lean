import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricPoissonActualBoundary
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierAnalyticContourWeight
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricObliqueComparison
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricStationaryBarrierFunctions

/-! The contour comparison bounds the actual stationary Poisson quadrant ratio. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

open Complex MeasureTheory Metric Set

theorem symmetric_poisson_canonical_barrier_compare (P : Params3)
    (hp : P.p3 = P.p2) (hl : P.lam3 = P.lam2) (hs2 : P.lam2 < P.s2)
    (hs3 : P.lam3 < P.s3) {y : ℝ} (hy : 1 < y)
    (hroot : (P.lam2/(P.s2*(1-P.lam2)))*y^2 +
      (2*P.p2-1)*(P.lam2/(P.s2*(1-P.lam2)))*(P.lam2/(P.s2-P.lam2))*y -
        P.lam2/(P.s2-P.lam2) = 0) :
    let π := alohaCanonicalStationaryLaw P alohaPoissonFamily alohaPoissonFamily hs2 hs3
    π.toMeasure.real alohaQuadrant10 / (π (0, 0)).toReal ≤
      (1-P.p2)*(P.lam2/(P.s2*(1-P.lam2)))*y := by
  let Y := symmetricPoissonGraphHeight P.lam2 P.s2
  let Ω := symmetricGraphDomain Y
  let π := alohaCanonicalStationaryLaw P alohaPoissonFamily alohaPoissonFamily hs2 hs3
  let H := stationaryNormalizedBoundary π
  let R := (1-P.p2)*(P.lam2/(P.s2*(1-P.lam2)))*y
  let g := 1-1/y
  let Ψ := symmetricBarrierPsi R g
  have hl1 : P.lam2 < 1 := by linarith [P.s2_add_s3_lt_one, P.s3_pos]
  obtain ⟨hY, hY0, hY1, hYpos, ho, hsim, hi, hc, _⟩ :=
    symmetric_poisson_graph_domain P.hlam2_pos hs2 hl1.le
  have hbc : closure Ω ⊆ closedBall (0 : ℂ) 1 := by
    intro z hz
    rw [mem_closedBall, dist_zero_right]
    exact symmetric_poisson_graph_closure_norm_le_one P.hlam2_pos hs2 hl1.le hz
  have hsub : Ω ⊆ closedBall (0 : ℂ) 1 := subset_closure.trans hbc
  have hb : Bornology.IsBounded Ω := isBounded_closedBall.subset hsub
  have hbd : Ω ⊆ ball (0 : ℂ) 1 := by
    rw [← interior_closedBall (0 : ℂ) one_ne_zero]
    exact interior_maximal hsub ho
  have hreal : ∀ z ∈ closure Ω, z.im = 0 → z.re ∈ Icc (0 : ℝ) 1 := by
    rw [symmetricGraphDomain_closure Y hY hY0 hY1 hYpos]
    exact fun _ hz _ => hz.1
  have hcharts := symmetric_poisson_graph_straightening P.hlam2_pos hs2 hl1.le
  have hcoeff := symmetric_poisson_oblique_coeff_analytic P.hlam2_pos hs2 hl1.le P.p2
  obtain ⟨W, hWd, _, hWc, _, hW1, hWreal, hWboundary⟩ :=
    barrier_analytic_contour_weight (Ω := Ω) ho hsim hb (symmetricGraphDomain_conj Y)
      (hi (1/2) (by norm_num)) (hc 1 ⟨zero_le_one, le_rfl⟩) hcharts
      (c := symmetricPoissonObliqueCoefficient P.p2)
      (fun z _ => by rw [symmetric_poisson_oblique_coeff_re]; exact zero_lt_one)
      (fun z _ => symmetric_poisson_oblique_coeff_conj P.p2 z) hcoeff
  have hWr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (W t).im = 0 := by
    obtain ⟨a, _, ha⟩ := hWreal t (hc t ht)
    rw [ha, Complex.ofReal_im]
  have hWb (z : ℂ) (hz : z ∈ frontier Ω) (_ : 0 < z.im) : ∃ a : ℝ, 0 < a ∧
      W z = (a : ℂ) * (1 + (((2*P.p2-1)*symmetricPoissonBoundaryKappa z : ℝ) : ℂ)*I) :=
    hWboundary z hz
  have hr : 0 < P.q1*P.p2 := mul_pos P.q1_pos P.hp2_pos
  have hrp : P.q1*P.p2 ≤ P.p2 := mul_le_of_le_one_left P.hp2_pos.le P.q1_le_one
  have hs : P.s2 = (P.q1*P.p2)*(1-P.p2) := by simp only [Params3.s2, hp]
  have hy0 := zero_lt_one.trans hy
  have hg0 : 0 ≤ g := sub_nonneg.mpr ((div_le_one hy0).2 hy.le)
  have hg1 : g < 1 := sub_lt_self _ (one_div_pos.mpr hy0)
  obtain ⟨hHd, hHc, hH0, hHr, hH1⟩ := symmetric_stationary_boundary_functions π
  obtain ⟨hΨd, hΨc, hΨ0, hΨr, hΨ1⟩ := symmetric_rational_barrier_functions R g hg0 hg1
  have hcmp : (H 1).re ≤ (Ψ 1).re := symmetric_oblique_compare (Ω := Ω)
    ho hb hi hc hreal hWd hWc hW1 hWr hWb (hHd.mono hbd) (hHc.mono hbc)
    hH0 (fun t _ => hHr t)
    (fun z hz hzi => symmetric_poisson_canonical_frontier_oblique P hp hl hs2 hs3 hz hzi)
    (hΨd.mono hbd) (hΨc.mono hbc) hΨ0 (fun t _ => hΨr t)
    (fun z hz hzi => symmetric_poisson_frontier_barrier P.hp2_pos P.hp2_lt hr hrp hs
      P.hlam2_pos hs2 hl1 hy hroot hz hzi)
  change (stationaryNormalizedBoundary π 1).re ≤ (symmetricBarrierPsi R g 1).re at hcmp
  rw [hH1, hΨ1, Complex.ofReal_re, Complex.ofReal_re] at hcmp
  exact hcmp

open Lean Elab Command in
run_cmd do
  let n := ``symmetric_poisson_canonical_barrier_compare
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
