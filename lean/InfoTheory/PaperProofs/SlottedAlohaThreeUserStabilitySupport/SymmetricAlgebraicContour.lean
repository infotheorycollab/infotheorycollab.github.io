import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricAlgebraicGraphDomain
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricAlgebraicCoefficientExtension
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricGraphExterior
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierAnalyticContourWeight

/-! The actual symmetric algebraic graph has the reflected kernel
frontier and admits the prescribed canonical weight. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open Complex Filter Metric Set Params3
open scoped Topology

theorem symmetric_algebraic_actual_contour (law : ArrivalLaw) {lam s p : ℝ}
    (hl : 0 < lam) (hls : lam < s) (hs : s ≤ 1/4) :
    ∃ Y : ℝ → ℝ,
      Continuous Y ∧ Y 0 = 0 ∧ Y 1 = 0 ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, 0 < Y x) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, Y x^2 + x^2 < x) ∧
      (∀ z ∈ frontier (symmetricGraphDomain Y), 0 < z.im →
        ∃ u ∈ Ioo 0 (symmetricAlgebraicArcEndpoint law lam s),
          symmetricAlgebraicArcPoint law lam s u = z) ∧
      ∃ W : ℂ → ℂ,
        DifferentiableOn ℂ W (symmetricGraphDomain Y) ∧
        ContDiffOn ℝ ⊤ W (closure (symmetricGraphDomain Y)) ∧
        ContinuousOn W (closure (symmetricGraphDomain Y)) ∧
        (∀ z ∈ closure (symmetricGraphDomain Y), W z ≠ 0) ∧ W 1 = 1 ∧
        (∀ t : ℝ, (t : ℂ) ∈ closure (symmetricGraphDomain Y) →
          ∃ r : ℝ, 0 < r ∧ W t = r) ∧
        (∀ z ∈ frontier (symmetricGraphDomain Y), ∃ r : ℝ, 0 < r ∧
          W z = (r : ℂ) * (1 + (((2*p-1)*symmetricAlgebraicBoundaryKappa z : ℝ) : ℂ)*I)) := by
  let K := symmetricAlgebraicArcEndpoint law lam s
  let Z := symmetricAlgebraicArcPoint law lam s
  obtain ⟨Y, hY, hY0, hY1, hYp, hcurve, hsurj, hcap⟩ :=
    symmetric_algebraic_graph_domain law hl hls hs
  let Ω := symmetricGraphDomain Y
  have hfront := symmetricGraphDomain_frontier Y hY hY0 hY1 hYp
  have hclose := symmetricGraphDomain_closure Y hY hY0 hY1 hYp
  have hK := symmetric_algebraic_arc_endpoint_pos law hl hls hs
  have hZ0 : Z 0 = 1 := symmetric_algebraic_arc_at_one law hl hls hs
  have hZK : Z K = 0 := symmetric_algebraic_arc_at_zero law hl hls hs
  have hnonneg (u : ℝ) : 0 ≤ (Z u).im := Real.sqrt_nonneg _
  have hrange (u : ℝ) (hu : u ∈ Icc 0 K) : (Z u).re ∈ Icc (0 : ℝ) 1 := by
    have hm := (symmetric_algebraic_arc_real_strictAnti law hl hls hs).antitoneOn
    have hu0 := hm (left_mem_Icc.mpr hK.le) hu hu.1
    have huK := hm hu (right_mem_Icc.mpr hK.le) hu.2
    change (Z u).re ≤ (Z 0).re at hu0
    change (Z K).re ≤ (Z u).re at huK
    rw [hZ0, one_re] at hu0
    rw [hZK, zero_re] at huK
    exact ⟨huK, hu0⟩
  have hXF : frontier Ω = symmetricAlgebraicReflectedBoundary law lam s := by
    change frontier (symmetricGraphDomain Y) = _
    rw [hfront]
    ext z
    constructor
    · intro hz
      obtain ⟨u, hu, hx⟩ := hsurj z.re hz.1
      have hx' : (Z u).re = z.re := hx
      have hy : (Z u).im = Y (Z u).re := (hcurve u hu).symm
      rw [hx'] at hy
      have he : (Z u).im = |z.im| := hy.trans hz.2.symm
      by_cases hz0 : 0 ≤ z.im
      · exact Or.inl ⟨u, hu, Complex.ext hx' (he.trans (abs_of_nonneg hz0))⟩
      · exact Or.inr ⟨Z u, ⟨u, hu, rfl⟩, Complex.ext (by simpa only [conj_re] using hx') (by
          rw [conj_im, he, abs_of_neg (lt_of_not_ge hz0), neg_neg])⟩
    · rintro (⟨u, hu, rfl⟩ | ⟨_, ⟨u, hu, rfl⟩, rfl⟩)
      · exact ⟨hrange u hu, by rw [abs_of_nonneg (hnonneg u)]; exact (hcurve u hu).symm⟩
      · exact ⟨by simpa only [conj_re] using hrange u hu, by
          rw [conj_re, conj_im, abs_neg, abs_of_nonneg (hnonneg u)]
          exact (hcurve u hu).symm⟩
  have hupper (z : ℂ) (hz : z ∈ frontier Ω) (hi : 0 < z.im) :
      ∃ u ∈ Ioo 0 K, Z u = z := by
    rw [hXF] at hz
    rcases hz with ⟨u, hu, he⟩ | ⟨_, ⟨u, _, rfl⟩, rfl⟩
    · change Z u = z at he
      have hu0 : 0 < u := lt_of_le_of_ne hu.1 (by
        intro h
        rw [← h, hZ0] at he
        rw [← he, one_im] at hi
        exact (lt_irrefl 0) hi)
      have huK : u < K := lt_of_le_of_ne hu.2 (by
        intro h
        rw [h, hZK] at he
        rw [← he, zero_im] at hi
        exact (lt_irrefl 0) hi)
      exact ⟨u, ⟨hu0, huK⟩, he⟩
    · simp only [conj_im, neg_pos] at hi
      exact ((hnonneg u).not_gt hi).elim
  refine ⟨Y, hY, hY0, hY1, hYp, hcap, hupper, ?_⟩
  have ho := symmetricGraphDomain_open Y hY
  have hsimp := symmetricGraphDomain_simplyConnected Y hY hYp
  have hsym := symmetricGraphDomain_conj Y
  have hbounded := isBounded_ball.subset (symmetric_graph_closed_unit_disk hYp hcap).1
  have hb0 : (((1/2 : ℝ) : ℂ)) ∈ Ω := by
    have hx : (1/2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    exact ⟨by simpa only [ofReal_re] using hx, by
      simpa only [ofReal_re, ofReal_im, abs_zero] using hYp _ hx⟩
  have hb1 : (1 : ℂ) ∈ closure Ω := by
    change (1 : ℂ) ∈ closure (symmetricGraphDomain Y)
    rw [hclose]
    exact ⟨by norm_num, by simp [hY1]⟩
  have hcharts (z : ℂ) (hz : z ∈ frontier Ω) : Nonempty (HolomorphicBoundaryStraightening Ω z) := by
    have h := symmetric_algebraic_holomorphic_boundary_parameters law hl hls hs z (hXF ▸ hz)
    rw [← hXF] at h
    obtain ⟨q⟩ := h
    exact q.straighten ho hz (symmetric_graph_frontier_exterior hY hY0 hY1 hYp hz)
  let c := fun z : ℂ => 1 + (((2*p-1)*symmetricAlgebraicBoundaryKappa z : ℝ) : ℂ)*I
  have hPos (z : ℂ) : 0 < (c z).re := by simp [c, Complex.mul_re]
  have hConj (z : ℂ) : c (starRingEnd ℂ z) = starRingEnd ℂ (c z) := by
    simp only [c, symmetric_algebraic_boundary_kappa_reflect]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, mul_neg]
  have hExt (z : ℂ) (hz : z ∈ frontier Ω) : ∃ D : ℂ → ℂ,
      AnalyticAt ℂ D z ∧ D =ᶠ[𝓝[frontier Ω] z] c := by
    obtain ⟨D, hDa, hDe⟩ :=
      symmetric_algebraic_boundary_kappa_holomorphic law hl hls hs z (hXF ▸ hz)
    rw [← hXF] at hDe
    refine ⟨fun w => 1 + ((2*p-1 : ℝ) : ℂ)*D w*I, ?_, ?_⟩
    · exact analyticAt_const.add ((analyticAt_const.mul hDa).mul analyticAt_const)
    · filter_upwards [eventually_nhdsWithin_iff.mpr hDe] with w hw
      simp [c, hw, ofReal_mul, mul_assoc]
  exact barrier_analytic_contour_weight ho hsimp hbounded hsym hb0 (by simpa using hb1)
    hcharts (fun z _ => hPos z) (fun z _ => hConj z) hExt

open Lean Elab Command in
run_cmd do
  let n := ``symmetric_algebraic_actual_contour
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
