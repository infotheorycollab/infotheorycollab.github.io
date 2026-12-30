import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierSmoothSymmetricChart
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierTransportDiskWeight
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierWeightReflection
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveCoefficientData
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveDiskPhase

/-! The smooth canonical weight on the actual asymmetric kernel domain. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3

noncomputable section

open Complex Filter Metric Set
open scoped Topology

theorem aloha_asymmetric_canonical_weight {P : Params3}
    (hB1 : P.Branch1) (law : ArrivalLaw) (C : RadialContour) {l r : ℝ}
    (hl : 0 < l) (hlr : l < r) (hr : r < P.yMax law)
    (hDl : P.discX law l = 0) (hDr : P.discX law r = 0)
    (hD : ∀ y ∈ Ioo 0 (P.yMax law), P.discX law y < 0 ↔ y ∈ Ioo l r)
    (hL : P.xPlusCurve law l = ((-C.inner : ℝ) : ℂ))
    (hR : P.xPlusCurve law r = (C.outer : ℂ)) (hR1 : 1 < C.outer)
    (hF : frontier C.interiorSet = P.xPlusCurve law '' Icc l r ∪
      (starRingEnd ℂ) '' (P.xPlusCurve law '' Icc l r))
    (hlocal : ∀ x ∈ frontier C.interiorSet,
      Nonempty (HolomorphicBoundaryStraightening C.interiorSet x)) :
    let c := P.radialBoundaryCoefficient law
    (∀ x ∈ frontier C.interiorSet, 0 < (c x).re) ∧
    ∃ W : ℂ → ℂ,
      DifferentiableOn ℂ W C.interiorSet ∧ ContDiffOn ℝ ⊤ W (closure C.interiorSet) ∧
      ContinuousOn W (closure C.interiorSet) ∧
      (∀ x ∈ closure C.interiorSet, W x ≠ 0) ∧ W 1 = 1 ∧
      (∀ t : ℝ, (t : ℂ) ∈ closure C.interiorSet → ∃ s : ℝ, 0 < s ∧ W t = s) ∧
      (∀ y ∈ Icc l r, ∃ s : ℝ, 0 < s ∧
        W (P.xPlusCurve law y) = (s : ℂ) * P.bcCoeff (P.xPlusCurve law y) (y : ℂ)) := by
  let Ω := C.interiorSet
  let c := P.radialBoundaryCoefficient law
  have hdata := asymmetric_radial_coefficient_data hB1 law C hl hlr hr hDl hDr hD hL hR hR1 hF
  have hcPos (x : ℂ) (hx : x ∈ frontier Ω) : 0 < (c x).re := by
    obtain ⟨y, hy, hp, hy0, hA, he, hc, hcp, hd⟩ := hdata x hx
    exact hcp
  have hb : Bornology.IsBounded Ω := isBounded_closedBall.subset
    (C.interiorSet_subset_closedSet.trans C.closedSet_subset_closedBall)
  have hsym : MapsTo (starRingEnd ℂ) Ω Ω := by
    intro x hx
    simpa only [Ω, RadialContour.interiorSet, mem_setOf_eq, Complex.norm_conj, Complex.conj_re] using hx
  have hhalf : (((1 / 2 : ℝ) : ℂ)) ∈ Ω :=
    C.pos_real_mem (by norm_num) ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans_lt hR1)
  obtain ⟨G, F, _, hFd, hFopen, hFclosed, hFbd, hGbd, _, _, hGF, _, _, hFc, _, _, _,
    hFs, hGs, hGlocal⟩ := barrier_smooth_symmetric_chart C.interiorSet_open
      C.interiorSet_simplyConnected hb hsym hhalf hlocal
  have hrad (w : ℂ) (hw : w ∈ sphere (0 : ℂ) 1) : ∃ y : ℝ,
      0 < Complex.normSq (G w) ∧ 0 < y ∧ P.coeffA law y ≠ 0 ∧
      Complex.normSq (G w) = P.coeffC law y / P.coeffA law y ∧
      (P.c : ℂ) * ((y : ℂ)⁻¹ - 1) - (P.s2 : ℂ) * ((G w)⁻¹ - 1) ≠ 0 := by
    obtain ⟨y, _, hN, hy, hA, he, _, _, hd⟩ := hdata (G w) (hGbd hw)
    exact ⟨y, hN, hy, hA, he, hd⟩
  have hGlocal' (w : ℂ) (hw : w ∈ sphere (0 : ℂ) 1) : ∃ U : ℂ → ℂ,
      AnalyticAt ℂ U w ∧ U =ᶠ[𝓝[closedBall (0 : ℂ) 1] w] G :=
    hGlocal w (sphere_subset_closedBall hw)
  have hPhase := P.curve_disk_phase_smooth law
    (fun w hw => hcPos (G w) (hGbd hw)) hGlocal' hrad
  have h1 : (1 : ℂ) ∈ closure Ω :=
    subset_closure (by simpa using C.pos_real_mem (zero_le_one : (0 : ℝ) ≤ 1) hR1)
  obtain ⟨W, hWd, hWc, hW0, hW1, hWr, hWp⟩ :=
    barrier_transport_disk_weight hFd hFc.continuousOn hFopen.mapsTo hFclosed.mapsTo hFbd hGbd hGF
      (fun w hw => hGs w (sphere_subset_closedBall hw))
      (fun x _ => P.radial_boundary_coefficient_conj law x) hcPos
      (barrier_real_chart_on_closure hFs) (a := 1) (by simpa using h1) hPhase
  refine ⟨hcPos, W, hWd, ?_, hWc, hW0, by simpa using hW1, hWr, ?_⟩
  · intro x hx
    by_cases hxΩ : x ∈ Ω
    · have hA := hWd.analyticOnNhd C.interiorSet_open x hxΩ
      exact hA.contDiffAt.restrict_scalars ℝ |>.contDiffWithinAt
    · have hxF : x ∈ frontier Ω := ⟨hx, fun hz => hxΩ (interior_subset hz)⟩
      obtain ⟨p⟩ := hlocal x hxF
      obtain ⟨y, _, hN, hy, hA, he, hc, hPos, hd⟩ := hdata x hxF
      have hpa := p.analytic 0 (mem_ball_self p.radius_pos)
      have hcoef := P.curve_analytic_coefficient_along_chart law (t := 0) (G := p.f)
        (by simpa only [ofReal_zero] using hpa)
        (by simpa only [ofReal_zero, p.value] using hN) hy hA
        (by simpa only [ofReal_zero, p.value] using he)
        (by simpa only [ofReal_zero, p.value] using hd)
      obtain ⟨D, hDa, hDx, hDe⟩ := hcoef
      have hdA : AnalyticAt ℂ D 0 := by simpa only [ofReal_zero] using hDa
      have hval : D 0 = c x := by simpa only [ofReal_zero, p.value, c] using hDe 0
      have hd0 : D 0 ≠ 0 := by
        rw [hval]
        intro hzero
        change 0 < (c x).re at hPos
        simpa [hzero] using hPos
      have hDe' : ∀ᶠ w in 𝓝 (0 : ℂ), w.im = 0 → D w = c (p.f w) :=
        Eventually.of_forall fun w hw => by
          have hrw : (w.re : ℂ) = w := Complex.ext (by simp) (by simp [hw])
          simpa only [hrw] using hDe w.re
      obtain ⟨W', hWA, hWE⟩ := p.extend_weight hWd hWc hWp hdA hd0 hDe'
      have hdiff : ContDiffAt ℝ ⊤ W' x := hWA.contDiffAt.restrict_scalars ℝ
      exact hdiff.contDiffWithinAt.congr_of_eventuallyEq hWE.symm
        (Filter.Eventually.self_of_nhdsWithin (p := fun z => W z = W' z) hWE.symm hx)
  · intro y hy
    have hx : P.xPlusCurve law y ∈ frontier Ω := by
      rw [hF]
      exact Or.inl ⟨y, hy, rfl⟩
    obtain ⟨s, hs, he⟩ := hWp _ hx
    obtain ⟨u, hu, _, _, _, _, hEq, _, _⟩ := hdata _ hx
    have hy0 := hl.trans_le hy.1
    have hy1 := hy.2.trans (hr.le.trans (yMax_le_one law))
    have hA := P.coeffA_pos_of_mem_Ioc law hy0 hy1
    have hn : P.discX law y ≤ 0 := by
      rcases eq_or_lt_of_le hy.1 with h | h
      · rw [← h, hDl]
      rcases eq_or_lt_of_le hy.2 with h' | h'
      · rw [h', hDr]
      exact ((hD y ⟨hl.trans h, h'.trans hr⟩).mpr ⟨h, h'⟩).le
    have hN : 0 < Complex.normSq (P.xPlusCurve law y) := by
      have hxb := C.frontier_interiorSet_eq ▸ hx
      rw [Complex.normSq_eq_norm_sq]
      exact sq_pos_of_pos (C.inner_pos.trans_le hxb.1.1)
    have heq := radial_boundary_coefficient_at_parameter P law hN hy0 hA.ne'
      (P.xPlusCurve_normSq law hA hn)
    exact ⟨s, hs, he.trans (congrArg (fun z : ℂ => (s : ℂ) * z) heq)⟩

open Lean Elab Command in
run_cmd do
  let n := ``aloha_asymmetric_canonical_weight
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3
