import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryMonomialBarrier
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierDomainComparison

/-! The strict asymmetric covariance comparison for the actual queue
law follows from a continuous holomorphic weight on its actual contour.
The construction of that weight can be supplied independently. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open Complex MeasureTheory Metric Set

/-- Apply the real-axis barrier directly on the asymmetric kernel
domain, with no smoothness hypothesis on the canonical weight. -/
theorem aloha_asymmetric_covariance_with_weight {P : Params3}
    (hB1 : P.Branch1) (law : ArrivalLaw) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (hA2 : ∀ x : ℂ, ‖x‖ ≤ 1 → complexArrivalPgf A2 x = arrivalPGF law P.lam2 x)
    (hA3 : ∀ y : ℂ, ‖y‖ ≤ 1 → complexArrivalPgf A3 y = arrivalPGF law P.lam3 y)
    (h2 : Integrable (fun n : ℕ => (n : ℝ)) A2.toMeasure)
    (h3 : Integrable (fun n : ℕ => (n : ℝ)) A3.toMeasure)
    (hm2 : (∫ n : ℕ, (n : ℝ) ∂A2.toMeasure) = P.lam2)
    (hm3 : (∫ n : ℕ, (n : ℝ) ∂A3.toMeasure) = P.lam3)
    (hW : ∀ (C : RadialContour) (l r : ℝ),
      0 < l → l < r → r < P.yMax law →
      P.discX law l = 0 → P.discX law r = 0 →
      (∀ y ∈ Ioo 0 (P.yMax law), P.discX law y < 0 ↔ y ∈ Ioo l r) →
      P.xPlusCurve law l = ((-C.inner : ℝ) : ℂ) → P.xPlusCurve law r = (C.outer : ℂ) →
      1 < C.outer → C.outer < P.xEq law →
      frontier C.interiorSet = P.xPlusCurve law '' Icc l r ∪
        (starRingEnd ℂ) '' (P.xPlusCurve law '' Icc l r) →
      ∃ W : ℂ → ℂ,
        DifferentiableOn ℂ W C.interiorSet ∧ ContinuousOn W (closure C.interiorSet) ∧
        (∀ t ∈ Icc (-C.inner) C.outer, (W (t : ℂ)).im = 0) ∧ W 1 = 1 ∧
        (∀ y ∈ Ioo l r, ∃ s : ℝ, 0 < s ∧
          W (P.xPlusCurve law y) = (s : ℂ) * P.bcCoeff (P.xPlusCurve law y) (y : ℂ))) :
    let S := alohaStationaryQuadrantsOfInvariant P π A2 A3 hinv h2 h3 hm2 hm3 (Or.inl hB1)
    0 < S.covI2I3 ∧ (0 < P.p1 → S.mu1 < P.mu1Ind) := by
  let S := alohaStationaryQuadrantsOfInvariant P π A2 A3 hinv h2 h3 hm2 hm3 (Or.inl hB1)
  obtain ⟨l, r, hl, hlr, hr, hDl, hDr, hD, C, hL, hR, hR1, hRE, hphi, hO, hconn,
    _, _, hC, hB, hF⟩ := Params3.lemma1_asymmetric_jordan_domain_with_endpoints hB1 law
  obtain ⟨W, hWd, hWc, hWr, hW1, hWp⟩ := hW C l r hl hlr hr hDl hDr hD hL hR hR1 hRE hF
  let H := stationaryBoundaryGlue P π (Params3.unitKernelSelectedRoot hB1 law)
  obtain ⟨hHd, hHc, _, hHr, hH0, hH1⟩ :=
    aloha_stationary_pole_free_radial_domain hB1 law π A2 A3 hinv hA2 hA3 C hRE hphi
  obtain ⟨hg, hge, heir, hI0, hI1, _, hId, hIc⟩ :=
    Params3.thm2_part1_pole_margin hB1 law hR1 hRE S
  have hbC : closure C.interiorSet ⊆ closedBall 0 C.outer := hC ▸ hB
  have hI (z : ℂ) (hz : z ∈ C.interiorSet) : ‖z‖ < (P.gInd law)⁻¹ :=
    (mem_closedBall_zero_iff.mp (hbC (subset_closure hz))).trans_lt
      ((lt_inv_comm₀ hg (by linarith : 0 < C.outer)).mp (hge.trans heir))
  let g := fun z => W z * (P.H2Ind law z - H z)
  have hgd : DifferentiableOn ℂ g C.interiorSet := hWd.mul ((hId.mono hI).sub hHd)
  have hgc : ContinuousOn g (closure C.interiorSet) :=
    hWc.mul ((hIc.mono (fun z hz => mem_closedBall_zero_iff.mp (hbC hz))).sub hHc)
  have hreal (x : ℂ) (hx : x ∈ closure C.interiorSet) (him : x.im = 0) : (g x).im = 0 := by
    have hxi : x = (x.re : ℂ) := Complex.ext (by simp) (by simpa using him)
    have hxC : x ∈ C.closedSet := hC ▸ hx
    have hxR : x.re ∈ Icc (-C.inner) C.outer := by
      change -C.inner ≤ x.re ∧ x.re ≤ C.outer
      have hnorm := mem_closedBall_zero_iff.mp (hbC hx)
      obtain ⟨hbound, hr⟩ := abs_le.mp (Complex.abs_re_le_norm x)
      refine ⟨?_, hr.trans hnorm⟩
      rcases hxC.2 with hn | ht
      · linarith
      · by_contra! hbad
        have hnr : ‖x‖ = -x.re := by
          conv_lhs => rw [hxi]
          rw [norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [C.inner_pos])]
        have hi : C.inner < ‖x‖ := by rw [hnr]; linarith
        rcases eq_or_lt_of_le hnorm with htop | htop
        · rw [htop, C.threshold_outer] at ht
          linarith [C.inner_pos]
        · have hth := (C.threshold_between _ ⟨hi, htop⟩).1
          rw [hnr, neg_neg] at hth
          rw [hnr] at ht
          exact (not_lt_of_ge ht) hth
    have hHim : (H (x.re : ℂ)).im = 0 := hHr _ hxR
    rw [hxi]
    simp only [g, Complex.mul_im, Complex.sub_im, hWr _ hxR, hHim,
      Params3.thm2_H2Ind_im_ofReal law x.re, sub_self, mul_zero, zero_mul, add_zero]
  have hy1 := hr.trans_le (Params3.yMax_le_one law)
  have hdisc (y : ℝ) (hy : y ∈ Ioo l r) : P.discX law y < 0 :=
    (hD y ⟨hl.trans hy.1, hy.2.trans hr⟩).2 hy
  have hpos (y : ℝ) (hy : y ∈ Ioo l r) : 0 < (g (P.xPlusCurve law y)).im := by
    let x := P.xPlusCurve law y
    have hxF : x ∈ frontier C.interiorSet := by
      rw [hF]
      exact Or.inl ⟨y, ⟨hy.1.le, hy.2.le⟩, rfl⟩
    have hx := (mem_closedBall_zero_iff.mp (hbC (frontier_subset_closure hxF))).trans_lt hRE
    have hlY := hl.trans hy.1
    have hrY := hy.2.trans hy1
    obtain ⟨hxim, hker, _⟩ := Params3.thm2_kernel_upper_arc hB1 law hlY hrY (hdisc y hy)
    have hbc := aloha_stationary_boundaryGlue_oblique_on_upper_arc hB1 law π A2 A3
      hinv hA2 hA3 hlY hrY (hdisc y hy) hx
    have hden := Params3.thm2_part2_denominators_ne (P := P) hB1 (y := y) hxim
    obtain ⟨s, hs, hsW⟩ := hWp y hy
    have hm : 0 < (P.bcCoeff x (y : ℂ) * (P.H2Ind law x - H x)).im := by
      cases law
      · exact (Params3.thm2_part2_bernoulli hB1 S hxim hlY hrY hker (H x) hbc hden.1).2
      · exact (Params3.thm2_part2_geometric hB1 S hxim hlY hrY hker (H x) hbc hden.2).2
    change 0 < (W x * (P.H2Ind law x - H x)).im
    rw [show W x = (s : ℂ) * P.bcCoeff x (y : ℂ) from hsW, mul_assoc, Complex.mul_im]
    simp only [ofReal_re, ofReal_im, zero_mul, add_zero]
    exact mul_pos hs hm
  have hUpper (z : ℂ) (hz : z ∈ frontier C.interiorSet) (hzim : 0 < z.im) :
      0 ≤ (g z).im := by
    rw [hF] at hz
    have upper (y : ℝ) (hy : y ∈ Icc l r) :
        y ∈ Ioo l r ∨ (P.xPlusCurve law y).im = 0 := by
      rcases eq_or_lt_of_le hy.1 with he | he
      · right; rw [← he, hL]; simp
      rcases eq_or_lt_of_le hy.2 with he' | he'
      · right; rw [he', hR]; simp
      · exact Or.inl ⟨he, he'⟩
    rcases hz with ⟨y, hy, rfl⟩ | ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    · rcases upper y hy with hi | hi
      · exact (hpos y hi).le
      · linarith
    rw [Complex.conj_im] at hzim
    rcases upper y hy with hi | hi
    · have h := (Params3.thm2_kernel_upper_arc hB1 law (hl.trans hi.1)
        (hi.2.trans hy1) (hdisc y hi)).1
      exact False.elim (by linarith)
    · linarith
  let m := (l + r) / 2
  have hm : m ∈ Ioo l r := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hstrict : ∃ z ∈ frontier C.interiorSet, 0 < (g z).im := by
    refine ⟨P.xPlusCurve law m, ?_, hpos m hm⟩
    rw [hF]
    exact Or.inl ⟨m, ⟨hm.1.le, hm.2.le⟩, rfl⟩
  have hbounded : Bornology.IsBounded C.interiorSet :=
    isBounded_closedBall.subset (C.interiorSet_subset_closedSet.trans hB)
  have hin (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (t : ℂ) ∈ C.interiorSet :=
    C.pos_real_mem ht.1 (ht.2.trans_lt hR1)
  have hgap := barrier_strict_compare_on_domain hO hbounded hconn.isConnected.isPreconnected
    zero_lt_one hgd hgc (fun t ht => hin t ⟨ht.1.le, ht.2.le⟩)
    (fun t ht => subset_closure (hin t ht)) hreal hUpper hstrict
  have h00 : S.pi00 = (π (0, 0)).toReal := by
    change π.toMeasure.real {(0, 0)} = (π (0, 0)).toReal
    rw [measureReal_def, π.toMeasure_apply_singleton _ (measurableSet_singleton _)]
  have h10 : S.pi10 = π.toMeasure.real alohaQuadrant10 := rfl
  have hH0' : H 0 = 0 := hH0
  have hH1' : H 1 = ((π.toMeasure.real alohaQuadrant10 / (π (0, 0)).toReal : ℝ) : ℂ) := hH1
  simp only [g, ofReal_zero, ofReal_one, hI0, hH0', hW1, hI1, hH1', sub_self, mul_zero,
    zero_re, one_mul, sub_re, ofReal_re] at hgap
  have hrGap : S.pi10 / S.pi00 < P.q2Ind / (P.p2 - P.q2Ind) := by
    rw [h00, h10]
    exact sub_pos.mp hgap
  have hcov := (prop1_part3_ratio_iff hB1 S).2.1.mpr hrGap
  exact ⟨hcov, fun hp => (prop1_part3_cov_iff_mu1 hp (Or.inl hB1) S).1.mpr hcov⟩

open Lean Elab Command in
run_cmd do
  let n := ``aloha_asymmetric_covariance_with_weight
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
