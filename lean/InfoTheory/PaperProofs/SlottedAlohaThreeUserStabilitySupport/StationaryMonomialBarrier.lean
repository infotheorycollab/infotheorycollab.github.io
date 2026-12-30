import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.MonomialBarrierOnArc
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryAsymmetricPoleFree

/-! The exact monomial theorem on the actual asymmetric contour and the
continued PGF of an invariant two-queue slot law. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open Complex MeasureTheory Metric Set

/-- All three parts of the universal super-barrier theorem on the actual
ordered upper kernel arc, including the pure-Dirichlet specialization. -/
theorem aloha_asymmetric_stationary_monomial_barrier {P : Params3}
    (hB1 : P.Branch1) (law : ArrivalLaw) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (hA2 : ∀ x : ℂ, ‖x‖ ≤ 1 → complexArrivalPgf A2 x = arrivalPGF law P.lam2 x)
    (hA3 : ∀ y : ℂ, ‖y‖ ≤ 1 → complexArrivalPgf A3 y = arrivalPGF law P.lam3 y)
    (h2 : Integrable (fun n : ℕ => (n : ℝ)) A2.toMeasure)
    (h3 : Integrable (fun n : ℕ => (n : ℝ)) A3.toMeasure)
    (hm2 : (∫ n : ℕ, (n : ℝ) ∂A2.toMeasure) = P.lam2)
    (hm3 : (∫ n : ℕ, (n : ℝ) ∂A3.toMeasure) = P.lam3) :
    ∃ l r : ℝ, 0 < l ∧ l < r ∧ r < P.yMax law ∧
      P.discX law l = 0 ∧ P.discX law r = 0 ∧
      (∀ y ∈ Ioo 0 (P.yMax law), P.discX law y < 0 ↔ y ∈ Ioo l r) ∧
      ∃ C : RadialContour, P.xPlusCurve law l = ((-C.inner : ℝ) : ℂ) ∧
        P.xPlusCurve law r = (C.outer : ℂ) ∧
        closure C.interiorSet ⊆ closedBall 0 C.outer ∧
        frontier C.interiorSet = P.xPlusCurve law '' Icc l r ∪
          (starRingEnd ℂ) '' (P.xPlusCurve law '' Icc l r) ∧
        (let S := alohaStationaryQuadrantsOfInvariant P π A2 A3 hinv h2 h3 hm2 hm3 (Or.inl hB1)
         let H := stationaryBoundaryGlue P π (Params3.unitKernelSelectedRoot hB1 law)
         0 < P.gInd law ∧ P.gInd law < (P.xEq law)⁻¹ ∧ (P.xEq law)⁻¹ < C.outer⁻¹ ∧
         P.H2Ind law 0 = 0 ∧ P.H2Ind law 1 = ((P.q2Ind / (P.p2 - P.q2Ind) : ℝ) : ℂ) ∧
         closure C.interiorSet ⊆ {z : ℂ | ‖z‖ < (P.gInd law)⁻¹} ∧
         DifferentiableOn ℂ (P.H2Ind law) {z : ℂ | ‖z‖ < (P.gInd law)⁻¹} ∧
         (∀ a ∈ Icc (-C.inner) C.outer, (P.H2Ind law a).im = 0) ∧
         (∀ y ∈ Ioo l r,
          let x := P.xPlusCurve law y
          let H2hat := H x
          let u := x⁻¹ - 1
          let v := y⁻¹ - 1
          let DenB := ((P.c : ℂ) * (v : ℂ) - (P.s2 : ℂ) * u) *
            (((P.p2 - P.q2Ind : ℝ) : ℂ) + ((P.p2 * (1 - P.lam2) : ℝ) : ℂ) * u)
          let DenG := ((P.c : ℂ) * (v : ℂ) - (P.s2 : ℂ) * u) *
            (((P.p2 - P.q2Ind : ℝ) : ℂ) + (P.p2 : ℂ) * u)
          let common := P.q1 ^ 2 * P.p2 ^ 2 * P.p3 * P.q2Ind * P.q3Ind * (1 - P.q2Ind)
          (P.bcCoeff x (y : ℂ) * (P.H2Ind law x - H2hat)).im =
            (match law with
            | .bernoulli =>
              common * (2 - P.q1 * (1 - P.q2Ind * P.q3Ind)) /
                (Complex.normSq x * (1 + (1 - P.lam3) * v) * Complex.normSq DenB) * v ^ 2 * x.im
            | .geometric =>
              common * (2 - P.q1 * (1 - P.q2Ind) * (1 - P.q3Ind)) /
                (Complex.normSq x * (1 + v) * Complex.normSq DenG) * v ^ 2 * x.im) ∧
          0 < (P.bcCoeff x (y : ℂ) * (P.H2Ind law x - H2hat)).im) ∧
         (P.p2 + P.p3 = 1 →
          S.pi00 = (P.p2 - P.q2Ind) * (P.p3 - P.q3Ind) / (P.p2 * P.p3) ∧
          (∀ y ∈ Icc l r, P.bcCoeff (P.xPlusCurve law y) y =
            (((1 - P.p2) / P.p2 : ℝ) : ℂ)) ∧
          (∀ y ∈ Ioo l r, law = .bernoulli →
           let x := P.xPlusCurve law y
           let H2hat := H x
           let v := y⁻¹ - 1
           let Dv := (1 + (1 - P.lam3) * v) / v * P.coeffA .bernoulli y *
             Complex.normSq ((((1 - P.p2) * v + P.p2 : ℝ) : ℂ) * x - (P.p2 : ℂ))
           (P.H2Ind .bernoulli x - H2hat).im =
             (P.p2 * P.q1 * P.q2Ind * P.q3Ind * (1 - P.q2Ind) *
                (2 - P.q1 * (1 - P.q2Ind * P.q3Ind))) /
             ((1 - P.lam2) * Dv * Complex.normSq ((1 : ℂ) - (P.gInd .bernoulli : ℂ) * x)) *
             v * x.im ∧
           0 < (P.H2Ind .bernoulli x - H2hat).im) ∧
          (∀ y ∈ Ioo l r, law = .bernoulli →
           let x := P.xPlusCurve law y
           let v := y⁻¹ - 1
           0 < (1 + (1 - P.lam3) * v) / v * P.coeffA .bernoulli y *
             Complex.normSq ((((1 - P.p2) * v + P.p2 : ℝ) : ℂ) * x - (P.p2 : ℂ))))) := by
  obtain ⟨l, r, hl, hlr, hr, hDl, hDr, hneg, C, hL, hR, hR1, hRE, _, _, _, _, _, hC, hB, hF⟩ :=
    Params3.lemma1_asymmetric_jordan_domain_with_endpoints hB1 law
  let S := alohaStationaryQuadrantsOfInvariant P π A2 A3 hinv h2 h3 hm2 hm3 (Or.inl hB1)
  let H := stationaryBoundaryGlue P π (Params3.unitKernelSelectedRoot hB1 law)
  have hy1 : r < 1 := hr.trans_le (Params3.yMax_le_one law)
  have hD (y : ℝ) (hy : y ∈ Ioo l r) : P.discX law y < 0 :=
    (hneg y ⟨hl.trans hy.1, hy.2.trans hr⟩).2 hy
  have hnorm (y : ℝ) (hy : y ∈ Icc l r) : ‖P.xPlusCurve law y‖ ≤ C.outer := by
    have hf : P.xPlusCurve law y ∈ frontier C.interiorSet := by
      rw [hF]
      exact Or.inl ⟨y, hy, rfl⟩
    exact mem_closedBall_zero_iff.mp (hB (hC ▸ frontier_subset_closure hf))
  obtain ⟨hg, hge, heir, hzero, hone, _, hhol, _⟩ :=
    Params3.thm2_part1_pole_margin hB1 law hR1 hRE S
  refine ⟨l, r, hl, hlr, hr, hDl, hDr, hneg, C, hL, hR, hC ▸ hB, hF,
    hg, hge, heir, hzero, hone, ?_, hhol, fun a _ => Params3.thm2_H2Ind_im_ofReal law a, ?_, ?_⟩
  · intro z hz
    have hzB := mem_closedBall_zero_iff.mp (hB (hC ▸ hz))
    exact hzB.trans_lt ((lt_inv_comm₀ hg (by linarith : 0 < C.outer)).mp (hge.trans heir))
  · intro y hy
    obtain ⟨hxim, hR, _⟩ := Params3.thm2_kernel_upper_arc hB1 law
      (hl.trans hy.1) (hy.2.trans hy1) (hD y hy)
    have hbc := aloha_stationary_boundaryGlue_oblique_on_upper_arc hB1 law π A2 A3
      hinv hA2 hA3 (hl.trans hy.1) (hy.2.trans hy1) (hD y hy)
      ((hnorm y ⟨hy.1.le, hy.2.le⟩).trans_lt hRE)
    have hden := Params3.thm2_part2_denominators_ne (P := P) hB1 (y := y) hxim
    cases law
    · exact Params3.thm2_part2_bernoulli hB1 S hxim (hl.trans hy.1) (hy.2.trans hy1)
        hR (H _) hbc hden.1
    · exact Params3.thm2_part2_geometric hB1 S hxim (hl.trans hy.1) (hy.2.trans hy1)
        hR (H _) hbc hden.2
  · intro hanti
    have ha := Params3.thm2_part3_antidiagonal hB1 S hanti
    refine ⟨ha.2, ?_, ?_, ?_⟩
    · intro y hy
      apply ha.1
      have hreal {a : ℝ} (hu : a⁻¹ - 1 < 0) :
          (P.c : ℂ) * ((y : ℂ)⁻¹ - 1) - (P.s2 : ℂ) * ((a : ℂ)⁻¹ - 1) ≠ 0 := by
        have hv := sub_pos.mpr ((one_lt_inv₀ (hl.trans_le hy.1)).mpr (hy.2.trans_lt hy1))
        have hd := sub_pos.mpr
          ((mul_neg_of_pos_of_neg P.s2_pos hu).trans (mul_pos P.c_pos hv))
        exact_mod_cast hd.ne'
      rcases eq_or_lt_of_le hy.1 with heq | hlt
      · rw [← heq, hL]
        simpa only [← heq] using hreal (a := -C.inner)
          (by linarith [inv_lt_zero.mpr (neg_neg_of_pos C.inner_pos)])
      rcases eq_or_lt_of_le hy.2 with heq | hlt'
      · rw [heq, hR]
        simpa only [heq] using hreal
          (sub_neg.mpr ((inv_lt_one₀ (by linarith : 0 < C.outer)).mpr hR1))
      have hxim := (Params3.thm2_kernel_upper_arc hB1 law (hl.trans hlt)
        (hlt'.trans hy1) (hD y ⟨hlt, hlt'⟩)).1
      convert (P.cv_sub_s2u_im_pos (P.xPlusCurve law y) (y := y) hxim).2.2 using 1 <;> push_cast <;> rfl
    · intro y hy hLaw
      subst law
      obtain ⟨hxim, hR, hsq⟩ := Params3.thm2_kernel_upper_arc hB1 .bernoulli
        (hl.trans hy.1) (hy.2.trans hy1) (hD y hy)
      have hbc := aloha_stationary_boundaryGlue_oblique_on_upper_arc hB1 .bernoulli π A2 A3
        hinv hA2 hA3 (hl.trans hy.1) (hy.2.trans hy1) (hD y hy)
        ((hnorm y ⟨hy.1.le, hy.2.le⟩).trans_lt hRE)
      exact Params3.thm2_part3_antidiagonal_bernoulli hB1 S hanti hxim (hl.trans hy.1)
        (hy.2.trans hy1) hR hsq (H _) hbc
        (Params3.thm2_part2_denominators_ne (P := P) hB1 (y := y) hxim).1
    · intro y hy hLaw
      subst law
      have hxim := (Params3.thm2_kernel_upper_arc hB1 .bernoulli
        (hl.trans hy.1) (hy.2.trans hy1) (hD y hy)).1
      exact Params3.thm2_part3_antidiagonal_D_pos hB1 hxim (hl.trans hy.1) (hy.2.trans hy1)

open Lean Elab Command in
run_cmd do
  let n := ``aloha_asymmetric_stationary_monomial_barrier
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
