import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveDualBranches
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveEndpointCharts
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveRadialSimplyConnected
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryPoleFreeDomain

/-! The two parts of the asymmetric curve geometry lemma, with the unit
root given by the cleared kernel equation on the entire unit circle. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3

noncomputable section

open Complex Filter Metric Set
open scoped Topology

variable {P : Params3}

private theorem dual_roots_exact (hB1 : P.Branch1) (law : ArrivalLaw)
    {x : ℝ} (hx : x ∈ Ioo 1 (P.xEq law)) :
    let q := fun y : ℝ => P.coeffAy law x * y ^ 2 + P.coeffBy law x * y + P.coeffCy law x
    ∃ u ∈ Ioo (0 : ℝ) 1, ∃ v ∈ Ioi (1 : ℝ), ∀ y : ℝ, q y = 0 ↔ y = u ∨ y = v := by
  obtain ⟨ha, _, _, _, ⟨u, hu, hqu⟩, ⟨v, hv, hqv⟩⟩ :=
    lemma1_dual_roots_on_Ioo hB1 law hx.1 hx.2
  let A := P.coeffAy law x
  let B := P.coeffBy law x
  let C := P.coeffCy law x
  change A * u ^ 2 + B * u + C = 0 at hqu
  change A * v ^ 2 + B * v + C = 0 at hqv
  have hb : A * (u + v) + B = 0 := by
    apply (mul_eq_zero.mp (show (u - v) * (A * (u + v) + B) = 0 by
      linear_combination hqu - hqv)).resolve_left
    exact sub_ne_zero.mpr (hu.2.trans hv).ne
  have hc : C = A * u * v := by linear_combination hqu - u * hb
  refine ⟨u, hu, v, hv, fun y => ?_⟩
  change A * y ^ 2 + B * y + C = 0 ↔ _
  have he : A * y ^ 2 + B * y + C = A * (y - u) * (y - v) := by
    rw [show B = -A * (u + v) by linarith, hc]
    ring
  have ha0 : A ≠ 0 := ha.ne'
  simp [he, ha0, sub_eq_zero]

/-- The real-analytic asymmetric kernel curve and bounded Jordan domain,
with the uniquely selected dual branch and its exterior boundary values. -/
theorem aloha_lemma1_asymmetric_curve_geometry (hB1 : P.Branch1) (law : ArrivalLaw) :
    let X := P.xPlusCurve law
    let Y := unitKernelSelectedRoot hB1 law
    let px := (P.kernelDiscriminantPolynomial law).map Complex.ofRealHom
    let py := (P.swap23.kernelDiscriminantPolynomial law).map Complex.ofRealHom
    px.roots.Nodup ∧ (∀ z ∈ px.roots, 0 < z.re ∧ z.im = 0) ∧
    (∀ x ∈ Ioo 1 (P.xEq law),
      let q := fun y : ℝ => P.coeffAy law x * y ^ 2 + P.coeffBy law x * y + P.coeffCy law x
      ∃ u ∈ Ioo (0 : ℝ) 1, ∃ v ∈ Ioi (1 : ℝ), ∀ y : ℝ, q y = 0 ↔ y = u ∨ y = v) ∧
    (∃ a b : ℝ, 0 < a ∧ a < b ∧ b ≤ 1 ∧ py.roots.Nodup ∧
      (∀ z ∈ py.roots, z.im = 0 ∧ 0 < z.re ∧ (z.re ≤ 1 ∨ P.xEq law ≤ z.re)) ∧
      (∀ x ∈ Ioc 0 (1 : ℝ), P.swap23.discX law x = 0 ↔ x = a ∨ x = b)) ∧
    (∀ x : ℂ, ‖x‖ = 1 → x ≠ 1 →
      ∃! y : ℂ, ‖y‖ < 1 ∧ P.unitKernelFixedMap law x y = y) ∧
    ∃ l r : ℝ, 0 < l ∧ l < r ∧ r < P.yMax law ∧
      P.discX law l = 0 ∧ P.discX law r = 0 ∧
      (∀ y ∈ Ioo 0 (P.yMax law), P.discX law y < 0 ↔ y ∈ Ioo l r) ∧
      (∀ y ∈ Icc l r, Complex.normSq (X y) = P.coeffC law y / P.coeffA law y) ∧
      StrictMonoOn (fun y => Complex.normSq (X y)) (Icc l r) ∧
      (∀ y ∈ Ioo l r,
        AnalyticAt ℝ (fun t => (X t).re) y ∧ AnalyticAt ℝ (fun t => (X t).im) y ∧
        0 < deriv (fun t => Complex.normSq (X t)) y) ∧
      (∀ t, t = l ∨ t = r →
        ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = (X t).re ∧
          (∀ᶠ y in nhds t, y ∈ Icc l r → (X y).re = g (X y).im ∧
            (X y).re = g (-(X y).im)) ∧
          (∀ᶠ w in nhds (0 : ℝ), ∃ y ∈ Icc l r, (X y).re = g w ∧ (X y).im = |w|)) ∧
      ∃ C : RadialContour,
        X l = ((-C.inner : ℝ) : ℂ) ∧ X r = (C.outer : ℂ) ∧
        0 < C.inner ∧ 1 < C.outer ∧ C.outer < P.xEq law ∧
        (law = .bernoulli → 0 < arrivalPGFReal .bernoulli P.lam2 (-C.inner)) ∧
        IsOpen C.interiorSet ∧ IsSimplyConnected C.interiorSet ∧
        connectedComponentIn (frontier C.interiorSet)ᶜ 1 = C.interiorSet ∧
        closure C.interiorSet ⊆ closedBall 0 C.outer ∧
        frontier C.interiorSet = X '' Icc l r ∪ (starRingEnd ℂ) '' (X '' Icc l r) ∧
        (∃ f : ℝ → ℂ, ContinuousOn f (Icc 0 2) ∧ f 0 = f 2 ∧ InjOn f (Ico 0 2) ∧
          f '' Icc 0 2 = frontier C.interiorSet ∧
          (∀ z ∈ frontier C.interiorSet, z.im = 0 ↔ z = X l ∨ z = X r)) ∧
        (∀ x ∈ closure C.interiorSet, 1 ≤ ‖x‖ → x ≠ 1 →
          DifferentiableAt ℂ Y x ∧ ‖Y x‖ < 1 ∧
            Y x ≠ 0 ∧ arrivalPGF law P.lam2 x * arrivalPGF law P.lam3 (Y x) ≠ 0 ∧
            kernelR P law x (Y x) = 0) ∧
        (∀ y ∈ Icc l r, 1 ≤ ‖X y‖ → Y (X y) = (y : ℂ) ∧
          Y (starRingEnd ℂ (X y)) = (y : ℂ)) := by
  dsimp only
  obtain ⟨_, _, _, _, _, hxN, hxR, _⟩ := lemma1_discriminant_simple_positive_roots hB1 law
  refine ⟨hxN, hxR, fun _ hx => dual_roots_exact hB1 law hx, lemma1_dual_simple_positive_roots hB1 law,
    fun _ h h' => lemma1_unit_circle_unique_cleared_root hB1 law h h', ?_⟩
  obtain ⟨l, r, hl, hlr, hr, hDl, hDr, hneg, C, hL, hR, hR1, he, hphi, hO, _,
    h1, hcc, hC, hB, hF⟩ := lemma1_asymmetric_jordan_domain_with_endpoints hB1 law
  have hr1 := hr.trans_le (yMax_le_one law)
  have hn (y : ℝ) (hy : y ∈ Ioo l r) : P.discX law y < 0 :=
    (hneg y ⟨hl.trans hy.1, hy.2.trans hr⟩).2 hy
  have hN (y : ℝ) (hy : y ∈ Icc l r) :
      Complex.normSq (P.xPlusCurve law y) = P.coeffC law y / P.coeffA law y := by
    have hnonpos : P.discX law y ≤ 0 := by
      rcases eq_or_lt_of_le hy.1 with h | h
      · simp [← h, hDl]
      rcases eq_or_lt_of_le hy.2 with h' | h'
      · simp [h', hDr]
      exact (hn y ⟨h, h'⟩).le
    exact xPlusCurve_normSq law (P.coeffA_pos_of_mem_Ioc law
      (hl.trans_le hy.1) (hy.2.trans hr1.le)) hnonpos
  refine ⟨l, r, hl, hlr, hr, hDl, hDr, hneg, hN, ?_, ?_,
    fun _ ht => lemma1_endpoint_real_analytic_graph hB1 law hl hlr hr hDl hDr ht hneg,
    C, hL, hR, C.inner_pos, hR1, he, hphi, hO, C.interiorSet_simplyConnected,
    hcc, by simpa only [hC] using hB, hF, ?_, ?_, ?_⟩
  · intro s hs t ht hst
    change Complex.normSq (P.xPlusCurve law s) < Complex.normSq (P.xPlusCurve law t)
    rw [hN s hs, hN t ht]
    exact lemma1_normSq_strictMono hB1 law ⟨hl.trans_le hs.1, hs.2.trans hr1.le⟩
      ⟨hl.trans_le ht.1, ht.2.trans hr1.le⟩ hst
  · intro t ht
    exact lemma1_upper_arc_real_analytic_regular hB1 law
      ⟨hl.trans ht.1, ht.2.trans hr1⟩ (hn _ ht)
  · obtain ⟨f, hf, hclose, hi, hF', hreal⟩ :=
      lemma1_jordan_curve_parametrization_of_interval hB1 law hl hlr hr hDl hDr hneg
    exact ⟨f, hf, hclose, hi, hF'.trans hF.symm, fun z hz => hreal z
      (show z ∈ f '' Icc 0 2 by rwa [hF'.trans hF.symm])⟩
  · intro x hx hxN hx1
    rw [hC] at hx
    have hxe := (mem_closedBall_zero_iff.mp (hB hx)).trans_lt he
    have hpgf := aloha_arrivalPGF_nonzero_on_radialClosed law C hx he hphi
    obtain ⟨hNy, hy0, hpy, hk⟩ := lemma1_annulus_selected_root_kernel hB1 law hxN hx1 hxe hpgf
    exact ⟨(lemma1_annulus_selected_root_holomorphic hB1 law hxN hx1 hxe).1,
      hNy, hy0, mul_ne_zero hpgf hpy, hk⟩
  · intro y hy hNy
    have hleft : (P.xPlusCurve law l).re < 0 := by simpa [hL] using neg_neg_of_pos C.inner_pos
    have hright : ‖P.xPlusCurve law r‖ = C.outer := by
      rw [hR, Complex.norm_of_nonneg (zero_lt_one.trans hR1).le]
    have hmatch := lemma1_selected_root_matches_closed_upper_arc hB1 law hl hlr hr1 hDl hDr
      hn hleft (by rwa [hright]) (by rwa [hright]) hy hNy
    have hyF : P.xPlusCurve law y ∈ frontier C.interiorSet := by rw [hF]; exact Or.inl ⟨y, hy, rfl⟩
    have hyC := frontier_subset_closure hyF
    rw [hC] at hyC
    have hxe := (mem_closedBall_zero_iff.mp (hB hyC)).trans_lt he
    have hne : P.xPlusCurve law y ≠ 1 := by
      intro h
      rw [h, hO.frontier_eq] at hyF
      exact hyF.2 h1
    refine ⟨hmatch, ?_⟩
    rw [lemma1_annulus_selected_root_conj hB1 law hNy hne hxe, hmatch, Complex.conj_ofReal]

open Lean Elab Command in
run_cmd do
  let n := ``aloha_lemma1_asymmetric_curve_geometry
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3
