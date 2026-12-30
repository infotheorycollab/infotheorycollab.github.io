import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveCanonicalWeight
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveCanonicalWeightPhase
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveDomainUniqueness
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveBoundaryGeometryWitness
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryAsymmetricComparison

/-! The full asymmetric canonical-weight lemma and its application to
the actual invariant slot law. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open Complex MeasureTheory Metric Set

private theorem radial_real_interval_in_closure (C : RadialContour) {t : ℝ}
    (ht : t ∈ Icc (-C.inner) C.outer) : (t : ℂ) ∈ closure C.interiorSet := by
  by_cases h : t < 0
  · rw [C.closure_interiorSet_eq]
    have hn : ‖(t : ℂ)‖ = -t := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg h]
    exact ⟨hn ▸ ((neg_le.mp ht.1).trans C.inner_lt_outer.le), Or.inl (hn ▸ neg_le.mp ht.1)⟩
  · rcases eq_or_lt_of_le ht.2 with he | hlt
    · rw [he, C.closure_interiorSet_eq]
      have ho := C.inner_pos.trans C.inner_lt_outer
      change ‖(C.outer : ℂ)‖ ≤ C.outer ∧
        (‖(C.outer : ℂ)‖ ≤ C.inner ∨ C.threshold ‖(C.outer : ℂ)‖ ≤ (C.outer : ℂ).re)
      rw [Complex.norm_of_nonneg ho.le, Complex.ofReal_re, C.threshold_outer]
      exact ⟨le_rfl, Or.inr le_rfl⟩
    · exact subset_closure (C.pos_real_mem (le_of_not_gt h) hlt)

namespace Params3

theorem aloha_lemma3_asymmetric_index_zero {P : Params3} (hB1 : P.Branch1)
    (law : ArrivalLaw) (C : RadialContour) {l r : ℝ}
    (hl : 0 < l) (hlr : l < r) (hr : r < P.yMax law)
    (hDl : P.discX law l = 0) (hDr : P.discX law r = 0)
    (hD : ∀ y ∈ Ioo 0 (P.yMax law), P.discX law y < 0 ↔ y ∈ Ioo l r)
    (hL : P.xPlusCurve law l = ((-C.inner : ℝ) : ℂ))
    (hR : P.xPlusCurve law r = (C.outer : ℂ)) (hR1 : 1 < C.outer)
    (hF : frontier C.interiorSet = P.xPlusCurve law '' Icc l r ∪
      (starRingEnd ℂ) '' (P.xPlusCurve law '' Icc l r)) :
    let c := P.radialBoundaryCoefficient law
    let β := fun x => Complex.arg (c x)
    (∀ x ∈ frontier C.interiorSet,
      0 < (c x).re ∧ |β x| < Real.pi / 2 ∧ β (starRingEnd ℂ x) = -β x ∧
      (∃ p : HolomorphicBoundaryStraightening C.interiorSet x,
        AnalyticAt ℝ (fun t : ℝ => β (p.f t)) 0)) ∧
    β (-C.inner : ℝ) = 0 ∧ β C.outer = 0 ∧
    ∃ W : ℂ → ℂ,
      DifferentiableOn ℂ W C.interiorSet ∧ ContDiffOn ℝ ⊤ W (closure C.interiorSet) ∧
      ContinuousOn W (closure C.interiorSet) ∧
      (∀ x ∈ closure C.interiorSet, W x ≠ 0) ∧ W 1 = 1 ∧
      (∀ t ∈ Icc (-C.inner) C.outer, ∃ s : ℝ, 0 < s ∧ W t = s) ∧
      (∀ y ∈ Icc l r, ∃ s : ℝ, 0 < s ∧
        W (P.xPlusCurve law y) = (s : ℂ) * P.bcCoeff (P.xPlusCurve law y) (y : ℂ)) ∧
      (∀ y ∈ Icc l r, Complex.arg (W (P.xPlusCurve law y)) =
        Complex.arg (P.bcCoeff (P.xPlusCurve law y) (y : ℂ))) := by
  have hlocal : ∀ x ∈ frontier C.interiorSet,
      Nonempty (HolomorphicBoundaryStraightening C.interiorSet x) := by
    obtain ⟨a, b, ha, hab, hb, hDa, hDb, _, D, _, _, hR1', _, _, _, hFD, hchart⟩ :=
      lemma1_asymmetric_boundary_straightening_with_geometry hB1 law
    obtain ⟨_, _, hEq⟩ := asymmetric_radial_domain_unique hB1 law
      hl hlr hr hDl hDr ha hab hb hDa hDb hR1 hR1' hF hFD
    intro x hx
    rw [hEq] at hx ⊢
    exact hchart x hx
  obtain ⟨hPos, W, hWd, hWs, hWc, hW0, hW1, hWr, hWa⟩ :=
    aloha_asymmetric_canonical_weight hB1 law C hl hlr hr hDl hDr hD hL hR hR1 hF hlocal
  obtain ⟨hPhase, hβL, hβR⟩ :=
    aloha_asymmetric_radial_coefficient_phase hB1 law C hl hlr hr hDl hDr hD hL hR hR1 hF
  refine ⟨?_, hβL, hβR, W, hWd, hWs, hWc, hW0, hW1, ?_, hWa, ?_⟩
  · intro x hx
    obtain ⟨p⟩ := hlocal x hx
    exact ⟨hPos x hx, (hPhase x hx).1, (hPhase x hx).2.1, p, (hPhase x hx).2.2 p⟩
  · exact fun t ht => hWr t (radial_real_interval_in_closure C ht)
  · intro y hy
    obtain ⟨s, hs, he⟩ := hWa y hy
    rw [he]
    exact Complex.arg_real_mul _ hs

end Params3

theorem aloha_asymmetric_covariance_exact {P : Params3}
    (hB1 : P.Branch1) (law : ArrivalLaw) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (hA2 : ∀ x : ℂ, ‖x‖ ≤ 1 → complexArrivalPgf A2 x = arrivalPGF law P.lam2 x)
    (hA3 : ∀ y : ℂ, ‖y‖ ≤ 1 → complexArrivalPgf A3 y = arrivalPGF law P.lam3 y)
    (h2 : Integrable (fun n : ℕ => (n : ℝ)) A2.toMeasure)
    (h3 : Integrable (fun n : ℕ => (n : ℝ)) A3.toMeasure)
    (hm2 : (∫ n : ℕ, (n : ℝ) ∂A2.toMeasure) = P.lam2)
    (hm3 : (∫ n : ℕ, (n : ℝ) ∂A3.toMeasure) = P.lam3) :
    let S := alohaStationaryQuadrantsOfInvariant P π A2 A3 hinv h2 h3 hm2 hm3 (Or.inl hB1)
    0 < S.covI2I3 ∧ (0 < P.p1 → S.mu1 < P.mu1Ind) := by
  apply aloha_asymmetric_covariance_with_weight hB1 law π A2 A3 hinv hA2 hA3 h2 h3 hm2 hm3
  intro C l r hl hlr hr hDl hDr hD hL hR hR1 _ hF
  obtain ⟨_, _, _, W, hWd, _, hWc, _, hW1, hWr, hWa, _⟩ :=
    Params3.aloha_lemma3_asymmetric_index_zero hB1 law C hl hlr hr hDl hDr hD hL hR hR1 hF
  exact ⟨W, hWd, hWc, fun t ht => by obtain ⟨s, _, he⟩ := hWr t ht; rw [he]; simp,
    hW1, fun y hy => hWa y ⟨hy.1.le, hy.2.le⟩⟩

open Lean Elab Command in
run_cmd do
  for n in [``Params3.aloha_lemma3_asymmetric_index_zero, ``aloha_asymmetric_covariance_exact] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
