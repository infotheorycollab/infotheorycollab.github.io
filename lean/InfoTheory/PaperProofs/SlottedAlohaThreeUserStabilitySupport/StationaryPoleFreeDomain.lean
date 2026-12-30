import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveRadialDomain
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryGlueAtOne
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! The complete pole-free continuation and normalized boundary values on
the actual asymmetric radial Jordan domain. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open Complex MeasureTheory Metric Set
open scoped ENNReal

private theorem real_mem_radialClosed_iff (C : RadialContour) (a : ℝ) :
    (a : ℂ) ∈ C.closedSet ↔ a ∈ Icc (-C.inner) C.outer := by
  have houter : 0 < C.outer := C.inner_pos.trans C.inner_lt_outer
  change (‖(a : ℂ)‖ ≤ C.outer ∧ (‖(a : ℂ)‖ ≤ C.inner ∨ C.threshold ‖(a : ℂ)‖ ≤ (a : ℂ).re)) ↔ _
  rw [Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
  by_cases ha : 0 ≤ a
  · rw [abs_of_nonneg ha]
    constructor
    · intro h
      exact ⟨by linarith [C.inner_pos], h.1⟩
    · intro h
      refine ⟨h.2, ?_⟩
      rcases le_or_gt a C.inner with h' | h'
      · exact Or.inl h'
      rcases eq_or_lt_of_le h.2 with he | he
      · exact Or.inr (by rw [he, C.threshold_outer])
      · exact Or.inr (C.threshold_between a ⟨h', he⟩).2.le
  · rw [abs_of_neg (lt_of_not_ge ha)]
    constructor
    · rintro ⟨hO, hi⟩
      refine ⟨?_, by linarith⟩
      rcases hi with hI | hI
      · linarith
      · by_contra! hf
        have hI' : C.inner < -a := by linarith
        rcases eq_or_lt_of_le hO with h | h
        · rw [h, C.threshold_outer] at hI
          linarith
        · have h' := (C.threshold_between (-a) ⟨hI', h⟩).1
          linarith
    · intro h
      exact ⟨by linarith [h.1, C.inner_lt_outer], Or.inl (by linarith [h.1])⟩

private theorem radialClosed_real_coordinates (C : RadialContour) {z : ℂ}
    (hz : z ∈ C.closedSet) (hreal : z.im = 0) : z.re ∈ Icc (-C.inner) C.outer :=
  (real_mem_radialClosed_iff C z.re).1 (show ((z.re : ℝ) : ℂ) ∈ C.closedSet by
    rwa [show ((z.re : ℝ) : ℂ) = z from Complex.ext (Complex.ofReal_re _) (by simp [hreal])])

/-- The arrival PGF has no zero on the closed radial kernel domain. -/
theorem aloha_arrivalPGF_nonzero_on_radialClosed {P : Params3} (law : ArrivalLaw)
    (C : RadialContour) {z : ℂ} (hz : z ∈ C.closedSet) (he : C.outer < P.xEq law)
    (hphi : law = .bernoulli → 0 < arrivalPGFReal .bernoulli P.lam2 (-C.inner)) :
    arrivalPGF law P.lam2 z ≠ 0 := by
  have hzN : ‖z‖ < P.xEq law :=
    ((mem_closedBall_zero_iff.mp (C.closedSet_subset_closedBall hz))).trans_lt he
  cases law
  · intro hzero
    have him : (arrivalPGF .bernoulli P.lam2 z).im = P.lam2 * z.im := by
      simp [arrivalPGF, Complex.mul_im]
    rw [hzero, Complex.zero_im] at him
    have hreal : z.im = 0 := (mul_eq_zero.mp him.symm).resolve_left P.hlam2_pos.ne'
    have hL := (radialClosed_real_coordinates C hz hreal).1
    have hre : 0 < (arrivalPGF .bernoulli P.lam2 z).re := by
      have hp := hphi rfl
      simp only [arrivalPGFReal] at hp
      simp only [arrivalPGF, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
        Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
      linarith [mul_le_mul_of_nonneg_left hL P.hlam2_pos.le]
    simp [hzero] at hre
  · unfold arrivalPGF
    apply inv_ne_zero
    have hxe : ‖z‖ * P.lam2 < P.s2 := (lt_div_iff₀ P.hlam2_pos).mp hzN
    have hs : P.s2 < 1 := by linarith [P.s2_add_s3_lt_one, P.s3_pos]
    have hreal : 0 < ((1 : ℂ) + (P.lam2 : ℂ) * (1 - z)).re := by
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.sub_re, Complex.ofReal_im, zero_mul, sub_zero]
      linarith [mul_le_mul_of_nonneg_left (Complex.re_le_norm z) P.hlam2_pos.le, P.hlam2_pos]
    intro heq
    simp [heq] at hreal

/-- Simultaneous roots of the rational kernel and the pole denominator
are excluded from the closed radial domain exterior to the unit disk. -/
theorem aloha_no_pole_on_radialClosed_exterior {P : Params3} (hB1 : P.Branch1) (law : ArrivalLaw)
    (C : RadialContour) (he : C.outer < P.xEq law)
    (hphi : law = .bernoulli → 0 < arrivalPGFReal .bernoulli P.lam2 (-C.inner))
    {x y : ℂ} (hx : x ∈ C.closedSet) (hxN : 1 ≤ ‖x‖) (hy0 : y ≠ 0) (hyN : ‖y‖ < 1)
    (hpgf : arrivalPGF law P.lam2 x * arrivalPGF law P.lam3 y ≠ 0)
    (hk : kernelR P law x y = 0) :
    (P.c : ℂ) * (x⁻¹ - 1) - (P.s3 : ℂ) * (y⁻¹ - 1) ≠ 0 := by
  intro h
  have hEq := sub_eq_zero.mp h
  have hx0 : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hxN)
  have hreal := (P.lemma2_pole_coordinates_real hB1 law hx0 hy0 hpgf hk hEq).1
  have hband := radialClosed_real_coordinates C hx hreal
  by_cases hx1 : x = 1
  · subst x
    have hp : (P.s3 : ℂ) * (y⁻¹ - 1) = 0 := by simpa using hEq.symm
    have hv := (mul_eq_zero.mp hp).resolve_left (Complex.ofReal_ne_zero.mpr P.s3_pos.ne')
    have hy1 : y = 1 := by simpa using congrArg Inv.inv (sub_eq_zero.mp hv)
    rw [hy1, norm_one] at hyN
    exact (lt_irrefl _) hyN
  · exact P.lemma2_no_complex_pole_in_band hB1 law hx0 hy0 hx1 hxN hyN
      ⟨hband.1, hband.2.trans_lt he⟩ hphi hpgf hk hEq

private theorem stationaryNormalizedBoundary_zero (π : PMF (ℕ × ℕ)) :
    stationaryNormalizedBoundary π 0 = 0 := by
  have h : complexQueuePgf π 0 0 = ((π (0, 0)).toReal : ℂ) := by
    unfold complexQueuePgf
    rw [tsum_eq_single (0, 0)]
    · simp
    · rintro ⟨i, j⟩ hne
      by_cases hi : i = 0
      · have hj : j ≠ 0 := fun h => hne (by simp [hi, h])
        simp [hi, zero_pow hj]
      · simp [zero_pow hi]
  simp [stationaryNormalizedBoundary, h]

private theorem complex_queue_real (π : PMF (ℕ × ℕ)) (x y : ℝ) :
    complexQueuePgf π x y = ((stationaryQueuePGF π x y : ℝ) : ℂ) := by
  simp only [complexQueuePgf, stationaryQueuePGF, Complex.ofReal_tsum, Complex.ofReal_mul, Complex.ofReal_pow]

private theorem stationaryNormalizedBoundary_one (π : PMF (ℕ × ℕ)) :
    stationaryNormalizedBoundary π 1 =
      ((π.toMeasure.real alohaQuadrant10 / (π (0, 0)).toReal : ℝ) : ℂ) := by
  let A : Set (ℕ × ℕ) := {q | q.2 = 0}
  have hA : MeasurableSet A := .of_discrete
  have hI : Integrable (A.indicator (1 : ℕ × ℕ → ℝ)) π.toMeasure :=
    (integrable_const (1 : ℝ)).indicator hA
  have hInt : π.toMeasure.real A = stationaryQueuePGF π 1 0 := by
    rw [← integral_indicator_one hA, PMF.integral_eq_tsum π _ hI]
    unfold stationaryQueuePGF
    refine tsum_congr fun q => ?_
    by_cases hq : q.2 = 0
    · simp [A, hq]
    · simp [A, hq, zero_pow hq]
  have he : A = alohaQuadrant10 ∪ ({(0, 0)} : Set (ℕ × ℕ)) := by
    ext ⟨i, j⟩
    simp only [A, alohaQuadrant10, mem_setOf_eq, mem_union, mem_singleton_iff, Prod.mk.injEq]
    omega
  have hD : Disjoint alohaQuadrant10 ({(0, 0)} : Set (ℕ × ℕ)) := by
    refine Set.disjoint_left.2 ?_
    intro q hq hq'
    rcases mem_singleton_iff.mp hq' with rfl
    exact (lt_irrefl 0) hq.1
  have hm : π.toMeasure.real ({(0, 0)} : Set (ℕ × ℕ)) = (π (0, 0)).toReal := by
    rw [measureReal_def, π.toMeasure_apply_singleton _ (measurableSet_singleton _)]
  rw [he, measureReal_union hD .of_discrete, hm] at hInt
  have hc : complexQueuePgf π 1 0 =
      ((π.toMeasure.real alohaQuadrant10 + (π (0, 0)).toReal : ℝ) : ℂ) := by
    rw [hInt]
    exact complex_queue_real π 1 0
  rw [stationaryNormalizedBoundary, hc]
  push_cast
  ring

private theorem stationaryKernelQuotient_real {P : Params3} (π : PMF (ℕ × ℕ)) (x y : ℝ) :
    (stationaryKernelQuotient P π x y).im = 0 := by
  let m := (π (0, 0)).toReal
  let u := x⁻¹ - 1
  let v := y⁻¹ - 1
  have h : stationaryKernelQuotient P π x y =
      (((P.s2 * u + P.s3 * v) - (P.c * v - P.s2 * u) *
        ((stationaryQueuePGF π 0 y - m) / m)) / (P.c * u - P.s3 * v) : ℝ) := by
    unfold stationaryKernelQuotient
    rw [show complexQueuePgf π 0 y = _ from complex_queue_real π 0 y]
    dsimp only [m, u, v]
    push_cast
    rfl
  rw [h, Complex.ofReal_im]

/-- The branches of the normalized continuation agree on their overlap,
and give a holomorphic function at every point of the closed radial
domain, with the exact stationary face values and real-axis symmetry. -/
theorem aloha_stationary_pole_free_radial_domain {P : Params3} (hB1 : P.Branch1) (law : ArrivalLaw)
    (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (hA2 : ∀ x : ℂ, ‖x‖ ≤ 1 → complexArrivalPgf A2 x = arrivalPGF law P.lam2 x)
    (hA3 : ∀ y : ℂ, ‖y‖ ≤ 1 → complexArrivalPgf A3 y = arrivalPGF law P.lam3 y)
    (C : RadialContour) (he : C.outer < P.xEq law)
    (hphi : law = .bernoulli → 0 < arrivalPGFReal .bernoulli P.lam2 (-C.inner)) :
    let H := stationaryBoundaryGlue P π (Params3.unitKernelSelectedRoot hB1 law)
    DifferentiableOn ℂ H C.interiorSet ∧ ContinuousOn H (closure C.interiorSet) ∧
      DifferentiableAt ℂ H 1 ∧ (∀ a ∈ Icc (-C.inner) C.outer, (H a).im = 0) ∧
      H 0 = 0 ∧ H 1 = ((π.toMeasure.real alohaQuadrant10 / (π (0, 0)).toReal : ℝ) : ℂ) := by
  let f := Params3.unitKernelSelectedRoot hB1 law
  let H := stationaryBoundaryGlue P π f
  have hlam2 : P.lam2 < 1 := P.lam2_lt_one hB1
  have hlam3 : P.lam3 < 1 := P.lam3_lt_one hB1
  have ha2 := aloha_model_arrival_empty_supported A2 law P.hlam2_pos hlam2 (hA2 0 (by simp))
  have ha3 := aloha_model_arrival_empty_supported A3 law P.hlam3_pos hlam3 (hA3 0 (by simp))
  have hπ := aloha_invariant_empty_mem_support P π A2 A3 hinv ha2 ha3
  have hm : (π (0, 0)).toReal ≠ 0 :=
    (ENNReal.toReal_pos ((π.mem_support_iff _).mp hπ) (π.apply_ne_top _)).ne'
  have hAt1 : DifferentiableAt ℂ H 1 :=
    aloha_stationary_boundaryGlue_holomorphic_at_one hB1 law π A2 A3 hinv hA2 hA3 hm
      (by linarith [C.inner_pos]) hphi
  have hdiff (x : ℂ) (hx : x ∈ C.closedSet) : DifferentiableAt ℂ H x := by
    by_cases h1 : x = 1
    · simpa [h1] using hAt1
    by_cases hd : ‖x‖ < 1
    · obtain ⟨_, hπd⟩ := complex_queue_pgfs (π := π) (y := 0) (by simp)
      have hd' := hπd.differentiableAt (isOpen_ball.mem_nhds
        (show x ∈ ball (0 : ℂ) 1 by rwa [mem_ball, dist_zero_right]))
      have hdH : DifferentiableAt ℂ (stationaryNormalizedBoundary π) x :=
        (hd'.sub (differentiableAt_const _)).div_const _
      refine hdH.congr_of_eventuallyEq ?_
      filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hd] with z hz
      simp [H, stationaryBoundaryGlue, hz.le]
    have hxN : 1 ≤ ‖x‖ := le_of_not_gt hd
    have hxe : ‖x‖ < P.xEq law := (mem_closedBall_zero_iff.mp (C.closedSet_subset_closedBall hx)).trans_lt he
    have hx0 : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hxN)
    have hpx := aloha_arrivalPGF_nonzero_on_radialClosed law C hx he hphi
    obtain ⟨hyN, hy0, hpy, hk⟩ := Params3.lemma1_annulus_selected_root_kernel hB1 law hxN h1 hxe hpx
    have hden := aloha_no_pole_on_radialClosed_exterior hB1 law C he hphi hx hxN hy0 hyN
      (mul_ne_zero hpx hpy) hk
    exact aloha_stationary_boundaryGlue_differentiableAt law π A2 A3 hinv hA2 hA3 hm hx0
      (Params3.lemma1_annulus_selected_root_holomorphic hB1 law hxN h1 hxe).1 hy0 hyN hden
      (Params3.lemma1_annulus_selected_root_eventually_kernel hB1 law hxN h1 hxe hpx)
  have hD : DifferentiableOn ℂ H C.closedSet := fun x hx => (hdiff x hx).differentiableWithinAt
  have hC : ContinuousOn H (closure C.interiorSet) := by
    rw [C.closure_interiorSet_eq]
    exact hD.continuousOn
  refine ⟨hD.mono C.interiorSet_subset_closedSet, hC, hAt1, ?_, ?_, ?_⟩
  · intro a ha
    by_cases hn : ‖(a : ℂ)‖ ≤ 1
    · change (stationaryBoundaryGlue P π f (a : ℂ)).im = 0
      rw [stationaryBoundaryGlue, if_pos hn]
      unfold stationaryNormalizedBoundary
      dsimp only
      have hp : complexQueuePgf π (a : ℂ) 0 = ((stationaryQueuePGF π a 0 : ℝ) : ℂ) := by
        simpa only [Complex.ofReal_zero] using complex_queue_real π a 0
      rw [hp, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_im]
    · have haC := (real_mem_radialClosed_iff C a).2 ha
      have hxe := (mem_closedBall_zero_iff.mp (C.closedSet_subset_closedBall haC)).trans_lt he
      have hN : 1 ≤ ‖(a : ℂ)‖ := (lt_of_not_ge hn).le
      have hne : (a : ℂ) ≠ 1 := by
        intro h
        rw [h, norm_one] at hn
        exact hn le_rfl
      have hc := Params3.lemma1_annulus_selected_root_conj hB1 law hN hne hxe
      have hi : (f (a : ℂ)).im = 0 := Complex.conj_eq_iff_im.mp (by simpa [f] using hc.symm)
      have hy : ((f (a : ℂ)).re : ℂ) = f (a : ℂ) := by
        apply Complex.ext
        · simp
        · simp [hi]
      change (stationaryBoundaryGlue P π f a).im = 0
      rw [stationaryBoundaryGlue, if_neg hn, ← hy]
      exact stationaryKernelQuotient_real π a (f (a : ℂ)).re
  · simpa [H, stationaryBoundaryGlue] using stationaryNormalizedBoundary_zero π
  · simpa [H, stationaryBoundaryGlue] using stationaryNormalizedBoundary_one π

theorem stationary_normalized_boundary_endpoints (π : PMF (ℕ × ℕ)) :
    stationaryNormalizedBoundary π 0 = 0 ∧
    stationaryNormalizedBoundary π 1 =
      ((π.toMeasure.real alohaQuadrant10 / (π (0, 0)).toReal : ℝ) : ℂ) :=
  ⟨stationaryNormalizedBoundary_zero π, stationaryNormalizedBoundary_one π⟩

open Lean Elab Command in
run_cmd do
  for n in [``aloha_arrivalPGF_nonzero_on_radialClosed, ``aloha_no_pole_on_radialClosed_exterior,
      ``aloha_stationary_pole_free_radial_domain, ``stationary_normalized_boundary_endpoints] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
