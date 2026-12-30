import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryQuotientAtOne

/-! The exterior limit agrees with the actual boundary PGF at one, so
the stationary continuation is holomorphic through the exceptional point. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open Complex Filter Metric Set Topology
open scoped ENNReal

private def circleApproach (t : ℝ) : ℂ :=
  let z := 1 + (t : ℂ) * Complex.I
  ((‖z‖⁻¹ : ℝ) : ℂ) * z

private theorem circleApproach_norm (t : ℝ) : ‖circleApproach t‖ = 1 := by
  let z := 1 + (t : ℂ) * Complex.I
  have hz : z ≠ 0 := by
    have hre : z.re = 1 := by simp [z, Complex.mul_re]
    intro h
    rw [h, Complex.zero_re] at hre
    norm_num at hre
  have hp := norm_pos_iff.mpr hz
  change ‖((‖z‖⁻¹ : ℝ) : ℂ) * z‖ = 1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
    inv_mul_cancel₀ hp.ne']

private theorem circleApproach_im_pos {t : ℝ} (ht : 0 < t) : 0 < (circleApproach t).im := by
  let z := 1 + (t : ℂ) * Complex.I
  have hz : z ≠ 0 := by
    have him : z.im = t := by simp [z, Complex.mul_im]
    intro h
    rw [h, Complex.zero_im] at him
    linarith
  change 0 < (((‖z‖⁻¹ : ℝ) : ℂ) * z).im
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have him : z.im = t := by simp [z, Complex.mul_im]
  rw [him]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hz)) ht

private theorem circleApproach_tendsto : Tendsto circleApproach (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have h0 : circleApproach 0 = 1 := by simp [circleApproach]
  have hC : ContinuousAt circleApproach 0 := by
    unfold circleApproach
    fun_prop (disch := norm_num)
  rw [← h0]
  exact hC.mono_left nhdsWithin_le_nhds

private theorem stationaryNormalizedBoundary_continuousOn (π : PMF (ℕ × ℕ)) :
    ContinuousOn (stationaryNormalizedBoundary π) (closedBall 0 1) := by
  obtain ⟨hC, _⟩ := complex_queue_pgfs (π := π) (y := 0) (by simp)
  exact (hC.sub continuousOn_const).div_const _

/-- The exterior quotient limit is the value of the normalized
stationary boundary PGF at one. -/
theorem aloha_stationary_quotient_tendsto_to_boundary_at_one {P : Params3} (hB1 : P.Branch1)
    (law : ArrivalLaw) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (hA2 : ∀ x : ℂ, ‖x‖ ≤ 1 → complexArrivalPgf A2 x = arrivalPGF law P.lam2 x)
    (hA3 : ∀ y : ℂ, ‖y‖ ≤ 1 → complexArrivalPgf A3 y = arrivalPGF law P.lam3 y)
    (hm : (π (0, 0)).toReal ≠ 0) :
    Tendsto (fun x => stationaryKernelQuotient P π x (Params3.unitKernelSelectedRoot hB1 law x))
      (𝓝[kernelExterior P law] (1 : ℂ)) (𝓝 (stationaryNormalizedBoundary π 1)) := by
  let f := Params3.unitKernelSelectedRoot hB1 law
  let Q : ℂ → ℂ := fun x => stationaryKernelQuotient P π x (f x)
  obtain ⟨L, hL⟩ := aloha_stationary_quotient_tendsto_at_one hB1 law π
  have hAext : Tendsto circleApproach (𝓝[>] (0 : ℝ)) (𝓝[kernelExterior P law] (1 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨circleApproach_tendsto, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine ⟨(circleApproach_norm t).ge, ?_, (circleApproach_norm t).trans_lt (Params3.xEq_gt_one hB1 law)⟩
    intro h
    have hip := circleApproach_im_pos ht
    simp [h] at hip
  have hAclosed : Tendsto circleApproach (𝓝[>] (0 : ℝ)) (𝓝[closedBall 0 1] (1 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨circleApproach_tendsto,
      Eventually.of_forall fun t => mem_closedBall_zero_iff.mpr (circleApproach_norm t).le⟩
  have hC : Tendsto (stationaryNormalizedBoundary π) (𝓝[closedBall 0 1] (1 : ℂ))
      (𝓝 (stationaryNormalizedBoundary π 1)) :=
    stationaryNormalizedBoundary_continuousOn π (1 : ℂ) (by simp)
  have hCQ : Tendsto (stationaryNormalizedBoundary π ∘ circleApproach) (𝓝[>] (0 : ℝ))
      (𝓝 (stationaryNormalizedBoundary π 1)) := hC.comp hAclosed
  have hEq : (stationaryNormalizedBoundary π ∘ circleApproach) =ᶠ[𝓝[>] (0 : ℝ)] Q ∘ circleApproach := by
    filter_upwards [self_mem_nhdsWithin,
      circleApproach_tendsto.eventually (arrivalPGF_eventually_ne_zero_one law P.lam2)] with t ht hpx
    let x := circleApproach t
    have hx : ‖x‖ = 1 := circleApproach_norm t
    have hxim : 0 < x.im := circleApproach_im_pos ht
    have hne : x ≠ 1 := by
      intro h
      simp [h] at hxim
    have hx0 : x ≠ 0 := norm_pos_iff.mp (hx.symm ▸ zero_lt_one)
    have he : ‖x‖ < P.xEq law := hx.trans_lt (Params3.xEq_gt_one hB1 law)
    obtain ⟨hyN, hy0, hpy, hker⟩ := Params3.lemma1_annulus_selected_root_kernel hB1 law hx.ge hne he hpx
    have hφ := mul_ne_zero hpx hpy
    have hden : (P.c : ℂ) * (x⁻¹ - 1) - (P.s3 : ℂ) * ((f x)⁻¹ - 1) ≠ 0 := by
      intro h
      exact (ne_of_gt hxim)
        (P.lemma2_pole_coordinates_real hB1 law hx0 hy0 hφ hker (sub_eq_zero.mp h)).1
    exact aloha_stationary_kernel_boundary_quotient law π A2 A3 hinv hx.le hyN.le hx0 hy0
      (hA2 x hx.le) (hA3 (f x) hyN.le) hφ hker hm hden
  have hQlim : Tendsto (Q ∘ circleApproach) (𝓝[>] (0 : ℝ)) (𝓝 L) := hL.comp hAext
  have hL' := tendsto_nhds_unique hQlim (hCQ.congr' hEq)
  simpa only [hL'] using hL

/-- The actual stationary analytic continuation extends through one,
so this exceptional point is removable in the whole neighborhood. -/
theorem aloha_stationary_boundaryGlue_holomorphic_at_one {P : Params3} (hB1 : P.Branch1)
    (law : ArrivalLaw) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (hA2 : ∀ x : ℂ, ‖x‖ ≤ 1 → complexArrivalPgf A2 x = arrivalPGF law P.lam2 x)
    (hA3 : ∀ y : ℂ, ‖y‖ ≤ 1 → complexArrivalPgf A3 y = arrivalPGF law P.lam3 y)
    (hm : (π (0, 0)).toReal ≠ 0) {x₁ : ℝ} (h₁ : x₁ < 1)
    (hphi : law = .bernoulli → 0 < arrivalPGFReal .bernoulli P.lam2 x₁) :
    DifferentiableAt ℂ (stationaryBoundaryGlue P π (Params3.unitKernelSelectedRoot hB1 law)) 1 := by
  let f := Params3.unitKernelSelectedRoot hB1 law
  let Q : ℂ → ℂ := fun x => stationaryKernelQuotient P π x (f x)
  let g := stationaryBoundaryGlue P π f
  let D := closedBall (0 : ℂ) 1
  let E : Set ℂ := {z : ℂ | 1 < ‖z‖}
  have hU : IsOpen {z : ℂ | x₁ < z.re ∧ ‖z‖ < P.xEq law} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  let U : Set ℂ := {z : ℂ | x₁ < z.re ∧ ‖z‖ < P.xEq law}
  have hUone : U ∈ 𝓝 (1 : ℂ) := by
    apply hU.mem_nhds
    exact ⟨by simpa using h₁, by simpa using Params3.xEq_gt_one hB1 law⟩
  have hDlim : Tendsto g (𝓝[D] (1 : ℂ)) (𝓝 (stationaryNormalizedBoundary π 1)) := by
    have hC : Tendsto (stationaryNormalizedBoundary π) (𝓝[D] (1 : ℂ))
        (𝓝 (stationaryNormalizedBoundary π 1)) :=
      stationaryNormalizedBoundary_continuousOn π (1 : ℂ) (by simp [D])
    refine hC.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxn : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    simp [g, stationaryBoundaryGlue, hxn]
  have hES : 𝓝[E] (1 : ℂ) ≤ 𝓝[kernelExterior P law] (1 : ℂ) := by
    change Tendsto (fun x : ℂ => x) (𝓝[E] (1 : ℂ)) (𝓝[kernelExterior P law] (1 : ℂ))
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨nhdsWithin_le_nhds, ?_⟩
    have hUev : ∀ᶠ x in 𝓝[E] (1 : ℂ), x ∈ U :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds hUone
    filter_upwards [self_mem_nhdsWithin, hUev] with x hx hxu
    have hxn : 1 < ‖x‖ := hx
    refine ⟨hxn.le, ?_, hxu.2⟩
    intro he
    rw [he, norm_one] at hxn
    exact (lt_irrefl _) hxn
  have hElim : Tendsto g (𝓝[E] (1 : ℂ)) (𝓝 (stationaryNormalizedBoundary π 1)) := by
    have hQlim := (aloha_stationary_quotient_tendsto_to_boundary_at_one hB1 law π A2 A3 hinv hA2 hA3 hm).mono_left hES
    refine hQlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxn : 1 < ‖x‖ := hx
    simp [g, stationaryBoundaryGlue, f, hxn.not_ge]
  have hDE : D ∪ E = univ := by
    ext x
    simp only [mem_union, mem_univ, iff_true]
    exact (le_or_gt ‖x‖ 1).imp mem_closedBall_zero_iff.mpr id
  have hcont : ContinuousAt g 1 := by
    have ht : Tendsto g (𝓝 (1 : ℂ)) (𝓝 (stationaryNormalizedBoundary π 1)) := by
      rw [← nhdsWithin_univ, ← hDE, nhdsWithin_union, tendsto_sup]
      exact ⟨hDlim, hElim⟩
    simpa [ContinuousAt, g, stationaryBoundaryGlue] using ht
  have hdiff : DifferentiableOn ℂ g (U \ {1}) := by
    intro x hx
    apply DifferentiableAt.differentiableWithinAt
    by_cases hr : ‖x‖ < 1
    · obtain ⟨_, h0d⟩ := complex_queue_pgfs (π := π) (y := 0) (by simp)
      have h0 := h0d.differentiableAt (isOpen_ball.mem_nhds (show x ∈ ball (0 : ℂ) 1 by
        rwa [mem_ball, dist_zero_right]))
      have hD : DifferentiableAt ℂ (stationaryNormalizedBoundary π) x :=
        (h0.sub (differentiableAt_const _)).div_const _
      refine hD.congr_of_eventuallyEq ?_
      filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hr] with z hz
      simp [g, stationaryBoundaryGlue, hz.le]
    · exact aloha_stationary_annulus_boundary_continuation hB1 law π A2 A3 hinv hA2 hA3 hm
        (le_of_not_gt hr) hx.2 hx.1.2 hx.1.1.le hphi
  exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hUone).mp
    ⟨hdiff, hcont⟩).differentiableAt hUone

open Lean Elab Command in
run_cmd do
  for n in [``aloha_stationary_quotient_tendsto_to_boundary_at_one,
      ``aloha_stationary_boundaryGlue_holomorphic_at_one] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
