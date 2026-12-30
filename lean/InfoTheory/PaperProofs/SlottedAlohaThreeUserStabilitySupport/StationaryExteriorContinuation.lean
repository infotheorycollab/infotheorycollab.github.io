import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryKernelArc
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveAnnulusSheet
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.PoleDomain

/-! Analytic gluing of the stationary boundary PGF and the quotient
computed from a local kernel root of modulus less than one. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open Complex Filter Metric Set Topology
open scoped ENNReal

/-- The normalized incumbent boundary PGF on the queue-2 face. -/
def stationaryNormalizedBoundary (π : PMF (ℕ × ℕ)) (x : ℂ) : ℂ :=
  let m : ℂ := (π (0, 0)).toReal
  (complexQueuePgf π x 0 - m) / m

/-- The continuation quotient evaluated at a candidate root of the
dual kernel. -/
def stationaryKernelQuotient (P : Params3) (π : PMF (ℕ × ℕ)) (x y : ℂ) : ℂ :=
  let m : ℂ := (π (0, 0)).toReal
  let u := x⁻¹ - 1
  let v := y⁻¹ - 1
  (((P.s2 : ℂ) * u + (P.s3 : ℂ) * v) -
    ((P.c : ℂ) * v - (P.s2 : ℂ) * u) * ((complexQueuePgf π 0 y - m) / m)) /
      ((P.c : ℂ) * u - (P.s3 : ℂ) * v)

/-- The stationary PGF in the closed disk and the kernel quotient
outside it. -/
def stationaryBoundaryGlue (P : Params3) (π : PMF (ℕ × ℕ)) (y₀ : ℂ → ℂ) (x : ℂ) : ℂ :=
  if ‖x‖ ≤ 1 then stationaryNormalizedBoundary π x
  else stationaryKernelQuotient P π x (y₀ x)

private lemma complexQueuePgf_queue3_differentiableAt (π : PMF (ℕ × ℕ))
    {y : ℂ} (hy : ‖y‖ < 1) : DifferentiableAt ℂ (complexQueuePgf π 0) y := by
  have hw (q : ℕ × ℕ) : ‖(0 : ℂ) ^ q.1‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (by simp)
  have hd : DifferentiableOn ℂ (complexQueuePgf π 0) (ball 0 1) :=
    complex_pgf_differentiableOn π Prod.snd _ hw
  exact hd.differentiableAt (isOpen_ball.mem_nhds (by rwa [mem_ball, dist_zero_right]))

/-- A nonsingular holomorphic unit-disk kernel root gives genuine analytic
continuation of the normalized boundary PGF through its neighborhood.
In the interior overlap, stationarity implies that the two formulas agree. -/
theorem aloha_stationary_boundaryGlue_differentiableAt {P : Params3} (law : ArrivalLaw)
    (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (hA2 : ∀ x : ℂ, ‖x‖ ≤ 1 → complexArrivalPgf A2 x = arrivalPGF law P.lam2 x)
    (hA3 : ∀ y : ℂ, ‖y‖ ≤ 1 → complexArrivalPgf A3 y = arrivalPGF law P.lam3 y)
    (hm : (π (0, 0)).toReal ≠ 0) {y₀ : ℂ → ℂ} {x₀ : ℂ}
    (hx : x₀ ≠ 0) (hy : DifferentiableAt ℂ y₀ x₀)
    (hy0 : y₀ x₀ ≠ 0) (hyN : ‖y₀ x₀‖ < 1)
    (hden : (P.c : ℂ) * (x₀⁻¹ - 1) - (P.s3 : ℂ) * ((y₀ x₀)⁻¹ - 1) ≠ 0)
    (hroot : ∀ᶠ x in 𝓝 x₀, arrivalPGF law P.lam2 x * arrivalPGF law P.lam3 (y₀ x) ≠ 0 ∧
      kernelR P law x (y₀ x) = 0) :
    DifferentiableAt ℂ (stationaryBoundaryGlue P π y₀) x₀ := by
  let u : ℂ → ℂ := fun x => x⁻¹ - 1
  let v : ℂ → ℂ := fun x => (y₀ x)⁻¹ - 1
  let den : ℂ → ℂ := fun x => (P.c : ℂ) * u x - (P.s3 : ℂ) * v x
  let m : ℂ := (π (0, 0)).toReal
  let h3 : ℂ → ℂ := fun x => (complexQueuePgf π 0 (y₀ x) - m) / m
  have hu : DifferentiableAt ℂ u x₀ :=
    (differentiableAt_id.inv hx).sub (differentiableAt_const _)
  have hv : DifferentiableAt ℂ v x₀ :=
    (hy.inv hy0).sub (differentiableAt_const _)
  have h3D : DifferentiableAt ℂ h3 x₀ :=
    (((complexQueuePgf_queue3_differentiableAt π hyN).comp x₀ hy).sub
      (differentiableAt_const m)).div_const m
  have hdenD : DifferentiableAt ℂ den x₀ := (hu.const_mul _).sub (hv.const_mul _)
  have hnum : DifferentiableAt ℂ (fun x =>
      ((P.s2 : ℂ) * u x + (P.s3 : ℂ) * v x) -
        ((P.c : ℂ) * v x - (P.s2 : ℂ) * u x) * h3 x) x₀ := by fun_prop
  have hquo : DifferentiableAt ℂ (fun x => stationaryKernelQuotient P π x (y₀ x)) x₀ :=
    hnum.div hdenD hden
  have hxev : ∀ᶠ x in 𝓝 x₀, x ≠ 0 := continuousAt_id.eventually_ne hx
  have hyev := hy.continuousAt.eventually_ne hy0
  have hynEv : ∀ᶠ x in 𝓝 x₀, ‖y₀ x‖ < 1 :=
    hy.continuousAt.norm.eventually_lt continuousAt_const hyN
  have hdenev : ∀ᶠ x in 𝓝 x₀, den x ≠ 0 := hdenD.continuousAt.eventually_ne hden
  refine hquo.congr_of_eventuallyEq ?_
  filter_upwards [hxev, hyev, hynEv, hdenev, hroot] with x hx0 hyx0 hyx hdx hrx
  by_cases h : ‖x‖ ≤ 1
  · simpa only [stationaryBoundaryGlue, if_pos h, stationaryNormalizedBoundary, stationaryKernelQuotient]
      using aloha_stationary_kernel_boundary_quotient law π A2 A3 hinv h hyx.le hx0 hyx0
        (hA2 x h) (hA3 (y₀ x) hyx.le) hrx.1 hrx.2 hm hdx
  · simp [stationaryBoundaryGlue, h]

private lemma arrivalPGF_nonzero_in_outer_band {P : Params3} (law : ArrivalLaw)
    {x₁ : ℝ} {x : ℂ} (hleft : x₁ ≤ x.re) (he : ‖x‖ < P.xEq law)
    (hphi : law = .bernoulli → 0 < arrivalPGFReal .bernoulli P.lam2 x₁) :
    arrivalPGF law P.lam2 x ≠ 0 := by
  cases law
  · have hpos := hphi rfl
    have hreal : 0 < (arrivalPGF .bernoulli P.lam2 x).re := by
      simp only [arrivalPGFReal] at hpos
      simp only [arrivalPGF, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
        Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
      linarith [mul_le_mul_of_nonneg_left hleft P.hlam2_pos.le]
    intro hz
    simp [hz] at hreal
  · unfold arrivalPGF
    apply inv_ne_zero
    have hxe : ‖x‖ * P.lam2 < P.s2 := (lt_div_iff₀ P.hlam2_pos).mp he
    have hs : P.s2 < 1 := by linarith [P.s2_add_s3_lt_one, P.s3_pos]
    have hreal : 0 < ((1 : ℂ) + (P.lam2 : ℂ) * (1 - x)).re := by
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.sub_re, Complex.ofReal_im, zero_mul, sub_zero]
      linarith [mul_le_mul_of_nonneg_left (Complex.re_le_norm x) P.hlam2_pos.le, P.hlam2_pos]
    intro hz
    simp [hz] at hreal

/-- The actual annulus root produces a pole-free holomorphic continuation
of the normalized stationary PGF on the exterior band, including its
gluing across the nontrivial unit-circle arc. -/
theorem aloha_stationary_annulus_boundary_continuation {P : Params3} (hB1 : P.Branch1)
    (law : ArrivalLaw) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (hA2 : ∀ x : ℂ, ‖x‖ ≤ 1 → complexArrivalPgf A2 x = arrivalPGF law P.lam2 x)
    (hA3 : ∀ y : ℂ, ‖y‖ ≤ 1 → complexArrivalPgf A3 y = arrivalPGF law P.lam3 y)
    (hm : (π (0, 0)).toReal ≠ 0) {x₁ : ℝ} {x : ℂ}
    (hx : 1 ≤ ‖x‖) (hne : x ≠ 1) (he : ‖x‖ < P.xEq law)
    (hleft : x₁ ≤ x.re) (hphi : law = .bernoulli → 0 < arrivalPGFReal .bernoulli P.lam2 x₁) :
    DifferentiableAt ℂ (stationaryBoundaryGlue P π (Params3.unitKernelSelectedRoot hB1 law)) x := by
  let f := Params3.unitKernelSelectedRoot hB1 law
  have hpx := arrivalPGF_nonzero_in_outer_band law hleft he hphi
  have hx0 : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hx)
  have hd := (Params3.lemma1_annulus_selected_root_holomorphic hB1 law hx hne he).1
  obtain ⟨hyN, hy0, hpy, hker⟩ := Params3.lemma1_annulus_selected_root_kernel hB1 law hx hne he hpx
  have hpole : (P.c : ℂ) * (x⁻¹ - 1) - (P.s3 : ℂ) * ((f x)⁻¹ - 1) ≠ 0 := by
    intro hp
    exact P.lemma2_no_complex_pole_in_band hB1 law hx0 hy0 hne hx hyN
      ⟨hleft, (Complex.re_le_norm x).trans_lt he⟩ hphi (mul_ne_zero hpx hpy) hker
      (sub_eq_zero.mp hp)
  exact aloha_stationary_boundaryGlue_differentiableAt law π A2 A3 hinv hA2 hA3 hm hx0 hd hy0 hyN
    hpole (Params3.lemma1_annulus_selected_root_eventually_kernel hB1 law hx hne he hpx)

private lemma arrivalPGF_nonzero_of_im_pos (law : ArrivalLaw) {lam : ℝ} (hl : 0 < lam)
    {z : ℂ} (hz : 0 < z.im) : arrivalPGF law lam z ≠ 0 := by
  cases law
  · intro h
    have hi : (arrivalPGF .bernoulli lam z).im = lam * z.im := by
      simp [arrivalPGF, Complex.mul_im]
    rw [h, Complex.zero_im] at hi
    linarith [mul_pos hl hz]
  · unfold arrivalPGF
    apply inv_ne_zero
    intro h
    have hi : ((1 : ℂ) + (lam : ℂ) * (1 - z)).im = -(lam * z.im) := by
      simp [Complex.mul_im]
    rw [h, Complex.zero_im] at hi
    linarith [mul_pos hl hz]

/-- The glued stationary boundary PGF satisfies the oblique condition
at every actual upper kernel-arc point below the equilibrium radius. -/
theorem aloha_stationary_boundaryGlue_oblique_on_upper_arc {P : Params3} (hB1 : P.Branch1)
    (law : ArrivalLaw) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (hA2 : ∀ x : ℂ, ‖x‖ ≤ 1 → complexArrivalPgf A2 x = arrivalPGF law P.lam2 x)
    (hA3 : ∀ y : ℂ, ‖y‖ ≤ 1 → complexArrivalPgf A3 y = arrivalPGF law P.lam3 y)
    {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (hdisc : P.discX law y < 0)
    (he : ‖P.xPlusCurve law y‖ < P.xEq law) :
    let x := P.xPlusCurve law y
    (P.bcCoeff x y *
      stationaryBoundaryGlue P π (Params3.unitKernelSelectedRoot hB1 law) x).im = (P.bcRhs x y).im := by
  let x := P.xPlusCurve law y
  let f := Params3.unitKernelSelectedRoot hB1 law
  by_cases hx : ‖x‖ ≤ 1
  · simpa only [stationaryBoundaryGlue, if_pos hx, stationaryNormalizedBoundary, x, f] using
      aloha_stationary_model_oblique_on_unit_arc hB1 law π A2 A3 hinv hA2 hA3 hy0 hy1 hdisc hx
  have hx' := lt_of_not_ge hx
  have hsel := Params3.lemma1_selected_root_matches_upper_arc hB1 law hy0 hy1 hdisc hx'.le he
  obtain ⟨hxim, hker, _⟩ := Params3.thm2_kernel_upper_arc hB1 law hy0 hy1 hdisc
  have hpx := arrivalPGF_nonzero_of_im_pos law P.hlam2_pos hxim
  have hne : x ≠ 1 := by
    intro h
    change 0 < x.im at hxim
    simp [h] at hxim
  have hx0 : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hx')
  obtain ⟨_, hyne, hpy, hroot⟩ := Params3.lemma1_annulus_selected_root_kernel hB1 law hx'.le hne he hpx
  change f x = (y : ℂ) at hsel
  change f x ≠ 0 at hyne
  change arrivalPGF law P.lam3 (f x) ≠ 0 at hpy
  rw [hsel] at hyne hpy
  have hden : (P.c : ℂ) * (x⁻¹ - 1) - (P.s3 : ℂ) * ((y : ℂ)⁻¹ - 1) ≠ 0 := by
    intro hp
    have hz := (P.lemma2_pole_coordinates_real hB1 law hx0 hyne (mul_ne_zero hpx hpy) hker
      (sub_eq_zero.mp hp)).1
    exact (ne_of_gt hxim) hz
  have hre : ((stationaryQueuePGF π 0 y : ℝ) : ℂ) = complexQueuePgf π 0 y := by
    simp only [stationaryQueuePGF, complexQueuePgf, Complex.ofReal_tsum, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_zero]
  change (P.bcCoeff x y * stationaryBoundaryGlue P π f x).im = (P.bcRhs x y).im
  rw [stationaryBoundaryGlue, if_neg hx, hsel]
  apply P.lemma2_part3_oblique_bc x hxim (stationaryKernelQuotient P π x y)
    ((stationaryQueuePGF π 0 y - (π (0, 0)).toReal) / (π (0, 0)).toReal)
  dsimp only [stationaryKernelQuotient]
  push_cast
  rw [hre, mul_div_cancel₀ _ hden]
  ring

open Lean Elab Command in
run_cmd do
  for n in [``aloha_stationary_boundaryGlue_differentiableAt,
      ``aloha_stationary_annulus_boundary_continuation,
      ``aloha_stationary_boundaryGlue_oblique_on_upper_arc] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
