import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricPoissonAnalyticKappa
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricPoissonBarrierCompare
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricBarrierResidual
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricPoissonStationaryOblique

/-! The upper frontier of the symmetric Poisson graph supports both
the canonical stationary equation and the one-pole oblique majorant. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

open Complex Metric Set

theorem symmetric_poisson_upper_frontier_arc {lam s : ℝ} (hl : 0 < lam)
    (hls : lam < s) (hl1 : lam ≤ 1) {z : ℂ}
    (hz : z ∈ frontier (symmetricGraphDomain (symmetricPoissonGraphHeight lam s)))
    (hi : 0 < z.im) :
    ∃ u ∈ Ioo 0 (poissonArcEndpoint lam s), z = poissonArcPoint lam s u := by
  obtain ⟨_, hY0, hY1, _, _, _, _, _, hfront, harc⟩ :=
    symmetric_poisson_graph_domain hl hls hl1
  rw [hfront] at hz
  have hX : z.re ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hz.1.1 ?_, lt_of_le_of_ne hz.1.2 ?_⟩
    · intro he
      have h := hz.2
      rw [← he, hY0, abs_of_pos hi] at h
      exact hi.ne' h
    · intro he
      have h := hz.2
      rw [he, hY1, abs_of_pos hi] at h
      exact hi.ne' h
  let u := symmetricPoissonGraphU lam s z.re
  have hu : u ∈ Ioo 0 (poissonArcEndpoint lam s) := by
    have hs : 0 < 2*s := by positivity [hl.trans hls]
    refine ⟨div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr
      (by positivity [sub_pos.mpr hX.2]))) hs, ?_⟩
    apply (div_lt_div_iff_of_pos_right hs).2
    apply sub_lt_sub_right
    apply Real.exp_lt_exp.mpr
    nlinarith [mul_pos hl hX.1]
  refine ⟨u, hu, ?_⟩
  rw [harc _ hX]
  apply Complex.ext
  · simp [Complex.mul_re]
  · simpa only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add] using
      (abs_of_pos hi).symm.trans hz.2

theorem symmetric_poisson_graph_closure_norm_le_one {lam s : ℝ} (hl : 0 < lam)
    (hls : lam < s) (hl1 : lam ≤ 1) {z : ℂ}
    (hz : z ∈ closure (symmetricGraphDomain (symmetricPoissonGraphHeight lam s))) :
    ‖z‖ ≤ 1 := by
  obtain ⟨hY, hY0, hY1, hYpos, _⟩ := symmetric_poisson_graph_domain hl hls hl1
  rw [symmetricGraphDomain_closure _ hY hY0 hY1 hYpos] at hz
  have hU : 0 ≤ symmetricPoissonGraphU lam s z.re := by
    apply div_nonneg _ (by positivity [hl.trans hls])
    exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr
      (by positivity [sub_nonneg.mpr hz.1.2]))
  have hQ : symmetricPoissonGraphQ lam s z.re ≤ z.re := by
    apply (div_le_iff₀ (by positivity : 0 < 1 + symmetricPoissonGraphU lam s z.re)).2
    nlinarith [mul_nonneg hz.1.1 hU]
  have hRad : 0 ≤ symmetricPoissonGraphRadicand lam s z.re := by
    rcases hz.1.1.eq_or_lt with h₀ | h₀
    · rw [← h₀, (symmetric_poisson_graph_endpoint_values lam s).1]
    rcases hz.1.2.eq_or_lt with h₁ | h₁
    · rw [h₁, (symmetric_poisson_graph_endpoint_values lam s).2.1]
    exact (symmetric_poisson_graph_radicand_pos hl hls hl1 ⟨h₀, h₁⟩).le
  have him := hz.2
  rw [symmetric_poisson_graph_height_eq_sqrt hz.1] at him
  have him2 := pow_le_pow_left₀ (abs_nonneg _) him 2
  rw [sq_abs, Real.sq_sqrt hRad] at him2
  have hnorm := Complex.sq_norm z
  rw [Complex.normSq_apply] at hnorm
  unfold symmetricPoissonGraphRadicand at him2
  nlinarith [norm_nonneg z, hz.1.2]

theorem symmetric_poisson_canonical_frontier_oblique (P : Params3)
    (hp : P.p3 = P.p2) (hl : P.lam3 = P.lam2) (hs2 : P.lam2 < P.s2)
    (hs3 : P.lam3 < P.s3) {z : ℂ}
    (hz : z ∈ frontier (symmetricGraphDomain (symmetricPoissonGraphHeight P.lam2 P.s2)))
    (hi : 0 < z.im) :
    let π := alohaCanonicalStationaryLaw P alohaPoissonFamily alohaPoissonFamily hs2 hs3
    let H := (complexQueuePgf π z 0 - (π (0, 0)).toReal) / (π (0, 0)).toReal
    let κ := symmetricPoissonBoundaryKappa z
    H.im + (2 * P.p2 - 1) * κ * H.re = (1 - P.p2) * κ := by
  have hl1 : P.lam2 ≤ 1 := by linarith [P.s2_add_s3_lt_one, P.s3_pos]
  obtain ⟨u, hu, rfl⟩ := symmetric_poisson_upper_frontier_arc P.hlam2_pos hs2 hl1 hz hi
  simpa only [symmetric_poisson_boundary_kappa_reciprocal hi.ne'] using
    aloha_poisson_canonical_symmetric_oblique P hp hl hs2 hs3 hu

theorem symmetric_poisson_frontier_barrier {p r s lam y : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) (hr : 0 < r) (hrp : r ≤ p)
    (hs : s = r * (1-p)) (hl : 0 < lam) (hls : lam < s) (hl₁ : lam < 1)
    (hy : 1 < y) (hroot : (lam/(s*(1-lam)))*y^2 +
      (2*p-1)*(lam/(s*(1-lam)))*(lam/(s-lam))*y-lam/(s-lam) = 0)
    {z : ℂ} (hz : z ∈ frontier (symmetricGraphDomain (symmetricPoissonGraphHeight lam s)))
    (hi : 0 < z.im) :
    let κ := symmetricPoissonBoundaryKappa z
    let Ψ := symmetricBarrierPsi ((1-p)*(lam/(s*(1-lam)))*y) (1-1/y)
    (1-p)*κ ≤ (Ψ z).im + (2*p-1)*κ*(Ψ z).re := by
  obtain ⟨u, hu, hzArc⟩ := symmetric_poisson_upper_frontier_arc hl hls hl₁.le hz hi
  let X := poissonArcX lam s u
  let g := 1 - 1/y
  let R := (1-p)*(lam/(s*(1-lam)))*y
  let w := 1+u
  let α := w-(2*p-1)*u*(w-g)/w
  let β := 2*g-g^2/w
  let q := Complex.normSq z
  have hw : 0 < w := by dsimp [w]; linarith [hu.1]
  have hy0 := zero_lt_one.trans hy
  have hg0 : 0 ≤ g := sub_nonneg.mpr ((div_le_one hy0).2 hy.le)
  have hg1 : g < 1 := sub_lt_self _ (one_div_pos.mpr hy0)
  have hX : z.re = X := by rw [hzArc]; rfl
  obtain ⟨_, _, _, hcoords⟩ := symmetric_poisson_arc_coordinates hl hls hl₁.le
  obtain ⟨_, _, hrad⟩ := hcoords u hu
  have hq : q = X/w := by
    dsimp only [q, X, w]
    rw [hzArc, Complex.normSq_apply]
    change poissonArcX lam s u * poissonArcX lam s u +
      Real.sqrt (poissonArcX lam s u / (1+u) - poissonArcX lam s u^2) *
        Real.sqrt (poissonArcX lam s u / (1+u) - poissonArcX lam s u^2) = _
    nlinarith only [Real.sq_sqrt hrad.le]
  have hwq : w*q = X := by rw [hq, mul_div_cancel₀ _ hw.ne']
  have hqX : z.re = (1+u)*q := hX.trans hwq.symm
  have hB : (1 - (1+u)^2*q) + (2*p-1)*u*q*(1+u-g) = 1-α*X := by
    change (1 - w^2*q) + (2*p-1)*u*q*(w-g) = 1-α*X
    rw [← hwq]
    dsimp only [α]
    field_simp [hw.ne']
    <;> ring
  have hD : 1 - 2*g*z.re + g^2*q = 1-β*X := by
    rw [hX, hq]
    dsimp only [β]
    ring
  have hDpos : 0 < 1 - 2*g*z.re + g^2*q := by
    have hNorm := symmetric_poisson_graph_closure_norm_le_one hl hls hl₁.le
      (frontier_subset_closure hz)
    have hn : 1 - (g : ℂ)*z ≠ 0 := by
      intro h
      have hgg : g * ‖z‖ = 1 := by
        have h' := congrArg norm (sub_eq_zero.mp h)
        simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hg0] using h'.symm
      have hle : g * ‖z‖ ≤ g := mul_le_of_le_one_right hg0 hNorm
      linarith
    have hEq : Complex.normSq (1 - (g : ℂ)*z) = 1 - 2*g*z.re + g^2*q := by
      simp only [Complex.normSq_sub, Complex.normSq_one, map_mul, Complex.normSq_ofReal,
        Complex.conj_ofReal, one_mul, Complex.mul_re, Complex.conj_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, q]
      ring
    exact hEq ▸ Complex.normSq_pos.mpr hn
  obtain ⟨hden, hratio⟩ := symmetric_poisson_barrier_ratio_le hp hp₁ hr hrp hs hl hls hl₁ hy hu hroot
  have hκ : symmetricPoissonBoundaryKappa z = u*q/z.im := by
    change (z.re - q)/z.im = _
    rw [hqX]
    ring
  dsimp only
  rw [hκ]
  refine symmetric_barrier_residual_of_ratio hi hg1 hqX (hB.symm ▸ hden) hDpos ?_
  rw [hB, hD]
  calc
    _ = (1-p)/(1-g)*u*((1-β*X)/(1-α*X)) := by ring
    _ ≤ R := hratio

open Lean Elab Command in
run_cmd do
  for n in [``symmetric_poisson_upper_frontier_arc, ``symmetric_poisson_graph_closure_norm_le_one,
      ``symmetric_poisson_canonical_frontier_oblique, ``symmetric_poisson_frontier_barrier] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
