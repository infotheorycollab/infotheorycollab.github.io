import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AnalyticCircleReflection
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AnalyticTangentDisk
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! The reflected map is a local conformal chart at each point of the
base of the straightened boundary. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open Complex Filter Metric Set
open scoped ComplexConjugate Topology

/-- Circle reflection across a straightened boundary gives a holomorphic
extension with a local holomorphic inverse at every base point. -/
theorem aloha_circle_reflection_local_chart {a b r : ℝ} (hab : a < b) (hr : 0 < r)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Ioo a b ×ℂ Ioo 0 r))
    (hnorm : ∀ z ∈ Ioo a b ×ℂ Ioo 0 r, (1 / 2 : ℝ) ≤ ‖f z‖ ∧ ‖f z‖ < 1)
    (hlimit : ∀ ε > (0 : ℝ), ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ x : ℝ, x ∈ Ioo a b →
      1 - ε ≤ ‖f ((x : ℂ) + (t : ℂ) * I)‖) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (Ioo a b ×ℂ Ioo (-r) r) ∧
      EqOn H f (Ioo a b ×ℂ Ioo 0 r) ∧
      EqOn H (fun z => (conj (f (conj z)))⁻¹) (Ioo a b ×ℂ Ioo (-r) 0) ∧
      (∀ x : ℝ, x ∈ Ioo a b → ‖H (x : ℂ)‖ = 1 ∧ deriv H (x : ℂ) ≠ 0 ∧
        ∃ G : ℂ → ℂ, AnalyticAt ℂ G (H (x : ℂ)) ∧
          (∀ᶠ z in 𝓝 (x : ℂ), G (H z) = z) ∧
          (∀ᶠ w in 𝓝 (H (x : ℂ)), H (G w) = w) ∧
          (∀ᶠ w in 𝓝 (H (x : ℂ)), ‖w‖ < 1 → G w ∈ Ioo a b ×ℂ Ioo 0 r)) := by
  obtain ⟨H, hH, htop, hbot, hbd⟩ := aloha_circle_reflection hab hr hf hnorm hlimit
  refine ⟨H, hH, htop, hbot, fun x hx => ?_⟩
  let s := min (x - a) (min (b - x) (r / 2))
  have hs : 0 < s := lt_min (sub_pos.mpr hx.1)
    (lt_min (sub_pos.mpr hx.2) (div_pos hr (by norm_num)))
  have hsL : s ≤ x - a := min_le_left ..
  have hsR : s ≤ b - x := (min_le_right ..).trans (min_le_left ..)
  have hsT : s ≤ r / 2 := (min_le_right ..).trans (min_le_right ..)
  have hsub : ball ((x : ℂ) + (s : ℂ) * I) s ⊆ Ioo a b ×ℂ Ioo 0 r := by
    intro z hz
    have hzn : ‖z - ((x : ℂ) + (s : ℂ) * I)‖ < s := by
      simpa only [mem_ball, dist_eq_norm] using hz
    have hRe := (Complex.abs_re_le_norm _).trans_lt hzn
    have hIm := (Complex.abs_im_le_norm _).trans_lt hzn
    have hRe' : |z.re - x| < s := by
      simpa only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] using hRe
    have hIm' : |z.im - s| < s := by
      simpa only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add] using hIm
    exact ⟨⟨by linarith [(abs_lt.mp hRe').1], by linarith [(abs_lt.mp hRe').2]⟩,
      ⟨by linarith [(abs_lt.mp hIm').1], by linarith [(abs_lt.mp hIm').2]⟩⟩
  have hbox : Ioo a b ×ℂ Ioo 0 r ⊆ Ioo a b ×ℂ Ioo (-r) r :=
    fun _ hz => ⟨hz.1, (neg_neg_of_pos hr).trans hz.2.1, hz.2.2⟩
  have hxU : (x : ℂ) ∈ Ioo a b ×ℂ Ioo (-r) r := ⟨by simpa using hx, by simpa using hr⟩
  have hD := hH.differentiableAt ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hxU)
  have hDn := aloha_tangent_disk_deriv_ne_zero (F := H) (p := (x : ℂ)) (n := I)
    hs Complex.norm_I (hbd x hx) hD (hH.mono (hsub.trans hbox)) (by
      intro z hz
      rw [mem_ball_zero_iff, htop (hsub hz)]
      exact (hnorm z (hsub hz)).2)
  have hA := hH.analyticAt ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hxU)
  let G := hA.hasStrictDerivAt.localInverse H (deriv H _) _ hDn
  have hGA : AnalyticAt ℂ G (H (x : ℂ)) := hA.analyticAt_localInverse hDn
  have hGL : ∀ᶠ z in 𝓝 (x : ℂ), G (H z) = z :=
    HasStrictDerivAt.eventually_left_inverse hA.hasStrictDerivAt hDn
  have hGR : ∀ᶠ w in 𝓝 (H (x : ℂ)), H (G w) = w :=
    HasStrictDerivAt.eventually_right_inverse hA.hasStrictDerivAt hDn
  refine ⟨hbd x hx, hDn, G, hGA, hGL, hGR, ?_⟩
  have hGx : G (H (x : ℂ)) = (x : ℂ) := hGL.self_of_nhds
  have hGbox : ∀ᶠ w in 𝓝 (H (x : ℂ)), G w ∈ Ioo a b ×ℂ Ioo (-r) r := by
    apply hGA.continuousAt.eventually_mem
    rw [hGx]
    exact (isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hxU
  filter_upwards [hGbox, hGR] with w hw hg hwN
  have hGpos : 0 < (G w).im := by
    rcases lt_trichotomy (G w).im 0 with hl | he | hp
    · have hwL : G w ∈ Ioo a b ×ℂ Ioo (-r) 0 := ⟨hw.1, hw.2.1, hl⟩
      have hwR : conj (G w) ∈ Ioo a b ×ℂ Ioo 0 r := ⟨by simpa using hw.1, by
        change 0 < (conj (G w)).im ∧ (conj (G w)).im < r
        rw [Complex.conj_im]
        exact ⟨neg_pos.mpr hl, neg_lt.mpr hw.2.1⟩⟩
      have hp : 0 < ‖f (conj (G w))‖ := (by norm_num : 0 < (1 / 2 : ℝ)).trans_le (hnorm _ hwR).1
      have hNg : 1 < ‖H (G w)‖ := by
        rw [hbot hwL, norm_inv, Complex.norm_conj]
        exact (one_lt_inv₀ hp).mpr (hnorm _ hwR).2
      rw [hg] at hNg
      exact (hwN.not_ge hNg.le).elim
    · have hreal : (((G w).re : ℝ) : ℂ) = G w := Complex.ext (by simp) (by simp [he])
      have hNg := hbd (G w).re hw.1
      rw [hreal, hg] at hNg
      linarith
    · exact hp
  exact ⟨hw.1, hGpos, hw.2.2⟩

open Lean Elab Command in
run_cmd do
  let n := ``aloha_circle_reflection_local_chart
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
