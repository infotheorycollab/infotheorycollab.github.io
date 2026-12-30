import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AnalyticLineGluing
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AnalyticBoxPrimitive
import Mathlib.Analysis.Complex.RealDeriv

/-! Holomorphic extension across a line when the two bounded functions
have vanishing uniform differences at opposite heights. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Interval NNReal Topology

private theorem primitive_horizontal_difference {a b c d : ℝ} {f F : ℂ → ℂ}
    (hf : ContinuousOn f (Ioo a b ×ℂ Ioo c d))
    (hF : ∀ z ∈ Ioo a b ×ℂ Ioo c d, HasDerivAt F (f z) z)
    {x y t : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (ht : t ∈ Ioo c d) :
    (∫ u in x..y, f ((u : ℂ) + (t : ℂ) * I)) =
      F ((y : ℂ) + (t : ℂ) * I) - F ((x : ℂ) + (t : ℂ) * I) := by
  have hm : MapsTo (fun u : ℝ => (u : ℂ) + (t : ℂ) * I) [[x, y]] (Ioo a b ×ℂ Ioo c d) := by
    intro u hu
    exact ⟨by simpa [Complex.add_re, Complex.mul_re] using ordConnected_Ioo.uIcc_subset hx hy hu,
      by simpa [Complex.add_im, Complex.mul_im] using ht⟩
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u : ℝ => F ((u : ℂ) + (t : ℂ) * I))
    (f' := fun u : ℝ => f ((u : ℂ) + (t : ℂ) * I)) (fun u hu => ?_)
    ((hf.comp (by fun_prop) hm).intervalIntegrable)
  have hder := (hF _ (hm hu)).comp (u : ℂ) ((hasDerivAt_id _).add_const ((t : ℂ) * I))
  simpa using hder.comp_ofReal

/-- If corresponding values on opposite sides of a horizontal line
have uniformly vanishing differences as the heights tend to zero, the
bounded holomorphic halves are restrictions of one holomorphic function. -/
theorem aloha_analytic_trace_glue {a b r : ℝ} (hab : a < b) (hr : 0 < r)
    {f g : ℂ → ℂ} {M N : ℝ≥0}
    (hf : DifferentiableOn ℂ f (Ioo a b ×ℂ Ioo 0 r))
    (hg : DifferentiableOn ℂ g (Ioo a b ×ℂ Ioo (-r) 0))
    (hM : ∀ z ∈ Ioo a b ×ℂ Ioo 0 r, ‖f z‖₊ ≤ M)
    (hN : ∀ z ∈ Ioo a b ×ℂ Ioo (-r) 0, ‖g z‖₊ ≤ N)
    (hmatch : ∀ ε > (0 : ℝ), ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ x : ℝ, x ∈ Ioo a b →
      ‖f ((x : ℂ) + (t : ℂ) * I) - g ((x : ℂ) - (t : ℂ) * I)‖ ≤ ε) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (Ioo a b ×ℂ Ioo (-r) r) ∧
      EqOn H f (Ioo a b ×ℂ Ioo 0 r) ∧ EqOn H g (Ioo a b ×ℂ Ioo (-r) 0) := by
  obtain ⟨F, hF, hDF⟩ := aloha_bounded_box_primitive hab hr hf hM
  obtain ⟨G, hG, hDG⟩ := aloha_bounded_box_primitive hab (neg_neg_of_pos hr) hg hN
  let o := (a + b) / 2
  have ho : o ∈ Ioo a b := ⟨by dsimp [o]; linarith, by dsimp [o]; linarith⟩
  let E := fun x : ℝ => F x - F o - (G x - G o)
  have hE (x : ℝ) (hx : x ∈ Ioo a b) : E x = 0 := by
    let D := fun t : ℝ => F ((x : ℂ) + (t : ℂ) * I) - F ((o : ℂ) + (t : ℂ) * I) -
      (G ((x : ℂ) - (t : ℂ) * I) - G ((o : ℂ) - (t : ℂ) * I))
    have hDc : Continuous D := by dsimp [D]; fun_prop
    have hD0 : D 0 = E x := by simp [D, E]
    have hDf : Tendsto (fun t => ‖D t‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖E x‖) := by
      rw [← hD0]
      exact (hDc.continuousAt.tendsto.norm).mono_left nhdsWithin_le_nhds
    by_contra hE'
    have hpos : 0 < ‖E x‖ := norm_pos_iff.mpr hE'
    let ε := ‖E x‖ / (2 * (|x - o| + 1))
    have hε : 0 < ε := div_pos hpos (by positivity)
    have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖D t‖ ≤ ε * |x - o| := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hr), hmatch ε hε]
        with t ht0 htr htM
      have ht : t ∈ Ioo 0 r := ⟨ht0, htr⟩
      have hnt : -t ∈ Ioo (-r) 0 := ⟨neg_lt_neg ht.2, neg_neg_of_pos ht.1⟩
      have htop := primitive_horizontal_difference hf.continuousOn hDF ho hx ht
      have hbot := primitive_horizontal_difference hg.continuousOn hDG ho hx hnt
      simp only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at hbot
      have hith {l u : ℝ} {T : Set ℝ} {k : ℂ → ℂ} (hk : ContinuousOn k (Ioo a b ×ℂ T))
          (hl : l ∈ Ioo a b) (hu : u ∈ Ioo a b) {s : ℝ} (hs : s ∈ T) :
          IntervalIntegrable (fun v : ℝ => k ((v : ℂ) + (s : ℂ) * I)) volume l u := by
        refine (hk.comp (by fun_prop) ?_).intervalIntegrable
        intro v hv
        exact ⟨by simpa [Complex.add_re, Complex.mul_re] using ordConnected_Ioo.uIcc_subset hl hu hv,
          by simpa [Complex.add_im, Complex.mul_im] using hs⟩
      have hift := hith hf.continuousOn ho hx ht
      have higt := hith hg.continuousOn ho hx hnt
      simp only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at higt
      rw [show D t = ∫ u in o..x, (f ((u : ℂ) + (t : ℂ) * I) -
          g ((u : ℂ) - (t : ℂ) * I)) by
        rw [intervalIntegral.integral_sub hift higt, htop, hbot] <;> rfl]
      simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
        (a := o) (b := x) (fun u hu => htM u (ordConnected_Ioo.uIcc_subset ho hx (uIoc_subset_uIcc hu)))
    have hle := le_of_tendsto hDf he
    have hlt : ε * |x - o| < ‖E x‖ := by
      dsimp [ε]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (|x - o| + 1))]
      exact mul_lt_mul_of_pos_left (by linarith [abs_nonneg (x - o)]) hpos
    exact hlt.not_ge hle
  let k := F o - G o
  let L : ℂ → ℂ := fun z => if 0 ≤ z.im then F z else G z + k
  let U := Ioo a b ×ℂ Ioo (-r) r
  have hU : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hLc : ContinuousOn L U := by
    refine ContinuousOn.if ?_ hF.continuousOn (hG.add continuous_const).continuousOn
    rintro z ⟨hzu, hfrontier⟩
    have him : z.im = 0 := by simpa only [Complex.frontier_setOfPred_le_im, mem_setOf_eq] using hfrontier
    have hz : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simp [him])
    have hzE := hE z.re hzu.1
    dsimp [E] at hzE
    rw [hz] at hzE
    dsimp [k]
    linear_combination hzE
  have hLplus (z : ℂ) (hz : z ∈ Ioo a b ×ℂ Ioo 0 r) : HasDerivAt L (f z) z := by
    apply (hDF z hz).congr_of_eventuallyEq
    filter_upwards [continuousAt_const.eventually_lt continuous_im.continuousAt (by
      exact hz.2.1 : 0 < z.im)] with w hw
    exact if_pos hw.le
  have hLminus (z : ℂ) (hz : z ∈ Ioo a b ×ℂ Ioo (-r) 0) : HasDerivAt L (g z) z := by
    apply ((hDG z hz).add_const k).congr_of_eventuallyEq
    filter_upwards [continuous_im.continuousAt.eventually_lt continuousAt_const (by
      exact hz.2.2 : z.im < 0)] with w hw
    exact if_neg hw.not_ge
  have hL : DifferentiableOn ℂ L U := aloha_analytic_line_glue hU hLc (by
    intro z hz hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hLminus z ⟨hz.1, hz.2.1, h⟩).differentiableAt
    · exact (hLplus z ⟨hz.1, h, hz.2.2⟩).differentiableAt)
  exact ⟨deriv L, hL.deriv hU, fun z hz => (hLplus z hz).deriv,
    fun z hz => (hLminus z hz).deriv⟩

open Lean Elab Command in
run_cmd do
  let n := ``aloha_analytic_trace_glue
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
