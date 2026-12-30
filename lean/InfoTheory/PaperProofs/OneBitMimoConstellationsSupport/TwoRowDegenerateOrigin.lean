import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.GaussianTransverseBound
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowMarginalGeometry
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Isolation of the origin when the Hessian in the two received coordinates vanishes. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Filter Real Set
open scoped Topology

private noncomputable def diagonalPayoff (a b k t d : ℝ) : ℝ :=
  marginPayoff a a b k (t + d) (t - d)

private noncomputable def diagonalSlope (a b k t d : ℝ) : ℝ :=
  let u := t + d
  let v := t - d
  deriv gaussianDivergence u - deriv gaussianDivergence v -
    b * (gaussianSignDensity u * gaussianSignMean v - gaussianSignMean u * gaussianSignDensity v) -
    (2 * a + k) * (u - v)

private theorem diagonalPayoff_hasDerivAt (a b k t d : ℝ) :
    HasDerivAt (diagonalPayoff a b k t) (diagonalSlope a b k t d) d := by
  let u := t + d
  let v := t - d
  have hu := (hasDerivAt_id d).const_add t
  have hv := (hasDerivAt_id d).const_sub t
  have hf₁ := (gaussianDivergence_hasDerivAt_sign u).comp d hu
  have hf₂ := (gaussianDivergence_hasDerivAt_sign v).comp d hv
  have hm₁ := (gaussianSignMean_hasDerivAt u).comp d hu
  have hm₂ := (gaussianSignMean_hasDerivAt v).comp d hv
  have h := ((((hf₁.add hf₂).sub ((hm₁.mul hm₂).const_mul b)).sub
    ((hu.pow 2).const_mul a)).sub ((hv.pow 2).const_mul a)).add ((hu.mul hv).const_mul k)
  convert h using 1
  · funext s
    simp only [diagonalPayoff, marginPayoff, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply,
      Function.comp_apply, id_eq]
    ring
  · simp only [diagonalSlope, Function.comp_apply, id_eq, u, v,
      (gaussianDivergence_hasDerivAt_sign _).deriv, gaussianSignDensity]
    ring

private theorem diagonalSlope_hasDerivAt (a b k t d : ℝ) :
    let u := t + d
    let v := t - d
    HasDerivAt (diagonalSlope a b k t)
      (deriv (deriv gaussianDivergence) u + deriv (deriv gaussianDivergence) v - 2 * (2 * a + k) +
        b * (u * gaussianSignDensity u * gaussianSignMean v + v * gaussianSignDensity v * gaussianSignMean u +
          2 * gaussianSignDensity u * gaussianSignDensity v)) d := by
  let u := t + d
  let v := t - d
  have hu := (hasDerivAt_id d).const_add t
  have hv := (hasDerivAt_id d).const_sub t
  have hf₁ := (gaussianDivergence_deriv_hasDerivAt u).comp d hu
  have hf₂ := (gaussianDivergence_deriv_hasDerivAt v).comp d hv
  have hm₁ := (gaussianSignMean_hasDerivAt u).comp d hu
  have hm₂ := (gaussianSignMean_hasDerivAt v).comp d hv
  have he₁ := (gaussianSignDensity_hasDerivAt u).comp d hu
  have he₂ := (gaussianSignDensity_hasDerivAt v).comp d hv
  have h := (((hf₁.sub hf₂).sub (((he₁.mul hm₂).sub (hm₁.mul he₂)).const_mul b)).sub
    ((hu.sub hv).const_mul (2 * a + k)))
  have hfder (s : ℝ) := (gaussianDivergence_deriv_hasDerivAt s).deriv
  convert h using 1
  · funext s
    simp only [diagonalSlope, Pi.sub_apply, Pi.mul_apply, Function.comp_apply, id_eq]
  · simp only [Function.comp_apply, id_eq, hfder, gaussianSignDensity, u, v]
    ring

private theorem diagonalPayoff_even (a b k t d : ℝ) :
    diagonalPayoff a b k t (-d) = diagonalPayoff a b k t d := by
  simp only [diagonalPayoff, marginPayoff, ← sub_eq_add_neg, sub_neg_eq_add]
  ring

private theorem degenerate_max_near_origin_on_diagonal {b : ℝ} (hb : 0 ≤ b) :
    let a := gaussianSignDensity 0 ^ 2 / 2
    let k := b * gaussianSignDensity 0 ^ 2
    ∃ ε > 0, ∀ t d, |t| + |d| < ε →
      (∀ u v, marginPayoff a a b k u v ≤ diagonalPayoff a b k t d) → d = 0 := by
  dsimp only
  let a := gaussianSignDensity 0 ^ 2 / 2
  let k := b * gaussianSignDensity 0 ^ 2
  obtain ⟨ε, hε, hcurv⟩ := gaussian_transverse_curvature_local hb
  refine ⟨ε, hε, ?_⟩
  intro t d hsmall hmax
  have hslope0 : diagonalSlope a b k t 0 = 0 := by
    simp [diagonalSlope, mul_comm]
  have hnegative (d : ℝ) (hd : 0 < d) (hsmall : |t| + |d| < ε) :
      diagonalSlope a b k t d < 0 := by
    have hsmall' : |t| + d < ε := by rwa [abs_of_pos hd] at hsmall
    have hwithin (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) d) : |t| + |s| < ε := by
      rw [abs_of_pos hs.1]
      linarith only [hs.2, hsmall']
    have hc : Continuous (diagonalSlope a b k t) := continuous_iff_continuousAt.mpr fun s =>
      (diagonalSlope_hasDerivAt a b k t s).continuousAt
    obtain ⟨s, hs, hslope⟩ := exists_deriv_eq_slope (diagonalSlope a b k t) hd hc.continuousOn
      (fun x _ => (diagonalSlope_hasDerivAt a b k t x).differentiableAt.differentiableWithinAt)
    have hn : t + s ≠ 0 ∨ t - s ≠ 0 := by
      by_contra! hh
      linarith only [hh.1, hh.2, hs.1]
    have hvabs : |t - s| ≤ |t| + |s| := by
      simpa only [← sub_eq_add_neg, abs_neg] using abs_add_le t (-s)
    have hneg := hcurv (t + s) (t - s) ((abs_add_le t s).trans_lt (hwithin s hs))
      (hvabs.trans_lt (hwithin s hs)) hn
    rw [(diagonalSlope_hasDerivAt a b k t s).deriv, hslope0, sub_zero, sub_zero] at hslope
    have he : 2 * (2 * a + k) = 2 * gaussianSignDensity 0 ^ 2 +
        2 * b * gaussianSignDensity 0 ^ 2 := by dsimp [a, k]; ring
    have hdiv : diagonalSlope a b k t d / d < 0 := by
      rw [← hslope, he]
      linarith only [hneg]
    simpa only [zero_mul] using (div_lt_iff₀ hd).mp hdiv
  by_contra hdz
  let D := |d|
  have hD : 0 < D := abs_pos.mpr hdz
  have hsmallD : |t| + |D| < ε := by simpa [D] using hsmall
  have heq : diagonalPayoff a b k t D = diagonalPayoff a b k t d := by
    change diagonalPayoff a b k t |d| = diagonalPayoff a b k t d
    rcases le_total 0 d with hd | hd
    · rw [abs_of_nonneg hd]
    · rw [abs_of_nonpos hd, diagonalPayoff_even]
  have hlocal : IsLocalMax (diagonalPayoff a b k t) D := Eventually.of_forall fun s => by
    rw [heq]
    exact hmax (t + s) (t - s)
  exact (hnegative D hD hsmallD).ne (hlocal.hasDerivAt_eq_zero (diagonalPayoff_hasDerivAt a b k t D))

/-- A degenerate zero Hessian still cannot make the origin an accumulation
point of global maximizers for a positive definite power cost. -/
theorem marginPayoff_origin_not_accPt_degenerate {b : ℝ} (hb : 0 ≤ b)
    (hpd : b * gaussianSignDensity 0 ^ 2 < gaussianSignDensity 0 ^ 2) :
    let a := gaussianSignDensity 0 ^ 2 / 2
    let k := b * gaussianSignDensity 0 ^ 2
    let F := fun z : ℝ × ℝ => marginPayoff a a b k z.1 z.2
    ¬ AccPt (0 : ℝ × ℝ) (𝓟 {z | ∀ w, F w ≤ F z}) := by
  dsimp only
  let a := gaussianSignDensity 0 ^ 2 / 2
  let k := b * gaussianSignDensity 0 ^ 2
  let F := fun z : ℝ × ℝ => marginPayoff a a b k z.1 z.2
  let S := {z | ∀ w, F w ≤ F z}
  change ¬ AccPt (0 : ℝ × ℝ) (𝓟 S)
  intro hacc
  let G := fun t : ℝ => F (t, t)
  have hG (t : ℝ) : G t = 2 * gaussianDivergence t - b * gaussianSignMean t ^ 2 - (2 * a - k) * t ^ 2 := by
    dsimp [G, F, marginPayoff]
    ring
  have haG : AnalyticOnNhd ℝ G univ := by
    intro t _
    have h₁ : AnalyticAt ℝ (fun s => 2 * gaussianDivergence s) t :=
      analyticAt_const.fun_mul (analyticAt_gaussianDivergence t)
    have h₂ : AnalyticAt ℝ (fun s => b * gaussianSignMean s ^ 2) t :=
      analyticAt_const.fun_mul ((analyticAt_gaussianSignMean t).fun_pow 2)
    have hid : AnalyticAt ℝ (fun s : ℝ => s) t := analyticAt_id
    have h₃ : AnalyticAt ℝ (fun s : ℝ => (2 * a - k) * s ^ 2) t :=
      analyticAt_const.fun_mul (hid.fun_pow 2)
    exact ((h₁.fun_sub h₂).fun_sub h₃).congr (Eventually.of_forall fun s => (hG s).symm)
  have hS₀ : (0 : ℝ × ℝ) ∈ S := by
    have hcF : Continuous F := by
      have hf : Continuous gaussianDivergence := continuous_iff_continuousAt.mpr fun t =>
        (analyticAt_gaussianDivergence t).continuousAt
      have hm : Continuous gaussianSignMean := continuous_iff_continuousAt.mpr fun t =>
        (analyticAt_gaussianSignMean t).continuousAt
      unfold F marginPayoff
      fun_prop
    have hSc : IsClosed S := by
      have hs : S = ⋂ w, {z | F w ≤ F z} := by ext z; simp [S]
      rw [hs]
      exact isClosed_iInter fun w => isClosed_le continuous_const hcF
    exact isClosed_iff_accPt.mp hSc 0 hacc
  obtain ⟨ε, hε, hdiag⟩ := degenerate_max_near_origin_on_diagonal hb
  have hnbhd : ∀ᶠ z : ℝ × ℝ in 𝓝 0,
      |(z.1 + z.2) / 2| + |(z.1 - z.2) / 2| < ε := by
    have hc : Continuous (fun z : ℝ × ℝ => |(z.1 + z.2) / 2| + |(z.1 - z.2) / 2|) := by fun_prop
    exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using hε)
  have hfq : ∃ᶠ z in 𝓝[≠] (0 : ℝ × ℝ), z ∈ S := frequently_mem_iff_neBot.mpr hacc
  rw [frequently_nhdsWithin_iff] at hfq
  have hfq' : ∃ᶠ z in 𝓝 (0 : ℝ × ℝ), G z.1 = G 0 ∧ z.1 ∈ ({0}ᶜ : Set ℝ) := by
    refine (hfq.and_eventually hnbhd).mono ?_
    rintro z ⟨⟨hzS, hz₀⟩, hclose⟩
    let t := (z.1 + z.2) / 2
    let d := (z.1 - z.2) / 2
    have h₁ : t + d = z.1 := by dsimp [t, d]; ring
    have h₂ : t - d = z.2 := by dsimp [t, d]; ring
    have hd : d = 0 := hdiag t d hclose (fun u v => by
      simpa only [diagonalPayoff, h₁, h₂] using (hzS (u, v)))
    have hz : z = (z.1, z.1) := Prod.ext rfl (by linarith only [h₁, h₂, hd])
    refine ⟨?_, ?_⟩
    · exact (congrArg F hz).symm.trans (le_antisymm (hS₀ z) (hzS 0))
    · intro h
      apply hz₀
      rw [hz, Set.mem_singleton_iff.mp h]
      rfl
  have htend : Tendsto (fun z : ℝ × ℝ => z.1) (𝓝 0) (𝓝 (0 : ℝ)) :=
    continuous_fst.continuousAt.tendsto
  have hfqG : ∃ᶠ s in 𝓝[≠] (0 : ℝ), G s = G 0 :=
    frequently_nhdsWithin_iff.mpr (htend.frequently hfq')
  have he := haG.eq_of_frequently_eq analyticOnNhd_const hfqG
  have hp : 0 < 2 * a - k := by dsimp [a, k]; linarith only [hpd]
  let t := sqrt ((2 * log 2 + |G 0| + 1) / (2 * a - k))
  have hlog := log_pos (by norm_num : (1 : ℝ) < 2)
  have hpower : (2 * a - k) * t ^ 2 = 2 * log 2 + |G 0| + 1 := by
    dsimp only [t]
    rw [sq_sqrt (div_nonneg (by positivity) hp.le), mul_div_cancel₀ _ hp.ne']
  have hdiv : gaussianDivergence t ≤ log 2 := by
    unfold gaussianDivergence
    have hm := gaussianSignMean_mem (-t)
    have h₀ : 0 ≤ gaussianPlus (-t) := by unfold gaussianSignMean at hm; linarith only [hm.1]
    have h₁ : gaussianPlus (-t) ≤ 1 := by unfold gaussianSignMean at hm; linarith only [hm.2]
    exact sub_le_self _ (binEntropy_nonneg h₀ h₁)
  have hlt : G t < G 0 := by
    rw [hG t, hpower]
    linarith only [hdiv, neg_abs_le (G 0), mul_nonneg hb (sq_nonneg (gaussianSignMean t))]
  exact hlt.ne (congrFun he t)

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  let axioms ← Lean.collectAxioms ``marginPayoff_origin_not_accPt_degenerate
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "the origin isolation proof depends on disallowed axioms: {extra}"
