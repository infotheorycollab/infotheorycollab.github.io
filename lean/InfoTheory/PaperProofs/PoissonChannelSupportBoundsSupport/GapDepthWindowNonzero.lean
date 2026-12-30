import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.GapDepthFull
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.EntireGapSecondDeriv
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Continuity at zero and nonvanishing somewhere in every root window. -/

open Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

open InfoTheory InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

private theorem gap_logMoment_bound {lam₀ A : ℝ} (hlam : 0 ≤ lam₀) (hA : 0 < A)
    (opt : ShamaiOptimizer lam₀ A) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℕ,
      |Real.log (outputMoment lam₀ opt.pts opt.w y)| ≤ M * (1 + (y : ℝ) + (y : ℝ) ^ 2) := by
  obtain ⟨C, hC, hCbound⟩ := abs_log_optQ_quad_bound hlam hA opt
  refine ⟨2 * C + 1, by positivity, fun y => ?_⟩
  have hN : 1 ≤ (y.factorial : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos y)
  have hQ := opt.optQ_pos hlam hA y
  change |Real.log ((y.factorial : ℝ) * opt.optQ y)| ≤ _
  rw [Real.log_mul (by positivity) hQ.ne']
  have hf : |Real.log (y.factorial : ℝ)| ≤ (y : ℝ) ^ 2 := by
    rw [abs_of_nonneg (Real.log_nonneg hN)]
    exact poissonLog_factorial_le_sq y
  refine (abs_add_le _ _).trans ((add_le_add hf (hCbound y)).trans ?_)
  nlinarith only [mul_nonneg hC.le (sq_nonneg (y : ℝ)), hC.le, Nat.cast_nonneg (α := ℝ) y]

/-- The analytic gap restricted to real root coordinates is continuous, including at zero. -/
theorem continuous_poisson_real_root_gap {lam₀ A : ℝ} (hlam : 0 ≤ lam₀) (hA : 0 < A)
    (opt : ShamaiOptimizer lam₀ A) :
    Continuous (fun t : ℝ => complexRootGap lam₀ opt.pts opt.w (dtpcCapNats lam₀ A A) (t : ℂ)) := by
  obtain ⟨M, hM, hℓ⟩ := gap_logMoment_bound hlam hA opt
  let u (t : ℝ) := t ^ 2 / 4
  have hu : Continuous u := by unfold u; fun_prop
  have huC : Continuous (fun t => (u t : ℂ)) := Complex.continuous_ofReal.comp hu
  let g (v : ℂ) := ∑' y : ℕ, complexPoissonPmf v y * (Real.log (outputMoment lam₀ opt.pts opt.w y) : ℂ)
  have hgdiff : Differentiable ℂ g :=
    differentiableOn_univ.mp (analyticOnNhd_complexPoissonExpectation hM hℓ).differentiableOn
  have hg : Continuous g := hgdiff.continuous
  have hEq (t : ℝ) : complexRootGap lam₀ opt.pts opt.w (dtpcCapNats lam₀ A A) (t : ℂ) =
      ((u t * Real.log (u t) : ℝ) : ℂ) - (u t : ℂ) - g (u t) - (dtpcCapNats lam₀ A A : ℂ) := by
    have hcast : (t : ℂ) ^ 2 / 4 = ((u t : ℝ) : ℂ) := by unfold u; push_cast; rfl
    unfold complexRootGap
    dsimp only
    rw [hcast, ← Complex.ofReal_log (show 0 ≤ u t by unfold u; positivity), Complex.ofReal_mul]
  simp_rw [hEq]
  exact (((Complex.continuous_ofReal.comp (Real.continuous_mul_log.comp hu)).sub huC).sub
    (hg.comp huC)).sub continuous_const

/-- The root gap cannot vanish identically on a unit window with nonnegative left end. -/
theorem poisson_real_root_gap_nonzero_in_window {lam₀ A : ℝ} (hlam : 0 ≤ lam₀) (hA : 1 ≤ A)
    (opt : ShamaiOptimizer lam₀ A) {s : ℝ} (hs : 1 / 2 ≤ s) :
    ∃ t ∈ Ioo (s - 1 / 2) (s + 1 / 2),
      complexRootGap lam₀ opt.pts opt.w (dtpcCapNats lam₀ A A) (t : ℂ) ≠ 0 := by
  let f := complexRootGap lam₀ opt.pts opt.w (dtpcCapNats lam₀ A A)
  let I : Set ℝ := Ioo (s - 1 / 2) (s + 1 / 2)
  let T : Set ℂ := Complex.ofReal '' I
  change ∃ t ∈ I, f (t : ℂ) ≠ 0
  by_contra hwindow
  have hzero (z : ℂ) (hz : z ∈ T) : f z = 0 := by
    obtain ⟨t, ht, rfl⟩ := hz
    by_contra hn
    exact hwindow ⟨t, ht, hn⟩
  have hsI : s ∈ I := by
    change s - 1 / 2 < s ∧ s < s + 1 / 2
    constructor <;> linarith
  have hsT : (s : ℂ) ∈ T := ⟨s, hsI, rfl⟩
  have hT : IsPreconnected T :=
    isPreconnected_Ioo.image Complex.ofReal Complex.continuous_ofReal.continuousOn
  have hnT : T.Nontrivial := by
    have hm : s + 1 / 4 ∈ I := by
      change s - 1 / 2 < s + 1 / 4 ∧ s + 1 / 4 < s + 1 / 2
      constructor <;> linarith
    refine ⟨(s : ℂ), hsT, ((s + 1 / 4 : ℝ) : ℂ), ⟨s + 1 / 4, hm, rfl⟩, ?_⟩
    intro he
    have h := congrArg Complex.re he
    simp only [Complex.ofReal_re] at h
    linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] (s : ℂ), z ∈ T :=
    frequently_mem_iff_neBot.mpr (hT.preperfect_of_nontrivial hnT _ hsT)
  obtain ⟨_, _, hlocal⟩ := theorem7_part2_local_atom_count_optimizer hlam
  have hAll := (hlocal hA opt).1.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_halfSpace_re_gt 0).isPreconnected (show 0 < (s : ℂ).re by simpa using (by linarith : 0 < s))
    (hfreq.mono hzero)
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  obtain ⟨M, hM, hℓ⟩ := gap_logMoment_bound hlam hA₀ opt
  let L (u : ℝ) := poissonKL u opt.optQ
  have hconst (u : ℝ) (hu : 0 < u) : L u = dtpcCapNats lam₀ A A := by
    let t := 2 * Real.sqrt u
    have ht : 0 < t := by unfold t; positivity
    have htu : t ^ 2 / 4 = u := by unfold t; rw [mul_pow, Real.sq_sqrt hu.le]; ring
    have hz : f (t : ℂ) = 0 := hAll (show 0 < (t : ℂ).re by simpa using ht)
    change complexRootGap lam₀ opt.pts opt.w (dtpcCapNats lam₀ A A) (t : ℂ) = 0 at hz
    rw [complexRootGap_ofReal ht opt.pts (fun i => (opt.pts_mem i).1) hlam opt.w
      (opt.optQ_pos hlam hA₀) hM hℓ, htu, Complex.ofReal_eq_zero] at hz
    exact sub_eq_zero.mp hz
  have hd (u : ℝ) (hu : 0 < u) : deriv L u = 0 := by
    have hc : L =ᶠ[𝓝 u] fun _ => dtpcCapNats lam₀ A A :=
      (show ∀ᶠ v in 𝓝 u, v ∈ Ioi 0 from Ioi_mem_nhds hu).mono fun v hv => hconst v hv
    rw [hc.deriv_eq, deriv_const]
  have hdd (u : ℝ) (hu : 0 < u) : deriv (deriv L) u = 0 := by
    have hc : deriv L =ᶠ[𝓝 u] fun _ => (0 : ℝ) :=
      (show ∀ᶠ v in 𝓝 u, v ∈ Ioi 0 from Ioi_mem_nhds hu).mono fun v hv => hd v hv
    rw [hc.deriv_eq, deriv_const]
  let G (x : ℝ) := (entireGapSecondDeriv opt (x : ℂ)).re
  have hG : Continuous G := Complex.continuous_re.comp
    ((entireGapSecondDeriv_differentiable_and_growth hlam hA₀ opt).1.continuous.comp
      Complex.continuous_ofReal)
  have he : G =ᶠ[𝓝[>] (0 : ℝ)] fun _ => (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have he := (entireGapSecondDeriv_real_eq hlam hA₀ opt u hu).2.2
    change G u = u * deriv (deriv L) u at he
    rw [he, hdd u hu, mul_zero]
  have ht : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 (G 0)) := hG.continuousWithinAt
  have ht₀ : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := tendsto_const_nhds.congr' he.symm
  have hc := tendsto_nhds_unique ht ht₀
  simpa [G, entireGapSecondDeriv_zero] using hc

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for result in #[``InfoTheory.PaperProofs.PoissonChannelSupportBounds.continuous_poisson_real_root_gap,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poisson_real_root_gap_nonzero_in_window] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
