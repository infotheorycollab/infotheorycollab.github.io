import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Curvature of the reduced transition objective

For the optimized endpoint weight and stationary middle location, the
remaining variable is the middle weight. At its stationary branch the
envelope derivative and symmetry of the Hessian yield the exact curvature
gain.
-/

open Filter Set
open scoped ContDiff Topology

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private theorem hasDerivAt_partial_along {J : ℝ × ℝ → ℝ} {x v : ℝ × ℝ}
    {a : ℝ} {γ : ℝ → ℝ × ℝ} (hJ : ContDiffAt ℝ 2 J x)
    (hγ : HasDerivAt γ v a) (hx : γ a = x) (e : ℝ × ℝ) :
    HasDerivAt (fun t => fderiv ℝ J (γ t) e)
      (fderiv ℝ (fderiv ℝ J) x v e) a := by
  have hd := (hJ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he := (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp x hd.hasFDerivAt
  exact he.comp_hasDerivAt_of_eq a hγ hx.symm

/-- The reduced mutual-information objective gives the middle-weight slope
and the exact second derivative of the gain over its binary face. -/
theorem ternaryReduced_gain_curvature {J : ℝ × ℝ → ℝ} {q : ℝ → ℝ}
    {a₀ g S : ℝ} (hJ : ContDiffAt ℝ 2 J (a₀, 0)) (hq : ContDiffAt ℝ 2 q a₀)
    (hq₀ : q a₀ = 0) (hS : 0 < S)
    (hcross : HasDerivAt (fun a => fderiv ℝ J (a, 0) (0, 1)) g a₀)
    (hcurv : fderiv ℝ (fderiv ℝ J) (a₀, 0) (0, 1) (0, 1) = -S)
    (hstationary : ∀ᶠ a in 𝓝 a₀, fderiv ℝ J (a, q a) (0, 1) = 0) :
    let Δ := fun a => J (a, q a) - J (a, 0)
    HasDerivAt q (g / S) a₀ ∧ ContDiffAt ℝ 2 Δ a₀ ∧ Δ a₀ = 0 ∧
      HasDerivAt Δ 0 a₀ ∧ HasDerivAt (deriv Δ) (g ^ 2 / S) a₀ := by
  intro Δ
  let x := (a₀, (0 : ℝ))
  let e₁ : ℝ × ℝ := (1, 0)
  let e₂ : ℝ × ℝ := (0, 1)
  let H := fderiv ℝ (fderiv ℝ J) x
  let γ := fun a => (a, q a)
  let γ₀ := fun a : ℝ => (a, (0 : ℝ))
  have hγ₀x : γ₀ a₀ = x := rfl
  have hγx : γ a₀ = x := by simp [γ, x, hq₀]
  have hγ_cont : ContDiffAt ℝ 2 γ a₀ := contDiffAt_id.prodMk hq
  have hγ₀_cont : ContDiffAt ℝ 2 γ₀ a₀ := contDiffAt_id.prodMk contDiffAt_const
  have hγ₀' (a : ℝ) : HasDerivAt γ₀ e₁ a :=
    (hasDerivAt_id a).prodMk (hasDerivAt_const a 0)
  have hγ' (a : ℝ) (h : DifferentiableAt ℝ q a) :
      HasDerivAt γ (1, deriv q a) a := (hasDerivAt_id a).prodMk h.hasDerivAt
  have hdir (z : ℝ) : (1, z) = e₁ + z • e₂ := by
    simp [e₁, e₂]
  have hmixed : H e₁ e₂ = g :=
    (hasDerivAt_partial_along hJ (hγ₀' a₀) hγ₀x e₂).unique hcross
  have hmixSymm : H e₂ e₁ = g :=
    (hJ.isSymmSndFDerivAt (by simp)).eq e₂ e₁ |>.trans hmixed
  have hq1 := hq.differentiableAt (by norm_num : (2 : ℕ∞ω) ≠ 0)
  have hzero := hasDerivAt_partial_along hJ (hγ' a₀ hq1) hγx e₂
  have hzero' : H (1, deriv q a₀) e₂ = 0 := by
    apply hzero.unique
    exact (hasDerivAt_const a₀ (0 : ℝ)).congr_of_eventuallyEq hstationary
  have hqSlope : deriv q a₀ = g / S := by
    rw [hdir, map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul, hmixed, show H e₂ e₂ = -S from hcurv] at hzero'
    apply (eq_div_iff hS.ne').2
    linarith only [hzero']
  have hΔ : ContDiffAt ℝ 2 Δ a₀ := by
    change ContDiffAt ℝ 2 (fun a => J (γ a) - J (γ₀ a)) a₀
    have h1 : ContDiffAt ℝ 2 J (γ a₀) := hγx.symm ▸ hJ
    have h0 : ContDiffAt ℝ 2 J (γ₀ a₀) := hγ₀x.symm ▸ hJ
    exact (h1.comp a₀ hγ_cont).sub (h0.comp a₀ hγ₀_cont)
  have hΔval : Δ a₀ = 0 := by simp [Δ, hq₀]
  let R := fun a => fderiv ℝ J (γ a) e₁ - fderiv ℝ J (γ₀ a) e₁
  have hJnear : ∀ᶠ xy in 𝓝 x, DifferentiableAt ℝ J xy :=
    (hJ.eventually (by simp)).mono (fun _ h => h.differentiableAt (by norm_num))
  have hγnear : Tendsto γ (𝓝 a₀) (𝓝 x) := by
    simpa only [hγx] using hγ_cont.continuousAt.tendsto
  have hγ₀near : Tendsto γ₀ (𝓝 a₀) (𝓝 x) := by
    simpa only [hγ₀x] using hγ₀_cont.continuousAt.tendsto
  have hqnear : ∀ᶠ a in 𝓝 a₀, DifferentiableAt ℝ q a :=
    (hq.eventually (by simp)).mono (fun _ h => h.differentiableAt (by norm_num))
  have hD' : deriv Δ =ᶠ[𝓝 a₀] R := by
    filter_upwards [hγnear.eventually hJnear, hγ₀near.eventually hJnear, hqnear, hstationary]
      with a hJa hJ₀a hqa hcrit
    have h1 := hJa.hasFDerivAt.comp_hasDerivAt a (hγ' a hqa)
    have h0 := hJ₀a.hasFDerivAt.comp_hasDerivAt a (hγ₀' a)
    have hd := (h1.sub h0).deriv
    change deriv Δ a = _ at hd
    rw [hdir, map_add, map_smul, smul_eq_mul, show fderiv ℝ J (γ a) e₂ = 0 from hcrit,
      mul_zero, add_zero] at hd
    exact hd
  have hD'0 : deriv Δ a₀ = 0 := by
    rw [hD'.eq_of_nhds]
    simp [R, hγx, hγ₀x]
  have hD0 : HasDerivAt Δ 0 a₀ := hD'0 ▸
    (hΔ.differentiableAt (by norm_num : (2 : ℕ∞ω) ≠ 0)).hasDerivAt
  have hR := (hasDerivAt_partial_along hJ (hγ' a₀ hq1) hγx e₁).sub
    (hasDerivAt_partial_along hJ (hγ₀' a₀) hγ₀x e₁)
  have hgainDeriv : H (1, deriv q a₀) e₁ - H e₁ e₁ = g ^ 2 / S := by
    rw [hdir, map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul, add_sub_cancel_left, hmixSymm, hqSlope]
    ring
  rw [hgainDeriv] at hR
  exact ⟨hqSlope ▸ hq1.hasDerivAt, hΔ, hΔval, hD0, hR.congr_of_eventuallyEq hD'⟩

/-- A positive first derivative at the threshold gives a uniform linear
lower bound for the middle weight sufficiently close on the right. -/
theorem ternaryWeight_eventually_ge_linear {q : ℝ → ℝ} {a₀ v : ℝ}
    (h₀ : q a₀ = 0) (hq : HasDerivAt q v a₀) (hv : 0 < v) :
    ∀ᶠ a in 𝓝[>] a₀, (v / 2) * (a - a₀) ≤ q a := by
  have hlim := (hasDerivAt_iff_tendsto_slope_left_right.mp hq).2
  have hgt : ∀ᶠ a in 𝓝[>] a₀, v / 2 < slope q a₀ a :=
    hlim.eventually (Ioi_mem_nhds (half_lt_self hv))
  filter_upwards [hgt, self_mem_nhdsWithin] with a ha hright
  rw [slope_def_field, h₀, sub_zero] at ha
  exact ((lt_div_iff₀ (sub_pos.mpr hright)).mp ha).le

/-- A smooth gain with a zero value and first derivative has the expected
right-hand quadratic limit. -/
theorem ternaryGain_right_quadratic {Δ : ℝ → ℝ} {a₀ k : ℝ}
    (hΔ : ContDiffAt ℝ 2 Δ a₀) (hΔ₀ : Δ a₀ = 0) (hΔ₁ : HasDerivAt Δ 0 a₀)
    (hΔ₂ : HasDerivAt (deriv Δ) k a₀) :
    Tendsto (fun a => Δ a / (a - a₀) ^ 2) (𝓝[>] a₀) (𝓝 (k / 2)) := by
  obtain ⟨s, hs, hsmooth⟩ := hΔ.contDiffOn (m := 2) le_rfl (by norm_num)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hs
  let I := Ioo (a₀ - r) (a₀ + r)
  have hIs : I ⊆ s := by
    intro a ha
    apply hsub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hIopen : IsOpen I := isOpen_Ioo
  have hI₀ : a₀ ∈ I := ⟨by linarith, by linarith⟩
  have hT := Real.taylor_tendsto (s := I) (convex_Ioo _ _) hI₀ (n := 2)
    (hsmooth.mono hIs)
  have hpoly (a : ℝ) : taylorWithinEval Δ 2 I a₀ a = (k / 2) * (a - a₀) ^ 2 := by
    rw [taylorWithinEval_succ Δ 1 I a₀ a, taylorWithinEval_succ Δ 0 I a₀ a,
      taylor_within_zero_eval, iteratedDerivWithin_of_isOpen hIopen hI₀,
      iteratedDerivWithin_of_isOpen hIopen hI₀]
    have hsec : iteratedDeriv 2 Δ a₀ = k := by
      rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
      exact hΔ₂.deriv
    norm_num [iteratedDeriv_one, hsec, hΔ₀, hΔ₁.deriv, smul_eq_mul]
    ring
  have hfilter : 𝓝[>] a₀ ≤ 𝓝[I] a₀ :=
    nhdsWithin_le_of_mem (mem_nhdsWithin_of_mem_nhds (hIopen.mem_nhds hI₀))
  have hlim : Tendsto (fun a => (Δ a - k / 2 * (a - a₀) ^ 2) / (a - a₀) ^ 2)
      (𝓝[>] a₀) (𝓝 0) := by
    simpa only [hpoly] using hT.mono_left hfilter
  have hadd := hlim.add (tendsto_const_nhds (x := k / 2))
  rw [zero_add] at hadd
  apply hadd.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hne := (sub_pos.mpr (show a₀ < a from ha)).ne'
  field_simp [hne]
  ring

/-- Joining the zero gain on the binary side to the smooth stationary
gain on the ternary side preserves the first derivative. The two one-sided
second derivatives differ by the curvature of the gain. -/
theorem ternaryGain_stitched_curvature {Δ : ℝ → ℝ} {a₀ k : ℝ}
    (hΔ : ContDiffAt ℝ 2 Δ a₀) (hΔ₀ : Δ a₀ = 0) (hΔ₁ : HasDerivAt Δ 0 a₀)
    (hΔ₂ : HasDerivAt (deriv Δ) k a₀) :
    let gain := fun a => if a ≤ a₀ then 0 else Δ a
    ContDiffAt ℝ 1 gain a₀ ∧
    HasDerivWithinAt (deriv gain) 0 (Iio a₀) a₀ ∧
    HasDerivWithinAt (deriv gain) k (Ioi a₀) a₀ := by
  intro gain
  let d := fun a => if a ≤ a₀ then 0 else deriv Δ a
  have hleft {a : ℝ} (ha : a < a₀) : gain =ᶠ[𝓝 a] (fun _ => 0) := by
    filter_upwards [Iio_mem_nhds ha] with x hx
    exact ite_eq_left (show x < a₀ from hx).le
  have hright {a : ℝ} (ha : a₀ < a) : gain =ᶠ[𝓝 a] Δ := by
    filter_upwards [Ioi_mem_nhds ha] with x hx
    exact ite_eq_right (not_le.mpr (show a₀ < x from hx))
  have hD₀ := hΔ₁.deriv
  have hgain₀ : HasDerivAt gain 0 a₀ := by
    rw [hasDerivAt_iff_tendsto_slope_left_right]
    constructor
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with a ha
      simp [slope_def_field, gain, (show a < a₀ from ha).le]
    · refine (hasDerivAt_iff_tendsto_slope_left_right.mp hΔ₁).2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with a ha
      simp [slope_def_field, gain, not_le.mpr (show a₀ < a from ha), hΔ₀]
  have hd (a : ℝ) (h : ContDiffAt ℝ 2 Δ a) : HasDerivAt gain (d a) a := by
    rcases lt_trichotomy a a₀ with ha | rfl | ha
    · simpa [d, ha.le] using (hasDerivAt_const a (0 : ℝ)).congr_of_eventuallyEq (hleft ha)
    · simpa [d] using hgain₀
    · simpa [d, not_le.mpr ha] using
        (h.differentiableAt (by norm_num : (2 : ℕ∞ω) ≠ 0)).hasDerivAt.congr_of_eventuallyEq
          (hright ha)
  have hd_cont (a : ℝ) (h : ContDiffAt ℝ 2 Δ a) : ContinuousAt d a := by
    have hderiv : ContinuousAt (deriv Δ) a :=
      (h.derivWithin (m := 0) (by norm_num)).continuousAt
    rcases lt_trichotomy a a₀ with ha | heq | ha
    · apply continuousAt_const.congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds ha] with x hx
      exact ite_eq_left (show x < a₀ from hx).le
    · subst a
      rw [Metric.continuousAt_iff] at hderiv ⊢
      intro ε hε
      obtain ⟨δ, hδ, hclose⟩ := hderiv ε hε
      refine ⟨δ, hδ, fun x hx => ?_⟩
      by_cases hside : x ≤ a₀
      · simpa [d, hside] using hε
      · simpa [d, hside, hD₀] using hclose hx
    · apply hderiv.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds ha] with x hx
      exact ite_eq_right (not_le.mpr (show a₀ < x from hx))
  have hnear : {a | ContDiffAt ℝ 2 Δ a} ∈ 𝓝 a₀ := hΔ.eventually (by simp)
  refine ⟨contDiffAt_one_iff.mpr ?_, ?_, ?_⟩
  · refine ⟨fun a => (1 : ℝ →L[ℝ] ℝ).smulRight (d a), _, hnear, ?_, ?_⟩
    · exact fun a ha => ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.continuousAt.comp
        (hd_cont a ha)).continuousWithinAt
    · exact fun a ha => (hd a ha).hasFDerivAt
  · apply (hasDerivAt_const a₀ (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin] with a ha
      rw [(hleft (show a < a₀ from ha)).deriv_eq, deriv_const]
    · exact hgain₀.deriv
  · apply hΔ₂.hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact (hright (show a₀ < a from ha)).deriv_eq
    · rw [hgain₀.deriv, hD₀]

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.ternaryReduced_gain_curvature,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.ternaryWeight_eventually_ge_linear,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.ternaryGain_right_quadratic,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.ternaryGain_stitched_curvature] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
