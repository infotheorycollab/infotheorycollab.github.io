import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthTernaryCurvature

/-!
# Capacity gain from stationary binary and ternary branches

The binary-face gradient has only its middle-weight component. Differentiating
the branch values and using symmetry of the objective Hessian relates the
curvature of their difference to the growth rate of the middle weight.
-/

open Filter Set
open scoped ContDiff Topology

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- At a stationary crossing, the curvature difference is the crossing
slope times the middle-weight growth rate. Only right-side stationarity
of the ternary optimizer is needed. -/
theorem stationaryBranch_gain_curvature
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : ℝ × E → ℝ} {zB zT : ℝ → E} {g : ℝ → ℝ} {q : E →L[ℝ] ℝ}
    {a₀ : ℝ} {z₀ : E} {slope speed : ℝ}
    (hJ : ContDiffAt ℝ 2 J (a₀, z₀)) (hzB₀ : zB a₀ = z₀) (hzT₀ : zT a₀ = z₀)
    (hzB : ContDiffAt ℝ 2 zB a₀) (hzT : ContDiffAt ℝ 2 zT a₀)
    (hg₀ : g a₀ = 0) (hg : HasDerivAt g slope a₀)
    (hB : ∀ᶠ a in 𝓝 a₀, ∀ v, fderiv ℝ J (a, zB a) (0, v) = g a * q v)
    (hqB : ∀ᶠ a in 𝓝 a₀, q (zB a) = 0)
    (hv : HasDerivAt (fun a => q (zT a)) speed a₀)
    (hT : ∀ᶠ a in 𝓝[>] a₀, ∀ v, fderiv ℝ J (a, zT a) (0, v) = 0) :
    let Δ := fun a => J (a, zT a) - J (a, zB a)
    ContDiffAt ℝ 2 Δ a₀ ∧ Δ a₀ = 0 ∧ HasDerivAt Δ 0 a₀ ∧
      HasDerivAt (deriv Δ) (slope * speed) a₀ := by
  intro Δ
  let x := (a₀, z₀)
  let γB := fun a => (a, zB a)
  let γT := fun a => (a, zT a)
  let H := fderiv ℝ (fderiv ℝ J) x
  let e : ℝ × E := (1, 0)
  let dB := deriv zB a₀
  let dT := deriv zT a₀
  let V : E := dT - dB
  have hγB₀ : γB a₀ = x := congrArg (fun z => (a₀, z)) hzB₀
  have hγT₀ : γT a₀ = x := congrArg (fun z => (a₀, z)) hzT₀
  have hγB : ContDiffAt ℝ 2 γB a₀ := contDiffAt_id.prodMk hzB
  have hγT : ContDiffAt ℝ 2 γT a₀ := contDiffAt_id.prodMk hzT
  have hγBd {a : ℝ} (h : DifferentiableAt ℝ zB a) :
      HasDerivAt γB (1, deriv zB a) a := (hasDerivAt_id a).prodMk h.hasDerivAt
  have hγTd {a : ℝ} (h : DifferentiableAt ℝ zT a) :
      HasDerivAt γT (1, deriv zT a) a := (hasDerivAt_id a).prodMk h.hasDerivAt
  have hBdif := hzB.differentiableAt (by norm_num : (2 : ℕ∞ω) ≠ 0)
  have hTdif := hzT.differentiableAt (by norm_num : (2 : ℕ∞ω) ≠ 0)
  have hJT : ContDiffAt ℝ 2 J (γT a₀) := hγT₀.symm ▸ (show ContDiffAt ℝ 2 J x from hJ)
  have hJB : ContDiffAt ℝ 2 J (γB a₀) := hγB₀.symm ▸ (show ContDiffAt ℝ 2 J x from hJ)
  have hΔ : ContDiffAt ℝ 2 Δ a₀ := (hJT.comp a₀ hγT).sub (hJB.comp a₀ hγB)
  have hΔ₀ : Δ a₀ = 0 := by simp [Δ, hzT₀, hzB₀]
  have hJdif := hJ.differentiableAt (by norm_num : (2 : ℕ∞ω) ≠ 0)
  have hΔd := (hJdif.hasFDerivAt.comp_hasDerivAt_of_eq a₀ (hγTd hTdif) hγT₀.symm).sub
    (hJdif.hasFDerivAt.comp_hasDerivAt_of_eq a₀ (hγBd hBdif) hγB₀.symm)
  have hdiffVec : (1, dT) - (1, dB) = ((0 : ℝ), V) := by simp [V]
  have hΔ₁ : HasDerivAt Δ 0 a₀ := by
    have hzero : fderiv ℝ J (a₀, z₀) (0, V) = 0 := by
      simpa only [hzB₀, hg₀, zero_mul] using hB.self_of_nhds V
    rwa [← map_sub, hdiffVec, hzero] at hΔd
  have hpartial {γ : ℝ → ℝ × E} {v w : ℝ × E}
      (hγ₀ : γ a₀ = x) (hγd : HasDerivAt γ v a₀) :
      HasDerivAt (fun a => fderiv ℝ J (γ a) w) (H v w) a₀ := by
    have hD := (hJ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hw := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x hD.hasFDerivAt
    exact hw.comp_hasDerivAt_of_eq a₀ hγd hγ₀.symm
  have hq0 : q dB = 0 :=
    (q.hasFDerivAt.comp_hasDerivAt a₀ hBdif.hasDerivAt).unique
      ((hasDerivAt_const a₀ (0 : ℝ)).congr_of_eventuallyEq hqB)
  have hq1 : q dT = speed :=
    (q.hasFDerivAt.comp_hasDerivAt a₀ hTdif.hasDerivAt).unique hv
  have hqV : q V = speed := by simp [V, hq0, hq1]
  have hBmix := hpartial (w := (0, V)) hγB₀ (hγBd hBdif)
  have hmixB : H (1, dB) (0, V) = slope * speed := by
    rw [← hqV]
    exact hBmix.unique <| (hg.mul_const (q V)).congr_of_eventuallyEq
      (hB.mono fun a ha => ha V)
  have hsym := hJ.isSymmSndFDerivAt (by simp)
  have hmix : H (0, V) e = slope * speed := by
    have hEq₀ : (1, dB) = e + (0, dB) := by simp [e]
    have hTzero : ∀ v, H (1, dT) (0, v) = 0 := by
      intro v
      have hTv := hpartial (w := (0, v)) hγT₀ (hγTd hTdif)
      have hTv₀ := (hasDerivAt_const a₀ (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq
        (hT.mono fun a ha => ha v) (by
          simpa only [γT, hzT₀, γB, hzB₀, hg₀, zero_mul] using hB.self_of_nhds v)
      exact (hTv.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi a₀)).symm.trans
        (hTv₀.derivWithin (uniqueDiffWithinAt_Ioi a₀))
    have hOrth : H (0, V) (0, dB) = -slope * (q dB) := by
      rw [← hdiffVec, map_sub, sub_apply, hTzero]
      have hBd := hpartial (w := (0, dB)) hγB₀ (hγBd hBdif)
      have hBdm := hBd.unique <| (hg.mul_const (q dB)).congr_of_eventuallyEq
        (hB.mono fun a ha => ha dB)
      rw [hBdm]
      ring
    have hEq := (hsym.eq (0, V) (1, dB)).trans hmixB
    rwa [hEq₀, map_add, hOrth, hq0, mul_zero, add_zero] at hEq
  let D := fun a => fderiv ℝ J (γT a) e - fderiv ℝ J (γB a) e
  have hD := (hpartial (w := e) hγT₀ (hγTd hTdif)).sub
    (hpartial (w := e) hγB₀ (hγBd hBdif))
  have hD' : HasDerivAt D (slope * speed) a₀ := by
    change HasDerivAt D _ a₀ at hD
    rw [← sub_apply, ← map_sub, hdiffVec, hmix] at hD
    exact hD
  have hJnear : ∀ᶠ x' in 𝓝 x, DifferentiableAt ℝ J x' :=
    (hJ.eventually (by simp)).mono fun _ h => h.differentiableAt (by norm_num)
  have hgnB : Tendsto γB (𝓝[>] a₀) (𝓝 x) :=
    hγB₀ ▸ hγB.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hgnT : Tendsto γT (𝓝[>] a₀) (𝓝 x) :=
    hγT₀ ▸ hγT.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hnB := ((hzB.eventually (by simp)).mono fun _ h =>
    h.differentiableAt (by norm_num : (2 : ℕ∞ω) ≠ 0)).filter_mono
      (show 𝓝[>] a₀ ≤ 𝓝 a₀ from nhdsWithin_le_nhds)
  have hnT := ((hzT.eventually (by simp)).mono fun _ h =>
    h.differentiableAt (by norm_num : (2 : ℕ∞ω) ≠ 0)).filter_mono
      (show 𝓝[>] a₀ ≤ 𝓝 a₀ from nhdsWithin_le_nhds)
  have hne : deriv Δ =ᶠ[𝓝[>] a₀] D := by
    filter_upwards [hgnB.eventually hJnear, hgnT.eventually hJnear, hnB, hnT, hT,
      hB.filter_mono nhdsWithin_le_nhds, hqB.eventually_nhds.filter_mono nhdsWithin_le_nhds]
      with a haB haT hbd htd hat hab hqa
    have hqb : q (deriv zB a) = 0 :=
      (q.hasFDerivAt.comp_hasDerivAt a hbd.hasDerivAt).unique
        ((hasDerivAt_const a (0 : ℝ)).congr_of_eventuallyEq hqa)
    have hd := ((haT.hasFDerivAt.comp_hasDerivAt a (hγTd htd)).sub
      (haB.hasFDerivAt.comp_hasDerivAt a (hγBd hbd))).deriv
    change deriv Δ a = _ at hd
    have hb' : (1, deriv zB a) = e + (0, deriv zB a) := by simp [e]
    have ht' : (1, deriv zT a) = e + (0, deriv zT a) := by simp [e]
    rw [hb', ht', map_add, map_add, hat, hab, hqb, mul_zero, add_zero, add_zero] at hd
    exact hd
  have hΔ2 := (hΔ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hderiv : DifferentiableAt ℝ (deriv Δ) a₀ := by
    change DifferentiableAt ℝ
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) ∘ fderiv ℝ Δ) a₀
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp a₀ hΔ2
  have hD₀ : D a₀ = deriv Δ a₀ := by
    rw [hΔ₁.deriv]
    simp [D, hγB₀, hγT₀]
  have hΔslope :=
    (hderiv.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi a₀)).symm.trans
      ((hD'.hasDerivWithinAt.congr_of_eventuallyEq hne hD₀.symm).derivWithin (uniqueDiffWithinAt_Ioi a₀))
  exact ⟨hΔ, hΔ₀, hΔ₁, hΔslope ▸ hderiv.hasDerivAt⟩

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  let thm := ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.stationaryBranch_gain_curvature
  let axioms ← Lean.collectAxioms thm
  let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
  unless unexpected.isEmpty do
    throwError "{thm} depends on non-standard axioms: {unexpected}"
