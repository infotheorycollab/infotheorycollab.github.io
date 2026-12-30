import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Topology.DerivedSet

/-! An accumulation point on a regular analytic stationary graph extends to an arc. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Filter Set
open scoped Topology

private noncomputable def triangularEquiv (a b : ℝ) (hb : b ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun z := (z.1, a * z.1 + b * z.2)
  invFun z := (z.1, (z.2 - a * z.1) / b)
  left_inv z := Prod.ext rfl (by dsimp; field_simp [hb] <;> ring)
  right_inv z := Prod.ext rfl (by dsimp; field_simp [hb] <;> ring)
  map_add' x y := Prod.ext (by simp) (by dsimp; ring)
  map_smul' c x := Prod.ext (by simp) (by simp <;> ring)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem lmap_apply_coordinates (L : (ℝ × ℝ) →L[ℝ] ℝ) (w : ℝ × ℝ) :
    L w = L (1, 0) * w.1 + L (0, 1) * w.2 := by
  have hw : w = w.1 • ((1, 0) : ℝ × ℝ) + w.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  calc
    L w = L (w.1 • ((1, 0) : ℝ × ℝ) + w.2 • ((0, 1) : ℝ × ℝ)) := congrArg L hw
    _ = _ := by
      simp only [map_add, map_smul, smul_eq_mul]
      ring

/-- If a level set lies in an analytic zero set regular in its second coordinate,
any accumulating branch of the level set continues to a larger first coordinate. -/
theorem analyticLevelSet_accPt_larger_fst {F G : ℝ × ℝ → ℝ} {M : ℝ} {z : ℝ × ℝ}
    (hF : AnalyticAt ℝ F z) (hG : AnalyticAt ℝ G z)
    (hV : fderiv ℝ G z (0, 1) ≠ 0)
    (hzG : G z = 0) (hlevel : ∀ w, F w = M → G w = 0)
    (hz : AccPt z (𝓟 {w | F w = M})) :
    ∃ w : ℝ × ℝ, z.1 < w.1 ∧ AccPt w (𝓟 {w | F w = M}) := by
  let T := fun w : ℝ × ℝ => (w.1, G w)
  let L := fderiv ℝ G z
  let i := triangularEquiv (L (1, 0)) (L (0, 1)) hV
  have hTa : AnalyticAt ℝ T z := analyticAt_fst.prod hG
  have hTd : HasFDerivAt T i.toContinuousLinearMap z := by
    have he : (ContinuousLinearMap.fst ℝ ℝ ℝ).prod L = i.toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      intro w
      exact Prod.ext rfl (lmap_apply_coordinates L w)
    rw [← he]
    exact hasFDerivAt_fst.prodMk hG.differentiableAt.hasFDerivAt
  have hTd' : HasStrictFDerivAt T i.toContinuousLinearMap z := by
    rw [← hTd.fderiv]
    exact hTa.hasStrictFDerivAt
  let E := hTd'.toOpenPartialHomeomorph T
  have hEs : z ∈ E.source := hTd'.mem_toOpenPartialHomeomorph_source
  have hTz : E z = (z.1, 0) := by change T z = _; simp [T, hzG]
  have hEt : (z.1, 0) ∈ E.target := hTz ▸ E.map_source hEs
  have hi : AnalyticAt ℝ E.symm (z.1, 0) := by
    rw [← hTz]
    exact E.analyticAt_symm' hEs hTa hTd.fderiv
  let ψ := fun t : ℝ => E.symm (t, 0)
  have hψz : ψ z.1 = z := by dsimp [ψ]; rw [← hTz]; exact E.left_inv hEs
  have hψa : AnalyticAt ℝ ψ z.1 :=
    hi.comp (f := fun t : ℝ => (t, (0 : ℝ))) (x := z.1)
      (analyticAt_id.prod analyticAt_const)
  let H := fun t : ℝ => F (ψ t)
  have hHa : AnalyticAt ℝ H z.1 := hF.comp_of_eq hψa hψz
  have hnearTarget : ∀ᶠ t in 𝓝 z.1, (t, (0 : ℝ)) ∈ E.target :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (E.open_target.mem_nhds hEt)
  have hnear := hHa.eventually_analyticAt.and (hψa.eventually_analyticAt.and hnearTarget)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  let I := Ioo (z.1 - ε) (z.1 + ε)
  have hzI : z.1 ∈ I := ⟨by linarith, by linarith⟩
  have hI (t : ℝ) (ht : t ∈ I) := hball (y := t) (by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩)
  have hfst (t : ℝ) (ht : t ∈ I) : (ψ t).1 = t := congrArg Prod.fst (E.right_inv (hI t ht).2.2)
  have hfreq : ∃ᶠ w in 𝓝[≠] z, F w = M := frequently_mem_iff_neBot.mpr hz
  have hsource : ∀ᶠ w in 𝓝[≠] z, w ∈ E.source :=
    Eventually.filter_mono nhdsWithin_le_nhds (E.open_source.mem_nhds hEs)
  have hfreq' : ∃ᶠ w in 𝓝 z, H w.1 = M ∧ w.1 ∈ ({z.1}ᶜ : Set ℝ) := by
    have hf := frequently_nhdsWithin_iff.mp (hfreq.and_eventually hsource)
    refine hf.mono ?_
    rintro w ⟨⟨hwF, hwE⟩, hwz⟩
    have hwT : E w = (w.1, 0) := by change T w = _; simp [T, hlevel w hwF]
    have hwψ : ψ w.1 = w := by dsimp [ψ]; rw [← hwT]; exact E.left_inv hwE
    refine ⟨by simpa only [H, hwψ] using hwF, ?_⟩
    intro hw
    apply hwz
    exact Set.mem_singleton_iff.mpr (hwψ.symm.trans ((congrArg ψ (mem_singleton_iff.mp hw)).trans hψz))
  have hft : Tendsto (fun w : ℝ × ℝ => w.1) (𝓝 z) (𝓝 z.1) := continuous_fst.continuousAt.tendsto
  have hfineq : ∃ᶠ t in 𝓝[≠] z.1, H t = M := frequently_nhdsWithin_iff.mpr (hft.frequently hfreq')
  have hall : EqOn H (fun _ => M) I :=
    AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (fun t ht => (hI t ht).1)
      analyticOnNhd_const (convex_Ioo (z.1 - ε) (z.1 + ε)).isPreconnected hzI hfineq
  let t := z.1 + ε / 2
  have ht : t ∈ I := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  refine ⟨ψ t, by rw [hfst t ht]; dsimp [t]; linarith, ?_⟩
  have htWithin : ∀ᶠ s in 𝓝[≠] t, s ∈ I :=
    Eventually.filter_mono nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht)
  have htNe : ∀ᶠ s in 𝓝[≠] t, s ≠ t := by
    simpa using (eventually_mem_nhdsWithin : ∀ᶠ s in 𝓝[≠] t, s ∈ ({t}ᶜ : Set ℝ))
  have hmap := ((hI t ht).2.1.continuousAt.tendsto).mono_left
    (show 𝓝[≠] t ≤ 𝓝 t from nhdsWithin_le_nhds)
  have hp : ∃ᶠ w in 𝓝 (ψ t), F w = M ∧ w ∈ ({ψ t}ᶜ : Set (ℝ × ℝ)) := by
    refine hmap.frequently ((htWithin.and htNe).frequently.mono ?_)
    intro s hs
    refine ⟨hall hs.1, ?_⟩
    intro he
    exact hs.2 (by simpa only [hfst s hs.1, hfst t ht] using congrArg Prod.fst (mem_singleton_iff.mp he))
  exact frequently_mem_iff_neBot.mp (frequently_nhdsWithin_iff.mpr hp)

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  let axioms ← Lean.collectAxioms ``analyticLevelSet_accPt_larger_fst
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "the analytic level-set graph proof depends on disallowed axioms: {extra}"
