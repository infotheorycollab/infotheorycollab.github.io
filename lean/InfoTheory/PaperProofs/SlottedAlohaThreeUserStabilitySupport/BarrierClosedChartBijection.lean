import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Lean.Util.CollectAxioms

/-! The extended disk chart is a bijection of closed domains once
each boundary chart is onto a relative interior neighborhood. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

open Complex Filter Metric Set
open scoped Topology

theorem barrier_closed_disk_chart_bijective {Ω : Set ℂ} (ho : IsOpen Ω)
    (hK : IsCompact (closure Ω)) {f F : ℂ → ℂ}
    (hbij : BijOn f Ω (ball 0 1))
    (hF : ContinuousOn F (closure Ω)) (he : EqOn F f Ω)
    (hmod : ∀ x ∈ frontier Ω, ‖F x‖ = 1)
    (hopen : ∀ x ∈ frontier Ω, 𝓝[ball (0 : ℂ) 1] (F x) ≤ map F (𝓝[Ω] x)) :
    BijOn F (closure Ω) (closedBall 0 1) ∧ MapsTo F (frontier Ω) (sphere 0 1) := by
  have hfront (x : ℂ) : x ∈ frontier Ω ↔ x ∈ closure Ω ∧ x ∉ Ω := by
    rw [frontier, ho.interior_eq]
    rfl
  have hMap : MapsTo F (closure Ω) (closedBall 0 1) := by
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · rw [he hxΩ]
      exact ball_subset_closedBall (hbij.mapsTo hxΩ)
    · exact mem_closedBall_zero_iff.mpr (hmod x ((hfront x).mpr ⟨hx, hxΩ⟩)).le
  refine ⟨⟨hMap, ?_, ?_⟩, ?_⟩
  · intro x hx y hy hxy
    by_cases hxΩ : x ∈ Ω
    · by_cases hyΩ : y ∈ Ω
      · exact hbij.injOn hxΩ hyΩ ((he hxΩ).symm.trans (hxy.trans (he hyΩ)))
      · have h := mem_ball_zero_iff.mp (hbij.mapsTo hxΩ)
        rw [← he hxΩ, hxy, hmod y ((hfront y).mpr ⟨hy, hyΩ⟩)] at h
        exact (lt_irrefl _ h).elim
    by_cases hyΩ : y ∈ Ω
    · have h := mem_ball_zero_iff.mp (hbij.mapsTo hyΩ)
      rw [← he hyΩ, ← hxy, hmod x ((hfront x).mpr ⟨hx, hxΩ⟩)] at h
      exact (lt_irrefl _ h).elim
    by_contra hne
    obtain ⟨U, hU, V, hV, hUV⟩ := Filter.disjoint_iff.mp (disjoint_nhds_nhds.mpr hne)
    have hxF := (hfront x).mpr ⟨hx, hxΩ⟩
    have hyF := (hfront y).mpr ⟨hy, hyΩ⟩
    have hUn : F '' (U ∩ Ω) ∈ 𝓝[ball (0 : ℂ) 1] (F x) :=
      hopen x hxF (image_mem_map (inter_mem (nhdsWithin_le_nhds hU) self_mem_nhdsWithin))
    have hVn : F '' (V ∩ Ω) ∈ 𝓝[ball (0 : ℂ) 1] (F x) := hxy.symm ▸
      hopen y hyF (image_mem_map (inter_mem (nhdsWithin_le_nhds hV) self_mem_nhdsWithin))
    have hxC : F x ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball (0 : ℂ) (one_ne_zero : (1 : ℝ) ≠ 0)]
      exact hMap hx
    letI : (𝓝[ball (0 : ℂ) 1] (F x)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hxC
    obtain ⟨_, ⟨u, ⟨huU, huΩ⟩, hu⟩, v, ⟨hvV, hvΩ⟩, hv⟩ :=
      Filter.nonempty_of_mem (inter_mem hUn hVn)
    have huv := hbij.injOn huΩ hvΩ ((he huΩ).symm.trans (hu.trans (hv.symm.trans (he hvΩ))))
    exact Set.disjoint_left.mp hUV huU (huv ▸ hvV)
  · have hImage : IsClosed (F '' closure Ω) := (hK.image_of_continuousOn hF).isClosed
    have hsub : ball (0 : ℂ) 1 ⊆ F '' closure Ω := by
      intro w hw
      obtain ⟨z, hz, hzw⟩ := hbij.surjOn hw
      exact ⟨z, subset_closure hz, (he hz).trans hzw⟩
    change closedBall (0 : ℂ) 1 ⊆ F '' closure Ω
    rw [← closure_ball (0 : ℂ) (one_ne_zero : (1 : ℝ) ≠ 0)]
    exact closure_minimal hsub hImage
  · intro x hx
    simpa only [mem_sphere, dist_zero_right] using hmod x hx

open Lean Elab Command in
run_cmd do
  let n := ``barrier_closed_disk_chart_bijective
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
