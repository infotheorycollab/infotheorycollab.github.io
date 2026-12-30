import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.EntropyTail
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Smooth
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped Topology

open Set
namespace Bump
variable {j k : ℕ}

open scoped ContDiff
variable {f : ℝ → ℝ}

def Narrow (f : ℝ → ℝ) := ∀ x, f x ≠ 0 → x ∈ Icc (0:ℝ) (1/8)

def mixture (f : ℝ → ℝ) (x : ℝ) := ∑' j, mass j * f (x - radius j)

theorem gap (h : j < k) : radius j + 2 ≤ radius k := by
  rcases j.eq_zero_or_pos with hj|hj
  · subst j
    simpa [show radius 0 = 0 by simp [radius]] using large h
  linarith [large hj,separated h]

/-- Around every point at most one translated density can contribute.
When all terms vanish, index zero is a valid choice. -/
theorem one_local (hf : Narrow f) (x : ℝ) :
    ∃ j, ∀ᶠ y in 𝓝 x, ∀ k, k ≠ j → f (y - radius k) = 0 := by
  have h : ∃ j, ∀ k, radius k ∈ Icc (x-1/2) (x+1/2) → k = j := by
    by_cases he : ∃ j, radius j ∈ Icc (x-1/2) (x+1/2)
    · obtain ⟨j,hj⟩ := he
      refine ⟨j,fun k hk => ?_⟩
      rcases lt_trichotomy k j with hl|hl|hl
      · linarith [gap hl,hj.2,hk.1]
      · exact hl
      · linarith [gap hl,hj.1,hk.2]
    exact ⟨0,fun k hk => (he ⟨k,hk⟩).elim⟩
  obtain ⟨j,hj⟩ := h
  refine ⟨j,?_⟩
  filter_upwards [Ioo_mem_nhds (show x - 1/4 < x by linarith)
    (show x < x + 1/4 by linarith)] with y hy k hk
  by_contra hx
  have he := hf _ hx
  exact hk (hj k ⟨by linarith [hy.1,he.2],by linarith [hy.2,he.1]⟩)

theorem one_formula (hf : Narrow f) (x : ℝ) :
    ∃ j, mixture f =ᶠ[𝓝 x] (fun y => mass j * f (y - radius j)) := by
  obtain ⟨j,hj⟩ := one_local hf x
  refine ⟨j,?_⟩
  filter_upwards [hj] with y hy
  exact tsum_eq_single j (fun k hk => by rw [hy k hk,mul_zero])

theorem mix_smooth (hf : Narrow f) (hc : Regular f) :
    ContDiff ℝ ∞ (mixture f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨j,hj⟩ := one_formula hf x
  exact (contDiff_const.mul (hc.smooth.comp (contDiff_id.sub contDiff_const))).contDiffAt.congr_of_eventuallyEq hj

theorem energy_mix (hf : Narrow f) (hc : Regular f) (x : ℝ) :
    energy (mixture f) x = ∑' k, mass k * energy f (x - radius k) := by
  obtain ⟨j,hj⟩ := one_local hf x
  have he : mixture f =ᶠ[𝓝 x] (fun y => mass j * f (y - radius j)) := by
    filter_upwards [hj] with y hy
    exact tsum_eq_single j (fun k hk => by rw [hy k hk,mul_zero])
  rw [tsum_eq_single j (f := fun k => mass k * energy f (x - radius k)) (by
    intro k hk
    simp [energy,hj.self_of_nhds k hk])]
  have hd := (((hc.smooth.differentiable (by simp) (x-radius j)).hasDerivAt.comp x
    ((hasDerivAt_id' x).sub_const (radius j))).const_mul (mass j))
  unfold energy
  rw [he.deriv_eq,he.eq_of_nhds]
  change (deriv (fun y => mass j * (f ∘ fun z => z - radius j) y) x)^2 / _ = _
  rw [hd.deriv]
  have hpos := mass_pos j
  by_cases hz : f (x - radius j) = 0
  · simp [hz]
  field_simp
  <;> ring

end Bump

open Lean in
run_cmd do
  for n in #[``Bump.gap, ``Bump.one_local, ``Bump.one_formula, ``Bump.mix_smooth, ``Bump.energy_mix] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
