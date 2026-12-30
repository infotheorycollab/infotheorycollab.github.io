import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexMonotoneWeights
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexSelectiveMoment

/-! The same positive slack controls the healthy moment, the infected tilt,
and the possible reduction of the known-clear probability. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Set Filter Topology
noncomputable section

def tiltedResponse (p : ℝ) (w : Bool → ℚ) (z : ℝ) :=
  response p (fun y => -z*(w y:ℝ))

theorem tilted_deriv (p : ℝ) (w : Bool → ℚ) :
    HasDerivAt (tiltedResponse p w) (-meanScore p w) 0 := by
  have h (y : Bool) := (((hasDerivAt_id' (0:ℝ)).neg.mul_const (w y:ℝ)).exp)
  convert ((h false).const_mul p).add ((h true).const_mul (1-p)) using 1
  · rfl
  · simp [meanScore]
    <;> ring

theorem drift_small (p t x : ℝ) (w : Bool → ℚ)
    (he : expScore (negativeProb p t) w ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝[>] (0:ℝ),
      expScore (negativeProb p (t+z)) w ≤ 1+ε ∧
      Real.exp (t-x)*meanScore p w - ε/2 ≤ Real.exp (t-x-z)*meanScore p w ∧
      tiltedResponse p w z - 1 ≤ z*(ε/2-meanScore p w) := by
  have hc : ContinuousAt (fun z : ℝ => expScore (negativeProb p (t+z)) w) 0 := by
    unfold expScore negativeProb
    fun_prop
  have hk : ContinuousAt (fun z : ℝ => Real.exp (t-x-z)*meanScore p w) 0 := by
    fun_prop
  have hl := (tilted_deriv p w).tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)
  filter_upwards [(hc.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (show
    expScore (negativeProb p (t+0)) w < 1+ε by rw [add_zero]; linarith)),
    (hk.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds (show
      Real.exp (t-x)*meanScore p w-ε/2 < Real.exp (t-x-0)*meanScore p w by
        rw [sub_zero]; linarith)),
    hl.eventually (gt_mem_nhds (show -meanScore p w < ε/2-meanScore p w by linarith)),
    self_mem_nhdsWithin] with z hz hr hd hz0
  refine ⟨le_of_lt hz,le_of_lt hr,?_⟩
  have h0 : tiltedResponse p w 0 = 1 := by simp [tiltedResponse,response]
  change z⁻¹ • (tiltedResponse p w (0+z)-tiltedResponse p w 0) < ε/2-meanScore p w at hd
  rw [smul_eq_mul,zero_add,h0,inv_mul_lt_iff₀ (show 0 < z from hz0)] at hd
  exact hd.le

end
end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  let axs ← collectAxioms ``drift_small
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
