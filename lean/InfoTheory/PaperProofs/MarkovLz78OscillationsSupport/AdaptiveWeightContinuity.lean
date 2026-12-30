import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveStackBalance
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Uniform control of the depth weights at nearby positive proportions. -/

noncomputable section

open Set Filter Topology

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- A continuous periodic depth profile gives a uniform modulus of
continuity in the weight, away from zero, at every logarithmic scale. -/
theorem adaptive_depth_weight_uniform {A : ℝ → ℝ} (hA : Continuous A)
    {d r : ℝ} (hd : 0 < d) (hr : 0 < r) (hPer : Function.Periodic A d) (h : ℝ) :
    ∀ ε > 0, ∃ δ > 0, ∀ x u v : ℝ, u ∈ Icc r 1 → v ∈ Icc r 1 → |u - v| < δ →
      |u * (Real.log u + h * A (x + Real.log u)) -
        v * (Real.log v + h * A (x + Real.log v))| < ε := by
  intro ε hε
  let C : Set (ℝ × ℝ) := Icc 0 d ×ˢ Icc r 1
  let W : ℝ × ℝ → ℝ := fun z => z.2 * (Real.log z.2 + h * A (z.1 + Real.log z.2))
  have hLog : ContinuousOn (fun z : ℝ × ℝ => Real.log z.2) C :=
    continuous_snd.continuousOn.log fun z hz => (hr.trans_le hz.2.1).ne'
  have hCont : ContinuousOn W C := continuous_snd.continuousOn.mul
    (hLog.add (continuousOn_const.mul (hA.comp_continuousOn (continuous_fst.continuousOn.add hLog))))
  have hCompact : IsCompact C := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ, hδ, hMod⟩ := Metric.uniformContinuousOn_iff.mp
    (hCompact.uniformContinuousOn_of_continuous hCont) ε hε
  refine ⟨δ, hδ, fun x u v hu hv huv => ?_⟩
  let m : ℤ := ⌊x / d⌋
  let y := x - (m : ℝ) * d
  have hy : y ∈ Icc 0 d := by
    have hFloor : (m : ℝ) ≤ x / d := Int.floor_le _
    have hFloor' : x / d < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have hLo := (le_div_iff₀ hd).mp hFloor
    have hHi := (div_lt_iff₀ hd).mp hFloor'
    change 0 ≤ x - (m : ℝ) * d ∧ x - (m : ℝ) * d ≤ d
    constructor <;> linarith
  have hYu : (y, u) ∈ C := ⟨hy, hu⟩
  have hYv : (y, v) ∈ C := ⟨hy, hv⟩
  have hDist : dist (y, u) (y, v) < δ := by
    rwa [dist_prod_same_left, Real.dist_eq]
  have hTrans (w : ℝ) : A (y + Real.log w) = A (x + Real.log w) := by
    change A (x - (m : ℝ) * d + Real.log w) = _
    rw [sub_add_eq_add_sub]
    exact hPer.sub_int_mul_eq m
  have hResult := hMod (y, u) hYu (y, v) hYv hDist
  simpa only [Real.dist_eq, W, hTrans] using hResult

end InfoTheory.PaperProofs.MarkovLz78Oscillations
