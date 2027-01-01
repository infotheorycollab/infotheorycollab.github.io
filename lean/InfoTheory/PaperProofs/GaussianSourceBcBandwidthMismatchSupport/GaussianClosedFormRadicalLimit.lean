import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Order.Field

/-! Continuity of the closed-form remainder at zero excess distortion. -/

noncomputable section

open Filter Set Real
open scoped Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- The radical in Corollary 1(a), with its printed value at zero excess. -/
def closedFormRadical (R u δ : ℝ) : ℝ :=
  if δ = 0 then 0 else sqrt (R / log (1 + u / δ))

/-- The radical is continuous throughout the nonnegative excess domain. -/
theorem closedFormRadical_continuousOn {R u : ℝ} (hu : 0 < u) :
    ContinuousOn (closedFormRadical R u) (Ici 0) := by
  intro δ hδ
  rcases (show 0 ≤ δ from hδ).eq_or_lt with h0 | hpos
  · subst δ
    have hI : insert (0 : ℝ) (Ioi 0) = Ici 0 := by
      ext x
      change x = 0 ∨ 0 < x ↔ 0 ≤ x
      constructor
      · rintro (rfl | hx)
        · exact le_rfl
        · exact hx.le
      · intro hx
        exact hx.eq_or_lt.elim (fun h => Or.inl h.symm) Or.inr
    rw [← hI, continuousWithinAt_insert_self]
    have hInv : Tendsto (fun δ : ℝ => δ⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    have hArg : Tendsto (fun δ : ℝ => 1 + u / δ) (𝓝[>] 0) atTop := by
      simpa only [div_eq_mul_inv] using
        tendsto_const_nhds.add_atTop (hInv.const_mul_atTop hu)
    have hLog : Tendsto (fun δ : ℝ => log (1 + u / δ)) (𝓝[>] 0) atTop :=
      Real.tendsto_log_atTop.comp hArg
    have hR : Tendsto (fun δ : ℝ => sqrt (R / log (1 + u / δ))) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.div_atTop hLog)
    change Tendsto (closedFormRadical R u) (𝓝[>] 0) (𝓝 (closedFormRadical R u 0))
    rw [show closedFormRadical R u 0 = 0 by simp [closedFormRadical]]
    refine hR.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp only [closedFormRadical, if_neg (mem_Ioi.mp hz).ne']
  · have hArg : 1 < 1 + u / δ := lt_add_of_pos_right _ (div_pos hu hpos)
    have hLogPos : 0 < log (1 + u / δ) := Real.log_pos hArg
    have hA : ContinuousAt (fun z : ℝ => 1 + u / z) δ :=
      continuousAt_const.add (continuousAt_const.div continuousAt_id hpos.ne')
    have hLogAt : ContinuousAt log (1 + u / δ) := Real.continuousAt_log (zero_lt_one.trans hArg).ne'
    have hLog : ContinuousAt (fun z : ℝ => log (1 + u / z)) δ := ContinuousAt.comp' (f := fun z : ℝ => 1 + u / z) hLogAt hA
    have hRatio : ContinuousAt (fun z : ℝ => R / log (1 + u / z)) δ :=
      continuousAt_const.div hLog hLogPos.ne'
    have hRoot : ContinuousAt sqrt (R / log (1 + u / δ)) := Real.continuous_sqrt.continuousAt
    have hF : ContinuousAt (fun z : ℝ => sqrt (R / log (1 + u / z))) δ := ContinuousAt.comp' (f := fun z : ℝ => R / log (1 + u / z)) hRoot hRatio
    refine (hF.congr_of_eventuallyEq ?_).continuousWithinAt
    filter_upwards [Ioi_mem_nhds hpos] with z hz
    simp only [closedFormRadical, if_neg (mem_Ioi.mp hz).ne']

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
