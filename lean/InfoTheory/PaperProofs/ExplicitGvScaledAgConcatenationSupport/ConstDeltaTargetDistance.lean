import InfoTheory.Bridge.MrsGerber
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.InnerCodeExistence
import Lean.Util.CollectAxioms

/-! Connect the printed inverse-entropy inner-distance parameter to the tower margins. -/

open InfoTheory.Bridge

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

private theorem binEnt_eq_binaryEntropy_of_pos_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    binEnt x = binaryEntropy x := by
  simp only [binEnt, binaryEntropy, negPLogP, log2, InfoTheory.log2,
    not_le.mpr hx0, not_le.mpr hx1, not_le.mpr (sub_pos.mpr hx1), or_self, if_false]
  ring

/-- The GV rate determines the same distance as the inverse binary-entropy
parameter on the lower half of the unit interval. -/
theorem invBinaryEntropy_one_sub_RGV {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    invBinaryEntropy (1 - RGV δ) = δ := by
  rw [RGV, sub_sub_cancel, binEnt_eq_binaryEntropy_of_pos_lt_one hδ0 (by linarith only [hδ1])]
  exact invBinaryEntropy_binaryEntropy hδ0.le hδ1

/-- The printed choice `δin = h⁻¹(1-r) - τ` lies below `δ` and has a
strict entropy margin at the target inner rate `r`. -/
theorem constDelta_targetDistance_margins {δ r τ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hr : rCrit δ < r) (hr1 : r < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < invBinaryEntropy (1 - r)) :
    let δin := invBinaryEntropy (1 - r) - τ
    0 < δin ∧ δin < 1 / 2 ∧ δin < δ ∧ r < RGV δin := by
  intro δin
  have hlog0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCrit : 0 < rCrit δ := by
    have hlog := Real.log_lt_log (show 0 < (2 : ℝ)⁻¹ by norm_num)
      (show (2 : ℝ)⁻¹ < 1 - δ by linarith only [hδ1])
    rw [Real.log_inv] at hlog
    have h := (lt_div_iff₀ hlog0).mpr
      (show (-1 : ℝ) * Real.log 2 < Real.log (1 - δ) by simpa only [neg_one_mul] using hlog)
    unfold rCrit log2
    linarith only [h]
  have hr0 := hCrit.trans hr
  let q := invBinaryEntropy (1 - r)
  have hq := invBinaryEntropy_mem_Icc (sub_nonneg.mpr hr1.le) (by linarith only [hr0])
  have hEntQ : binaryEntropy q = 1 - r :=
    binaryEntropy_invBinaryEntropy (sub_nonneg.mpr hr1.le) (by linarith only [hr0])
  have hqδ : q < δ := by
    by_contra! hle
    have hmono := binaryEntropy_strictMonoOn.monotoneOn ⟨hδ0.le, hδ1.le⟩ hq hle
    rw [hEntQ, ← binEnt_eq_binaryEntropy_of_pos_lt_one hδ0 (by linarith only [hδ1])] at hmono
    have hCritGap := (rCrit_identities hδ0 hδ1).2.1
    unfold RGV at hCritGap
    linarith only [hmono, hCritGap, hr]
  have hin0 : 0 < δin := sub_pos.mpr hτ1
  have hinq : δin < q := sub_lt_self _ hτ0
  have hinHalf := hinq.trans_le hq.2
  have hGap := binaryEntropy_strictMonoOn ⟨hin0.le, hinHalf.le⟩ hq hinq
  rw [hEntQ, ← binEnt_eq_binaryEntropy_of_pos_lt_one hin0 (by linarith only [hinHalf])] at hGap
  exact ⟨hin0, hinHalf, hinq.trans hqδ, by unfold RGV; linarith only [hGap]⟩

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``invBinaryEntropy_one_sub_RGV, ``constDelta_targetDistance_margins] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
