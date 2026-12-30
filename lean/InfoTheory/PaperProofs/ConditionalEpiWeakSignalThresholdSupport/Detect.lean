import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Scales
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Observable
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open Set
namespace Bump
variable {j k : ℕ}

def event (j : ℕ) := Icc (radius j) (radius j + 1/8)
def window := Icc (1:ℝ) (3/2)

theorem detects (hj : 0 < j) {u b : ℝ} (hu : u ∈ Icc (0:ℝ) (1/4))
    (hb : b ∈ Icc (0:ℝ) (1/8)) (k : ℕ) :
    (radius k + b ∈ event j ↔ k = j) ∧
    (u + scale j * (radius k + b) ∈ window ↔ k = j) := by
  have hr := large hj
  have hr' : 0 < radius j := by linarith
  have hs : 0 < scale j := inv_pos.mpr hr'
  have he : scale j * radius j = 1 := inv_mul_cancel₀ hr'.ne'
  have h1 : scale j ≤ 1/2 := by
    have := mul_le_mul_of_nonneg_left hr hs.le
    linarith
  have hb1 : 0 ≤ scale j * b := mul_nonneg hs.le hb.1
  have hb2 := mul_le_mul h1 hb.2 hb.1 (by norm_num)
  simp only [event,window,mem_Icc,mul_add]
  rcases lt_trichotomy k j with h|h|h
  · have ht := separated h
    have hu' := mul_le_mul_of_nonneg_left ht hs.le
    have ha : radius k + b < radius j := by linarith [hb.2]
    have hc : u + (scale j * radius k + scale j * b) < 1 := by linarith [hu.2]
    simp [h.ne,not_le.mpr ha,not_le.mpr hc]
  · subst k
    simp only [he,iff_true]
    exact ⟨⟨by linarith [hb.1],by linarith [hb.2]⟩,
      ⟨by linarith [hu.1],by linarith [hu.2]⟩⟩
  have ht := separated h
  have hu' := mul_le_mul_of_nonneg_left ht hs.le
  have ha : radius j + 1/8 < radius k + b := by linarith [hb.1]
  have hc : 3/2 < u + (scale j * radius k + scale j * b) := by linarith [hu.1]
  simp only [h.ne',not_le.mpr ha,not_le.mpr hc,and_false,iff_self,and_self]

end Bump

open Lean in
run_cmd do
  for n in #[``Bump.event, ``Bump.window, ``Bump.detects] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
