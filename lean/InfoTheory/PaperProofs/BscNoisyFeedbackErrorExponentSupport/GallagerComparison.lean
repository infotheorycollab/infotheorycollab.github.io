import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.IdentificationSlope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real Filter Topology
noncomputable section

def gallagerId (a d ρ : ℝ) :=
  -log (ccMix a d ρ ^ (1+ρ) + ccMix (1-a) d ρ ^ (1+ρ))

theorem ccRow_pos {a d b : ℝ} (ha : 0 < a ∧ a < 1) (hd : 0 < d ∧ d < 1)
    (hb : 0 < b ∧ b < 1) (ρ : ℝ) : 0 < ccRow a d b ρ := by
  exact add_pos (mul_pos (rpow_pos_of_pos hb.1 _) (rpow_pos_of_pos (ccMix_pos ha.1 hd _) _))
    (mul_pos (rpow_pos_of_pos (sub_pos.mpr hb.2) _)
      (rpow_pos_of_pos (ccMix_pos (sub_pos.mpr ha.2) hd _) _))

theorem gallager_rows {a d : ℝ} (ha : 0 < a ∧ a < 1) (hd : 0 < d ∧ d < 1) (ρ : ℝ) :
    gallagerId a d ρ = -log ((1-d)*ccRow a d a ρ + d*ccRow a d (1/2) ρ) := by
  unfold gallagerId ccRow ccTerm
  rw [rpow_add (ccMix_pos ha.1 hd ρ),rpow_add (ccMix_pos (sub_pos.mpr ha.2) hd ρ),
    rpow_one,rpow_one,show (1:ℝ)-1/2 = 1/2 by norm_num]
  unfold ccMix
  ring

theorem gallager_comparison {a d : ℝ} (ha : 0 < a ∧ a < 1) (hd : 0 < d ∧ d < 1) (ρ : ℝ) :
    gallagerId a d ρ ≤ ccExponent a d ρ ∧ gallagerId a d 0 = ccExponent a d 0 := by
  rw [gallager_rows ha hd ρ,gallager_rows ha hd 0]
  unfold ccExponent
  constructor
  · have h := strictConcaveOn_log_Ioi.concaveOn.2
      (Set.mem_Ioi.mpr (ccRow_pos ha hd ha ρ))
      (Set.mem_Ioi.mpr (ccRow_pos ha hd (b:=1/2) (by norm_num) ρ))
      (sub_nonneg.mpr hd.2.le) hd.1.le (by ring)
    simp only [smul_eq_mul] at h
    linarith
  · simp [ccRow_zero]

theorem positive_shell_gap {p q d R : ℝ} (hp : 0 < p ∧ p < 1/2)
    (hq : 0 ≤ q ∧ q < 1/2) (hd : 0 < d ∧ d < 1) (hR : R < identificationInfo p q d) :
    ∃ ρ ∈ Set.Ioc (0:ℝ) 1, ρ*R < ccExponent (idPlus p q) d ρ := by
  have h := (identification_slope hp hq hd).tendsto_slope_zero_right.eventually
    (lt_mem_nhds hR)
  have hs : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ρ ∈ Set.Ioc (0:ℝ) 1 :=
    (eventually_mem_nhdsWithin.and ((gt_mem_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds)).mono fun _ ht => ⟨ht.1,ht.2.le⟩
  obtain ⟨ρ,hρ,hr⟩ := (hs.and h).exists
  have hz : ccExponent (idPlus p q) d 0 = 0 := by simp [ccExponent,ccRow_zero]
  simp only [zero_add,hz,sub_zero,smul_eq_mul] at hr
  exact ⟨ρ,hρ,(lt_inv_mul_iff₀ hρ.1).mp hr⟩

end
open Lean Elab Command in
run_cmd do
  for result in #[``gallager_comparison,``positive_shell_gap] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
