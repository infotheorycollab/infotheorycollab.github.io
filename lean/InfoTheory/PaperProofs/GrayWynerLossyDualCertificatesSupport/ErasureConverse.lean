import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.ErasureRisk
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Known Bridge
namespace Binary

theorem entropy_jensen {q : Bool → ℝ} (s : Split q) :
    s.avg (fun r => binaryEntropy (err r)) ≤ binaryEntropy (s.avg err) := by
  have hb (i) : err (s.r i) ∈ Icc (0:ℝ) 1 := by
    have hx := (err_properties (s.rows i)).1
    exact ⟨hx.1,by linarith [hx.2]⟩
  have hm := (convex_Icc (0:ℝ) 1).sum_mem (t := Finset.univ) (w := s.w)
    (z := fun i => err (s.r i)) (fun i _ => s.weights.1 i) s.weights.2 (fun i _ => hb i)
  have hj := strictConcave_binEntropy.concaveOn.le_map_sum (t := Finset.univ) (w := s.w)
    (p := fun i => err (s.r i)) (fun i _ => s.weights.1 i) s.weights.2 (fun i _ => hb i)
  simp only [smul_eq_mul] at hj hm
  unfold Split.avg
  rw [binaryEntropy_eq_binEntropy hm.1 hm.2]
  simp_rw [fun i => binaryEntropy_eq_binEntropy (hb i).1 (hb i).2,← mul_div_assoc,
    ← Finset.sum_div]
  exact div_le_div_of_nonneg_right hj (log_pos (by norm_num : (1:ℝ) < 2)).le

theorem erasure_converse {e D : ℝ} (he : e ∈ Icc (0:ℝ) 1) (h₀ : 0 < e)
    (hD : D ≤ e/2) (s : Split (law (1/2))) (h : s.avg (E he).e ≤ D) :
    e*(1-binaryEntropy (D/e)) ≤ (E he).common s := by
  have hn : 0 ≤ s.avg err := Finset.sum_nonneg fun i _ =>
    mul_nonneg (s.weights.1 i) (err_properties (s.rows i)).1.1
  have hu : s.avg err ≤ D/e := by
    rw [le_div_iff₀ h₀]
    refine le_trans ?_ h
    unfold Split.avg
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_assoc,mul_comm _ e]
    exact mul_le_mul_of_nonneg_left (risk_lower he (s.rows i)) (s.weights.1 i)
  have hd : D/e ≤ 1/2 := (div_le_iff₀ h₀).mpr (by linarith)
  have hi := (entropy_jensen s).trans (binaryEntropy_strictMonoOn.monotoneOn
    ⟨hn,hu.trans hd⟩ ⟨hn.trans hu,hd⟩ hu)
  have ha : s.avg (E he).H = e*s.avg (fun r => binaryEntropy (err r)) := by
    unfold Split.avg
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [erasure_err he (s.rows i)]; ring
  rw [Layer.common,erasure_H he half,binaryEntropy_half,ha]
  linarith only [mul_le_mul_of_nonneg_left hi he.1]

end Binary

open Lean in
run_cmd do
  for n in #[``Binary.entropy_jensen, ``Binary.erasure_converse] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
