import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.TimeShare
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.SliceEncoders
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.DiagonalWeights
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Broadcast
namespace Binary

def low (p c D : ℝ) := if D ≤ c then binaryEntropy (mix p D) - binaryEntropy D
  else (p-D)/(p-c)*(binaryEntropy (mix p c) - binaryEntropy c)

variable {p e c D : ℝ} (he : e ∈ Icc (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1)

theorem shared_point {t x : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1)
    (hD : 0 ≤ D) (ha : e*(t*x+(1-t)/2) ≤ D) (hb : t*x+(1-t)*p ≤ D)
    (hk : e*(1-binaryEntropy x) ≤ binaryEntropy (mix p x)-binaryEntropy x) :
    t*(binaryEntropy (mix p x)-binaryEntropy x) ∈
      rates (E he) (S hp) (law (1/2)) D D := by
  apply common_only _ _ (share ht hx) _ _ ((erasure_bound ht hx he).trans ha)
    ((crossover_bound ht hx hp).trans hb) hD hD
  · rw [erasure_rate,mul_assoc]
    exact mul_le_mul_of_nonneg_left hk ht.1
  · exact (crossover_rate ht hx hp).le

theorem low_point (h₀ : p ∈ Ioo (0:ℝ) (1/2)) (h : p < e/2) (h₁ : e < 1)
    (hc : c ∈ Ioo 0 p) (hD : D ∈ Icc 0 (threshold e p c))
    (hk : 1-binaryEntropy p ≤ (1-e)*(1-binaryEntropy c)) :
    low p c D ∈ rates (E he) (S hp) (law (1/2)) D D := by
  unfold low
  split
  next hx =>
    have hz : D ∈ Icc (0:ℝ) 1 := ⟨hD.1,hx.trans (hc.2.le.trans hp.2)⟩
    have ht : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
    simpa using shared_point he hp ht hz hD.1
      (by simpa using mul_le_of_le_one_left hD.1 he.2) (by simp)
      (dominance h₀ he.2 hc ⟨hD.1,hx⟩ hk)
  next hx =>
    obtain ⟨ht,ha,hb⟩ := interpolate hc h h₁ (D := D) ⟨(not_le.mp hx).le,hD.2⟩
    exact shared_point he hp ht ⟨hc.1.le,hc.2.le.trans hp.2⟩ hD.1 ha hb.le
      (dominance h₀ he.2 hc ⟨hc.1.le,le_rfl⟩ hk)

theorem high_point (h₀ : 0 < e) (hD : p ≤ D) (h : D ≤ e/2) :
    e*(1-binaryEntropy (D/e)) ∈ rates (E he) (S hp) (law (1/2)) D D := by
  have hd := hp.1.trans hD
  have hx : D/e ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hd h₀.le,(div_le_one h₀).mpr (by linarith)⟩
  have ht : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  apply private_only _ _ (share ht hx) _ _ ((crossover_side hp).trans hD) hd hd
  · rw [erasure_rate,one_mul]
  · simpa [mul_div_cancel₀ _ h₀.ne'] using erasure_bound ht hx he

theorem zero_point (hD : p ≤ D) (h : e/2 ≤ D) :
    0 ∈ rates (E he) (S hp) (law (1/2)) D D := by
  have hd := hp.1.trans hD
  have ht : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  apply private_only _ _ (share ht half) _ _ ((crossover_side hp).trans hD) hd hd
  · rw [erasure_rate,zero_mul,zero_mul]
  · exact (erasure_bound ht half he).trans (by linarith)

end Binary

open Lean in
run_cmd do
  for n in #[``Binary.shared_point, ``Binary.low_point, ``Binary.high_point, ``Binary.zero_point] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
