import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Model
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real


theorem slope_residual {q L D N : ℝ} (hq : 0 < q) (hl : 100 ≤ L) (hk : q*L^2 ≤ 1)
    (hd : |D - (q*(L+1)-2*q^2*L)| ≤ 2*q^2)
    (hn : |N - (q*(2*log 2)-q^2*(2*L+2*log 2+1))| ≤ q^4) :
    |N-approxSlope q L*D| ≤ 20*q^2/L := by
  let z := approxSlope q L
  have hp : 0 < L := by linarith
  obtain ⟨h₁,h₂⟩ := model_bounds hq hl hk
  have h₃ : |z*(D-(q*(L+1)-2*q^2*L))| ≤ 2/L*(2*q^2) := by
    rw [abs_mul]
    exact mul_le_mul h₂ hd (abs_nonneg _) (by positivity)
  have h₄ : q^4 ≤ q^2/L := by
    have ht : q ≤ L := by nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ L^2 by nlinarith) hq.le]
    have hu : q^2*L ≤ 1 := by
      linarith only [hk,mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ q*L)]
    rw [le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg q)]
  have h₅ := mul_le_mul_of_nonneg_right (abs_le.mp h₁).1 (sq_nonneg q)
  have h₆ := mul_le_mul_of_nonneg_right (abs_le.mp h₁).2 (sq_nonneg q)
  have h₇ := mul_le_mul_of_nonneg_right
    (show 0 ≤ 2*log 2+1 by linarith [log_two_gt_d9]) (by positivity : 0 ≤ q^2/L)
  have h₈ := mul_le_mul_of_nonneg_right
    (show 2*log 2+1 ≤ 3 by linarith [log_two_lt_d9]) (by positivity : 0 ≤ q^2/L)
  have he : z*(q*(L+1)) = 2*log 2*q - 2*q^2*(L+1) + (2*log 2+1)*q^2*(L+1)/L := by
    unfold z approxSlope
    field_simp
  have hf : q^2/L*L = q^2 := div_mul_cancel₀ _ hp.ne'
  change |N-z*D| ≤ _
  rw [abs_le]
  change |z*L-2*log 2| ≤ _ at h₁
  change -(6/L)*q^2 ≤ (z*L-2*log 2)*q^2 at h₅
  change (z*L-2*log 2)*q^2 ≤ 6/L*q^2 at h₆
  have hg := congrArg (fun a => (2*log 2+1)*a) hf
  simp only [div_eq_mul_inv] at h₃ hn h₄ h₅ h₆ h₇ h₈ he hg ⊢
  constructor <;> linarith only [(abs_le.mp h₃).1,(abs_le.mp h₃).2,
    (abs_le.mp hn).1,(abs_le.mp hn).2,h₄,h₅,h₆,h₇,h₈,he,hg,show 0 ≤ q^2*L⁻¹ by positivity]

open Lean in
run_cmd do
  for n in #[``slope_residual] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
