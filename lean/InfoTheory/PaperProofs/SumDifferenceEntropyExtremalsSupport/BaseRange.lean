import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Gain
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

def ell (q : Weight) := -log q.val

theorem base_ranges (q : Weight) (h : 0 < q.val) (k : q.val ≤ 1/4) :
    |baseD q - (q.val*(ell q+1)-2*q.val^2*ell q)| ≤ 2*q.val^2 ∧
    |baseN q - (q.val*(2*log 2)-q.val^2*(2*ell q+2*log 2+1))| ≤ q.val^4 := by
  have h₁ := (le_div_iff₀ h).mp (F_lower q h (by linarith))
  have h₂ := F_identity q h (by linarith)
  have ha := log_le_sub_one_of_pos (show 0 < 1+q.val by positivity)
  have hb := log_nonpos (show 0 ≤ 1-q.val by linarith) (by linarith)
  unfold baseD baseN ell
  constructor
  · rw [abs_le]
    constructor
    · linarith only [h₁,mul_nonneg (sq_nonneg q.val) (show 0 ≤ log 2 by linarith [log_two_gt_d9])]
    linarith only [h₂,mul_le_mul_of_nonneg_left ha (show 0 ≤ 1-q.val^2 by nlinarith),
      mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ q.val*(1-q.val) by nlinarith) hb,
      pow_nonneg h.le 3,sq_nonneg q.val]
  obtain ⟨hu,hv⟩ := small_h (by positivity : 0 < q.val^2) (by nlinarith)
  rw [log_pow] at hu hv
  norm_num at hu hv
  rw [abs_le]
  constructor <;> linarith only [hu,hv,pow_nonneg h.le 4]

theorem base_lower (q : Weight) (h : 0 < q.val) (k : q.val ≤ 1/4) :
    q.val*ell q/10 ≤ baseD q := by
  apply (quarter_F q h k).trans
  unfold baseD
  exact le_add_of_nonneg_right (mul_nonneg (by nlinarith) (log_nonneg (by norm_num)))

open Lean in
run_cmd do
  for n in #[``ell, ``base_ranges, ``base_lower] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
