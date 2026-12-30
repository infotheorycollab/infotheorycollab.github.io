import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Outer
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open Real
variable {t : ℕ} {α β : Type} {u v : ℝ}

def threshold : ℝ := √(1443/1250) - 1443/2500

theorem root_bracket : 0.497230 < threshold ∧ threshold < 0.497231 ∧
    0.002769 < 1/2 - threshold := by
  have hl : 1.074430 < √(1443/1250) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hu : √(1443/1250) < 1.074431 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  unfold threshold
  exact ⟨by linarith,by linarith,by linarith⟩

theorem root_bound {r : ℝ} (hr : r ≤ 1/2) (he : r ≤ 0.4228 + √(1-2*r)) :
    r ≤ threshold := by
  by_cases h : r ≤ 0.4228
  · linarith [root_bracket.1]
  have hs := (Real.le_sqrt (show 0 ≤ r - 0.4228 by linarith) (by linarith : 0 ≤ 1-2*r)).mp
    (by linarith : r - 0.4228 ≤ √(1-2*r))
  rw [threshold,le_sub_iff_add_le]
  apply Real.le_sqrt_of_sq_le
  linarith only [hs]

theorem strict_ceiling {r E : ℝ} (hr : r ≤ 1/2) (h : threshold < r)
    (hc : min r E ≤ 0.4228 + √(1-2*r)) :
    E ≤ 0.4228 + √(1-2*r) ∧ 0.4228 + √(1-2*r) < r := by
  have hl := not_le.mp (fun he => h.not_ge (root_bound hr he))
  exact ⟨(min_le_iff.mp hc).resolve_left hl.not_ge,hl⟩

open Lean in
run_cmd do
  for n in #[``threshold, ``root_bracket, ``root_bound, ``strict_ceiling] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
