import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Pieces
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Order
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Finset

/-- One-sided localization. The ramp equals one at p, and only the loss
towards smaller q enters the comparison lemma. -/
def ramp (p x : ℝ) := 1 + (x-p)/(3/2-p)

theorem ramp_pos {p x : ℝ} (hu : p < 1/2) (hx : 0 ≤ x) : 0 < ramp p x := by
  unfold ramp
  have h : 0 < 3/2-p := by linarith
  suffices -1 < (x-p)/(3/2-p) by linarith
  rw [lt_div_iff₀ h]
  linarith

theorem ramp_block {p : ℝ} (hp : 0 < p) (hu : p < 1/2) :
    Block 1 2 (ramp p) := by
  let c (i : ℕ) := if i = 0 then ramp p 0 else ramp p 1
  let v (i : ℕ) := if i = 0 then ramp p (1/2) else ramp p (3/2)
  have h : 0 < 3/2-p := by linarith
  refine ⟨c,v,?_,fun i hi => ?_,fun i hi => ?_,?_⟩
  · intro x y
    norm_num [sector,c,v,ramp,sum_range_succ,div_eq_mul_inv]
    <;> ring
  · unfold c
    split_ifs <;> exact (ramp_pos hu (by norm_num)).le
  · unfold v
    split_ifs
    · rw [abs_of_pos (ramp_pos hu (by norm_num))]
      unfold ramp
      suffices (1/2-p)/(3/2-p) ≤ 1 by linarith
      rw [div_le_one h]
      <;> linarith
    rw [abs_of_pos (ramp_pos hu (by norm_num))]
    unfold ramp
    rw [div_self h.ne']
    norm_num
  funext x
  norm_num [expect,c,ramp,sum_range_succ,div_eq_mul_inv]
  <;> ring

theorem interior_block : Block 2 9 (fun x => x*(1-x)) := by
  have h := (affine_block (q := 1) (by constructor <;> norm_num) (by norm_num : |(1:ℝ)| ≤ 1)).times
    (affine_block (q := 0) (by constructor <;> norm_num) (by norm_num : |(-1:ℝ)| ≤ 1))
  convert h using 1 <;> first | (funext x;ring) | norm_num

def localized (F : ℝ → ℝ) (p : ℝ) (k m : ℕ) (x : ℝ) :=
  F x^k * ramp p x^m * (x*(1-x))

theorem localized_block {p L : ℝ} {n : ℕ} {F : ℝ → ℝ}
    (hp : 0 < p) (hu : p < 1/2) (hF : Block n L F) (k m : ℕ) :
    Block (k*n+m+2) (L^k*2^m*9) (localized F p k m) := by
  unfold localized
  simpa only [Nat.mul_one] using
    ((hF.power k).times ((ramp_block hp hu).power m)).times interior_block

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.ramp_pos, ``PPT.ramp_block, ``PPT.interior_block, ``PPT.localized_block] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
