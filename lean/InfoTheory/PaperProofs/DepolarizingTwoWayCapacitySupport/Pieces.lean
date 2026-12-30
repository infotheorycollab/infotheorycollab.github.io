import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Block
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Flatten
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Finset

theorem affine_block {q t : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (ht : |t| ≤ 1) :
    Block 1 3 (fun x => 1+t*(x-q)) := by
  let c (i : ℕ) := if i = 0 then 1+t*(0-q) else 1+t*(1-q)
  let v (i : ℕ) := if i = 0 then 1+t*(1/2-q) else 1+t*(3/2-q)
  have h1 := hq.1
  have h2 := hq.2
  have he (x : ℝ) (hx : |x-q| ≤ 1) : 0 ≤ 1+t*(x-q) := by
    have h : |t*(x-q)| ≤ 1 := by rw [abs_mul];exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans hx
    linarith [(abs_le.mp h).1]
  have hh (x : ℝ) (hx : |x-q| ≤ 2) : |1+t*(x-q)| ≤ 3 := by
    have h : |t*(x-q)| ≤ 2 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans hx
    exact (abs_add_le _ _).trans (by rw [abs_one];linarith)
  refine ⟨c,v,?_,fun i hi => ?_,fun i hi => ?_,?_⟩
  · intro x y
    norm_num [sector,c,v,sum_range_succ]
    ring
  · unfold c
    split_ifs <;> apply he <;> rw [abs_le] <;> constructor <;> linarith
  · unfold v
    split_ifs <;> apply hh <;> rw [abs_le] <;> constructor <;> linarith
  funext x
  norm_num [expect,c,sum_range_succ]
  ring

theorem penalty_block {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) :
    Block 2 9 (fun x => 1-(x-q)^2) := by
  have h := (affine_block hq (by norm_num : |(1:ℝ)| ≤ 1)).times
    (affine_block hq (by norm_num : |(-1:ℝ)| ≤ 1))
  convert h using 1 <;> first | (funext x;ring) | norm_num

theorem symmetric_block {q t : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (ht : |t| ≤ 1) (m : ℕ) :
    Block m (3^m) (fun x => sym m t (x-q)) := by
  have h := (((affine_block hq ht).power m).plus
    ((affine_block hq (by simpa using ht : |-t| ≤ 1)).power m)).scale
      (by norm_num : (0:ℝ) ≤ 1/2)
  rw [Nat.mul_one] at h
  unfold sym
  convert h using 1
  · ring
  funext x
  ring

theorem flattened_block {f : ℝ → ℝ} {b : ℕ} {L q t : ℝ} (hf : Block b L f)
    (hq : q ∈ Set.Icc (0:ℝ) 1) (ht : |t| ≤ 1) (a r m : ℕ) :
    Block (a*b+r*2+m) (L^a*9^r*3^m) (flatBlock f q t a r m) :=
  ((hf.power a).times ((penalty_block hq).power r)).times (symmetric_block hq ht m)

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.affine_block, ``PPT.penalty_block, ``PPT.symmetric_block, ``PPT.flattened_block] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
