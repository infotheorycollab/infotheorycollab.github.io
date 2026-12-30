import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Elevation
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Finset

theorem fall_nat (j N r : ℕ) (h : 0 < N) :
    fall (j/N) (1/N) r = (j.descFactorial r : ℝ)/(N:ℝ)^r := by
  induction r with
  | zero => simp [fall]
  | succ r ih =>
    rw [fall,ih,Nat.descFactorial_succ]
    rcases le_or_gt r j with hr|hr
    · rw [Nat.cast_mul,Nat.cast_sub hr,pow_succ]
      ring
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hr]
    simp

theorem choose_split {r n j i : ℕ} (hj : j ≤ r+n) (hi : i ≤ n) (he : i ≤ j) :
    (r+n).choose j * j.choose i * (r+n-j).choose (n-i) =
      (r+n).choose n * n.choose i * r.choose (j-i) := by
  rw [Nat.choose_mul he,Nat.choose_mul hi]
  have hx : j-i ≤ r+n-i := by omega
  have hy : n-i ≤ r+n-i := by omega
  by_cases h : r < j-i
  · rw [Nat.choose_eq_zero_of_lt (show r+n-j < n-i by omega),
      Nat.choose_eq_zero_of_lt (show r < j-i by omega)]
    simp
  have hz : n-i ≤ r+n-j := by omega
  rw [mul_assoc,mul_assoc]
  congr 1
  rw [← Nat.choose_symm hx,show r+n-i-(j-i)=r+n-j by omega,
    Nat.choose_mul hz,← Nat.choose_symm (show j-i ≤ r by omega),
    show r+n-i-(n-i)=r by omega,show r+n-j-(n-i)=r-(j-i) by omega]

theorem desc_split {r n j i : ℕ} (hj : j ≤ r+n) (hi : i ≤ n) (he : i ≤ j) :
    (r+n).choose j * j.descFactorial i * (r+n-j).descFactorial (n-i) =
      (r+n).descFactorial n * r.choose (j-i) := by
  simp only [Nat.descFactorial_eq_factorial_mul_choose]
  calc
    _ = (r+n).choose j * j.choose i * (r+n-j).choose (n-i) *
        i.factorial * (n-i).factorial := by ring
    _ = _ := by
      rw [choose_split hj hi he,← Nat.choose_mul_factorial_mul_factorial hi] <;> ring

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.fall_nat, ``PPT.choose_split, ``PPT.desc_split] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
