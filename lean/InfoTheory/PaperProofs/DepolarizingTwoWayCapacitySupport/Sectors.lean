import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Circle
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Finset

/-- Homogeneous sector trace, with the error weight first. -/
def sector (n : ℕ) (c : ℕ → ℝ) (x y : ℂ) : ℂ :=
  ∑ j ∈ range (n+1), (↑(n.choose j) * (c j : ℂ)) * x^j * y^(n-j)

def expect (n : ℕ) (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (n+1), ((n.choose j : ℝ) * c j) * x^j * (1-x)^(n-j)

/-- Rains sector representation. Trace pairing against arbitrary Bell/error
weights x,y is preserved by transposition, which gives antisymmetric and
symmetric trace weights (x-y)/2 and (x+3y)/2, respectively. -/
def Paired (n : ℕ) (c v : ℕ → ℝ) : Prop :=
  ∀ x y, sector n c x y = sector n v ((x-y)/2) ((x+3*y)/2)

variable {n : ℕ} {c v : ℕ → ℝ}

theorem sector_real (n : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    sector n c x (1-x) = (expect n c x : ℂ) := by
  simp [sector,expect]

theorem homogeneous (n : ℕ) (c : ℕ → ℝ) (a x y : ℂ) :
    sector n c (a*x) (a*y) = a^n * sector n c x y := by
  unfold sector
  rw [mul_sum]
  refine sum_congr rfl (fun j hj => ?_)
  have h := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [mul_pow,mul_pow]
  conv_rhs => lhs; rw [← Nat.add_sub_of_le h, pow_add]
  ring

theorem shift (h : Paired n c v) (x : ℂ) :
    sector n c x (1-x) = sector n v (x-1/2) (3/2-x) := by
  rw [h]
  congr 1 <;> ring

theorem gf (h : Paired n c v) (t : ℂ) :
    ∑ j ∈ range (n+1), (↑(n.choose j) * (v j : ℂ)) * t^j =
      sector n c ((1+3*t)/2) ((1-t)/2) := by
  rw [h,show ((1+3*t)/2-(1-t)/2)/2 = t by ring,
    show ((1+3*t)/2+3*((1-t)/2))/2 = 1 by ring]
  simp [sector]

theorem gf_expand (h : Paired n c v) (t : ℂ) :
    ∑ j ∈ range (n+1), (↑(n.choose j) * (v j : ℂ)) * t^j =
      1/2^n * sector n c (1+3*t) (1-t) := by
  rw [gf h,← one_div_pow,← homogeneous]
  congr 1 <;> ring

theorem gf_ratio (h : Paired n c v) {t : ℂ} (ht : t ≠ -1) :
    ∑ j ∈ range (n+1), (↑(n.choose j) * (v j : ℂ)) * t^j =
      (1+t)^n * sector n c ((1+3*t)/(2*(1+t))) (1-(1+3*t)/(2*(1+t))) := by
  have hn : 1+t ≠ 0 := fun he => ht (by linear_combination he)
  rw [gf h,← homogeneous]
  congr 1 <;> field_simp <;> ring

theorem shift_real (h : Paired n c v) (x : ℝ) :
    expect n c x = expect n v (x-1/2) := by
  apply Complex.ofReal_injective
  rw [← sector_real,← sector_real,shift h]
  push_cast
  congr 1 <;> ring

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.sector_real, ``PPT.homogeneous, ``PPT.shift, ``PPT.gf, ``PPT.gf_expand, ``PPT.gf_ratio, ``PPT.shift_real] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
