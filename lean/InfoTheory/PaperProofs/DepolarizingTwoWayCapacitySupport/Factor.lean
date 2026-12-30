import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Sectors
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Finset

/-- Multiplication by the linear factor ux+vy in the homogeneous Bernstein basis. -/
def linear (n : ℕ) (c : ℕ → ℝ) (u v : ℝ) (j : ℕ) : ℝ :=
  ((if j=0 then 0 else ↑(n.choose (j-1))*c (j-1)*u) + ↑(n.choose j)*c j*v) /
    ↑((n+1).choose j)

theorem linear_nonneg {n : ℕ} {c : ℕ → ℝ} {u v : ℝ} (hc : ∀ j, 0 ≤ c j)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (j : ℕ) : 0 ≤ linear n c u v j := by
  have h1 := hc j
  have h2 := hc (j-1)
  unfold linear
  split_ifs <;> positivity

theorem linear_sector (n : ℕ) (c : ℕ → ℝ) (u v : ℝ) (x y : ℂ) :
    sector (n+1) (linear n c u v) x y = sector n c x y * (u*x+v*y) := by
  let L (j : ℕ) : ℂ :=
    (if j=0 then 0 else ↑(n.choose (j-1))*(c (j-1):ℂ)*u) * x^j * y^(n+1-j)
  let R (j : ℕ) : ℂ := ↑(n.choose j)*(c j:ℂ)*v*x^j*y^(n+1-j)
  have ha : sector (n+1) (linear n c u v) x y = ∑ j ∈ range (n+2), (L j + R j) := by
    refine sum_congr rfl (fun j hj => ?_)
    have hn : (↑((n+1).choose j) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hj))).ne'
    simp only [L,R,linear]
    push_cast
    rw [mul_div_cancel₀ _ hn]
    split_ifs <;> push_cast <;> ring
  have hl : ∑ j ∈ range (n+2), L j = sector n c x y * (u*x) := by
    rw [sum_range_succ',show L 0 = 0 by simp [L],add_zero]
    unfold sector
    rw [sum_mul]
    refine sum_congr rfl (fun j hj => ?_)
    simp only [L,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,Nat.succ_sub_succ,Nat.sub_zero,pow_succ]
    ring
  have hr : ∑ j ∈ range (n+2), R j = sector n c x y * (v*y) := by
    rw [sum_range_succ,show R (n+1) = 0 by simp [R],add_zero]
    unfold sector
    rw [sum_mul]
    refine sum_congr rfl (fun j hj => ?_)
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    simp only [R,show n+1-j = n-j+1 by omega,pow_succ]
    ring
  rw [ha,sum_add_distrib,hl,hr,mul_add]

theorem linear_paired {n : ℕ} {c w : ℕ → ℝ} (h : Paired n c w) (u v : ℝ) :
    Paired (n+1) (linear n c u v) (linear n w ((3*u-v)/2) ((u+v)/2)) := by
  intro x y
  rw [linear_sector,linear_sector,h]
  push_cast
  ring

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.linear_nonneg, ``PPT.linear_sector, ``PPT.linear_paired] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
