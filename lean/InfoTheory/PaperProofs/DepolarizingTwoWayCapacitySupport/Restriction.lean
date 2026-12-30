import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Slice
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Tangent
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Finset

set_option maxHeartbeats 900000 in
theorem directional (n : ℕ) (c : ℕ → ℝ) (x y : ℂ) (p : ℝ) :
    HasDerivAt (fun t : ℂ => sector (n+1) c (x+p*t) (y+(1-(p:ℂ))*t))
      ((↑(n+1):ℂ)*sector n (slice p c) x y) 0 := by
  let a (j : ℕ) : ℂ :=
    ((n+1).choose j:ℂ) * (c j:ℂ) * j * x^(j-1) * p * y^(n+1-j)
  let b (j : ℕ) : ℂ :=
    ((n+1).choose j:ℂ) * (c j:ℂ) * x^j * ↑(n+1-j) * y^(n+1-j-1) * (1-(p:ℂ))
  have he : HasDerivAt (fun t : ℂ => sector (n+1) c (x+p*t) (y+(1-(p:ℂ))*t))
      (∑ j ∈ range (n+2), (a j + b j)) 0 := by
    unfold sector
    apply HasDerivAt.fun_sum
    intro j hj
    have hu := (((hasDerivAt_id' (0:ℂ)).const_mul (p:ℂ)).const_add x).pow j
    have hv := (((hasDerivAt_id' (0:ℂ)).const_mul (1-(p:ℂ))).const_add y).pow (n+1-j)
    have hm := (hu.const_mul (((n+1).choose j:ℂ)*(c j:ℂ))).mul hv
    convert hm using 1 <;> first | (funext t; simp only [Pi.mul_apply,Pi.pow_apply]; ring) |
      (simp only [a,b,mul_zero,add_zero,mul_one,Pi.pow_apply]; ring)
  apply he.congr_deriv
  rw [sum_add_distrib,sum_range_succ' a,sum_range_succ b,show a 0 = 0 by simp [a],
    show b (n+1) = 0 by simp [b],add_zero,add_zero,← sum_add_distrib]
  unfold sector
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have ha := congrArg (Nat.cast : ℕ → ℂ) (Nat.add_one_mul_choose_eq n j)
  have hb := congrArg (Nat.cast : ℕ → ℂ) (Nat.choose_mul_succ_eq n j)
  simp only [Nat.cast_mul] at ha hb
  simp only [a,b,slice,Nat.succ_sub_succ,Nat.sub_zero,
    show n+1-j-1=n-j by omega,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_sub,Complex.ofReal_one]
  linear_combination -(c (j+1) * x^j * p * y^(n-j))*ha -
    (c j * x^j * y^(n-j)*(1-(p:ℂ)))*hb

/-- Contract one input against an isotropic state. The partial-transpose
coordinate uses the Bernstein shift p ↦ p−1/2. -/
theorem restrict {n : ℕ} {c v : ℕ → ℝ} (h : Paired (n+1) c v) (p : ℝ) :
    Paired n (slice p c) (slice (p-1/2) v) := by
  intro x y
  have he : (fun t : ℂ => sector (n+1) c (x+p*t) (y+(1-(p:ℂ))*t)) =
      (fun t : ℂ => sector (n+1) v ((x-y)/2+↑(p-1/2:ℝ)*t)
        ((x+3*y)/2+(1-↑(p-1/2:ℝ))*t)) := by
    funext t
    rw [h]
    push_cast
    congr 1 <;> ring
  have hh := directional n c x y p
  rw [he] at hh
  apply mul_left_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n : (↑(n+1):ℂ) ≠ 0)
  exact hh.unique (directional n v ((x-y)/2) ((x+3*y)/2) (p-1/2))

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.directional, ``PPT.restrict] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
