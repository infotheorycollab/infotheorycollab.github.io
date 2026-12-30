import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Kernel
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Quadratic
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Finset

theorem loss_coeff (x : ℝ) (n : ℕ) :
    x * loss x 0 n = -((n:ℝ)*(n-1)/2)*x^n := by
  cases n with
  | zero => simp [loss]
  | succ n =>
    rw [loss_zero,pow_succ]
    push_cast
    ring

theorem loss_unit (n : ℕ) : loss 1 0 n = -((n:ℝ)*(n-1)/2) := by
  simpa using loss_coeff 1 n

def curv (n i : ℕ) (q : ℝ) :=
  q^i * ((1-q)^(n-i)*((n-i:ℕ)*((↑(n-i):ℝ)-1)*(-1)^2/(2*(1-q)^2))) +
  (q^i*i*1/q) * ((1-q)^(n-i)*(n-i:ℕ)*(-1)/(1-q)) +
  (q^i*(i*((i:ℝ)-1)*1^2/(2*q^2))) * (1-q)^(n-i)

def linearCoeff (n i : ℕ) (q : ℝ) :=
  q^i*((1-q)^(n-i)*(n-i:ℕ)*(-1)/(1-q)) + q^i*i*1/q*(1-q)^(n-i)

theorem basis_expansion {q : ℝ} (hq : 0 < q) (hu : q < 1) (n i : ℕ) :
    Expansion (fun x => x^i*(1-x)^(n-i)) q (q^i*(1-q)^(n-i))
      (linearCoeff n i q) (curv n i q) := by
  have h₁ : Expansion id q q 1 0 := by
    convert Expansion.affine q q 1 using 1
    funext x
    simp
  have h₂ : Expansion (fun x => 1-x) q (1-q) (-1) 0 := by
    convert Expansion.affine q (1-q) (-1) using 1
    funext x
    ring
  simpa only [mul_zero,zero_div,zero_add,linearCoeff,curv,id_eq] using
    (h₁.power hq.ne' i).times (h₂.power (sub_pos.mpr hu).ne' (n-i))

set_option maxHeartbeats 700000 in
theorem gap_zero {q : ℝ} (hq : 0 < q) (hu : q < 1) {n i : ℕ} (hi : i ≤ n) :
    gap n i q 0 = -(q*(1-q))*curv n i q := by
  have ht := sub_pos.mpr hu
  have ha : loss q 0 i = -((i:ℝ)*(i-1)/2)*q^i/q := by
    rw [eq_div_iff hq.ne',mul_comm]
    exact loss_coeff _ _
  have hb : loss (1-q) 0 (n-i) =
      -((↑(n-i):ℝ)*(↑(n-i)-1)/2)*(1-q)^(n-i)/(1-q) := by
    rw [eq_div_iff ht.ne',mul_comm]
    exact loss_coeff _ _
  unfold gap curv
  rw [ha,hb,loss_unit,fall_loss]
  simp only [Nat.cast_sub hi,zero_mul,add_zero]
  field_simp
  ring

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.loss_coeff, ``PPT.loss_unit, ``PPT.basis_expansion, ``PPT.gap_zero] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
