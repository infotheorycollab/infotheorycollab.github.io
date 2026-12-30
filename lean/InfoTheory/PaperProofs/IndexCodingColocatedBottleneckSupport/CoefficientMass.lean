import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Horner
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open InfoTheory.PaperProofs.StrictLinearIipUndecidability
namespace RootGap

def magnitude (c : Coeff) := (c.1-c.2)+(c.2-c.1)

theorem magnitude_eq (c : Coeff) : (magnitude c : ℝ) = |(c.value:ℝ)| := by
  unfold magnitude SignedCode.value
  push_cast
  rcases le_total c.1 c.2 with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_add,Nat.cast_sub h,abs_of_nonpos]
    · ring
    exact sub_nonpos.mpr (Nat.cast_le.mpr h)
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,add_zero,Nat.cast_sub h,abs_of_nonneg]
  exact sub_nonneg.mpr (Nat.cast_le.mpr h)

def sums (P : Poly) : ℕ × ℕ :=
  P.foldr (fun c s => (magnitude c+s.1,if c.1 = c.2 then s.2 else s.1)) (0,0)

theorem mass_bound (P : Poly) (u : ℝ) (hu : |u| ≤ 1) :
    |evalAt P u| ≤ (sums P).1 := by
  induction P with
  | nil => simp [sums]
  | cons c P ih =>
    rw [eval_cons]
    change _ ≤ (↑(magnitude c+(sums P).1):ℝ)
    rw [Nat.cast_add,magnitude_eq]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans ih

/-- The second field drops all initial zero coefficients and the first
nonzero coefficient, leaving the mass of the positive powers of the quotient. -/
def denominator (k : Coeff) (P : Poly) := 1 + (sums (shift k P)).2

theorem denominator_pos (k : Coeff) (P : Poly) : 0 < denominator k P := by
  unfold denominator
  omega

end RootGap

open Lean in
run_cmd do
  for n in #[``RootGap.magnitude, ``RootGap.magnitude_eq, ``RootGap.sums, ``RootGap.mass_bound, ``RootGap.denominator, ``RootGap.denominator_pos] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
