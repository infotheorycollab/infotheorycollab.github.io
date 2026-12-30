import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.GapSearch
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open InfoTheory.PaperProofs.StrictLinearIipUndecidability
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
open Render
namespace UpperCut

open RootGap

theorem mag_add_mul (c k b : Coeff) :
    magnitude (c.add (times k b)) ≤ magnitude c + magnitude k * magnitude b := by
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_add,Nat.cast_mul,magnitude_eq,magnitude_eq,magnitude_eq,magnitude_eq,
    SignedCode.value_add,val_times,Int.cast_add,Int.cast_mul,← abs_mul]
  exact abs_add_le _ _

theorem linear_sum (c k : Coeff) (P : Poly) :
    (sums (linear k c P)).1 ≤ magnitude c + (magnitude k + 1) * (sums P).1 := by
  induction P generalizing c with
  | nil =>
    change magnitude (c.add (times k (0,0))) + 0 ≤ magnitude c + (magnitude k + 1) * 0
    simpa [show magnitude (0,0) = 0 from rfl] using mag_add_mul c k (0,0)
  | cons b P ih =>
    change magnitude (c.add (times k b)) + (sums (linear k b P)).1 ≤
      magnitude c + (magnitude k + 1) * (magnitude b + (sums P).1)
    exact (add_le_add (mag_add_mul c k b) (ih b)).trans (le_of_eq (by ring))

theorem shift_sum (k : Coeff) (P : Poly) (H : ℕ) (hh : ∀ c ∈ P, magnitude c ≤ H) :
    (sums (shift k P)).1 ≤ H * (magnitude k + 2) ^ P.length := by
  induction P with
  | nil => exact Nat.zero_le _
  | cons c P ih =>
    have ht := ih fun a ha => hh a (List.mem_cons_of_mem _ ha)
    have hu : H ≤ H * (magnitude k + 2) ^ P.length :=
      Nat.le_mul_of_pos_right H (by positivity)
    rw [List.length_cons,pow_succ]
    exact (linear_sum c k (shift k P)).trans
      ((add_le_add ((hh c List.mem_cons_self).trans hu)
        (Nat.mul_le_mul_left (magnitude k+1) ht)).trans (le_of_eq (by ring)))

theorem tail_sum (P : Poly) : (sums P).2 ≤ (sums P).1 := by
  induction P with
  | nil => exact le_rfl
  | cons c P ih =>
    change (if c.1 = c.2 then (sums P).2 else (sums P).1) ≤ magnitude c + (sums P).1
    split <;> omega

end UpperCut

open Lean in
run_cmd do
  for n in #[``UpperCut.mag_add_mul, ``UpperCut.linear_sum, ``UpperCut.shift_sum, ``UpperCut.tail_sum] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
