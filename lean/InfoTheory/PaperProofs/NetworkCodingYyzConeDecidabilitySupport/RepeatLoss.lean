import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Alphabet
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Subalphabet
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset InfoTheory.Problems.NetworkCodingCapacityDecidability
open scoped Classical
namespace Scaling
variable {V K : ℕ} {N : MultiSourceDAG V K}

/-- A homomorphic projection with a section preserves uniform averages.
Double-count translates by lifts of every possible output. -/
lemma mean_projection {X Y : Type} [AddGroup X] [AddGroup Y] [Fintype X] [Fintype Y]
    (p : X → Y) (s : Y → X) (hs : ∀ x y, p (x + s y) = p x + y) (f : Y → ℝ) :
    ∑ x, f (p x) = Fintype.card X * ((∑ y, f y) / Fintype.card Y) := by
  rw [← mul_div_assoc,eq_div_iff (by positivity : (Fintype.card Y : ℝ) ≠ 0)]
  calc
    _ = ∑ _y : Y, ∑ x, f (p x) := by rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
    _ = ∑ y : Y, ∑ x, f (p (x + s y)) := by
      apply sum_congr rfl
      intro y _
      exact (Equiv.sum_comp (Equiv.addRight (s y)) (fun x => f (p x))).symm
    _ = _ := by
      rw [sum_comm]
      have he (x : X) : ∑ y, f (p (x+s y)) = ∑ y, f y := by
        simp_rw [hs]
        exact Equiv.sum_comp (Equiv.addLeft (p x)) f
      simp_rw [he]
      rw [sum_const,card_univ,nsmul_eq_mul]

namespace Code
variable (C : Code N) (k : ℕ)
abbrev Batch := ∀ i, Fin k → C.A i

def batchLoss (x : C.Batch k) : ℝ :=
  ∑ j : Fin k, C.loss (fun i => x i j)

theorem batch_bound :
    ∑ x, C.batchLoss k x = Fintype.card (C.Batch k) * (k * C.probability) := by
  unfold batchLoss
  rw [sum_comm]
  have he (j : Fin k) : ∑ x : C.Batch k, C.loss (fun i => x i j) =
      Fintype.card (C.Batch k) * C.probability :=
    mean_projection (X:=C.Batch k) (Y:=C.Inputs) (fun x i => x i j) (fun y i _ => y i) (fun _ _ => rfl) C.loss
  simp_rw [he]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm]

theorem batch_select {M : ℕ} (hm : ∀ i, M ≤ Fintype.card (C.A i) ^ k) :
    ∃ f : ∀ i, Fin M ↪ (Fin k → C.A i),
      ∑ y : Fin K → Fin M, C.batchLoss k (fun i => f i (y i)) ≤
        Fintype.card (Fin K → Fin M) * (k * C.probability) := by
  apply product_restriction _ _ _ (C.batch_bound k).le
  intro i
  simpa using hm i

end Code
end Scaling

open Lean in
run_cmd do
  for n in #[``Scaling.mean_projection, ``Scaling.Code.batch_bound, ``Scaling.Code.batch_select] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
