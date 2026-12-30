import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.DagLabels
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset InfoTheory.Problems.NetworkCodingCapacityDecidability
open scoped Classical
namespace Scaling
variable {V K : ℕ} {N : MultiSourceDAG V K}

/-- Unequal independent uniform message sizes. Edge alphabets are padded to
the largest support size, with one dummy value on every inactive pair.
A finite alphabet may be identified with a cyclic group by any bijection.
Addition is used only for sampling subsets and never for local encoding. -/
structure Code (N : MultiSourceDAG V K) where
  A : Fin K → Type
  fin : ∀ i, Fintype (A i)
  add : ∀ i, AddGroup (A i)
  b : ℕ
  pos : 0 < b
  send : (∀ i, A i) → Fin V → Fin V → Fin b
  dead : ∀ x u v, ¬ (u.val < v.val ∧ N.adj u v = true) → (send x u v).val = 0
  causal : ∀ x y u, (∀ w, send x w u = send y w u) →
    (∀ i, N.src i = u → x i = y i) → ∀ v, send x u v = send y u v
  read : ∀ (v : Fin V) (i : Fin K), (Fin V → Fin b) → (∀ j, A j) → A i
  locality : ∀ v i a x y, (∀ j, N.src j = v → x j = y j) → read v i a x = read v i a y

attribute [instance] Code.fin Code.add
namespace Code
variable (C : Code N)

abbrev Inputs := ∀ i, C.A i

def error (x : C.Inputs) : Prop :=
  ∃ v i, N.dem v i = true ∧ C.read v i (fun w => C.send x w v) x ≠ x i

def loss (x : C.Inputs) : ℝ := if C.error x then 1 else 0

def probability := (∑ x, C.loss x) / Fintype.card C.Inputs

lemma loss_nonneg (x : C.Inputs) : 0 ≤ C.loss x := by unfold loss; split <;> norm_num

lemma prob_mul : Fintype.card C.Inputs * C.probability = ∑ x, C.loss x := by
  have h : (Fintype.card C.Inputs : ℝ) ≠ 0 := by positivity
  exact mul_div_cancel₀ _ h

lemma prob_nonneg : 0 ≤ C.probability :=
  div_nonneg (sum_nonneg fun x _ => C.loss_nonneg x) (by positivity)

end Code
end Scaling

open Lean in
run_cmd do
  for n in #[``Scaling.Code.prob_mul, ``Scaling.Code.prob_nonneg] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
