import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.ChainCost
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Finset
namespace Raw
variable {X Z Y : Type} [Fintype X] [Fintype Z]
    (W : X → ProbDist Z) (d : X → Y → ℝ) {n : ℕ}

open scoped Classical

def marginal (q : Vec X n → ℝ) (i : Fin n) (a : X) :=
  ∑ v, q v * if v i = a then (1 : ℝ) else 0

theorem marginal_mem {q : Vec X n → ℝ} (hq : q ∈ simplex _) (i : Fin n) :
    marginal q i ∈ simplex X := by
  refine ⟨fun a => sum_nonneg fun v _ => mul_nonneg (hq.1 v) (by split <;> norm_num),?_⟩
  unfold marginal
  rw [sum_comm]
  simpa [← mul_sum] using (show ∑ v, q v = 1 from hq.2)

theorem marginal_tensor {r : Fin n → X → ℝ} (hr : ∀ i, r i ∈ simplex X) :
    marginal (Product.tensor r) = r := by
  funext i a
  simpa [marginal] using (Product.expect hr i (fun b => if b = a then 1 else 0))

theorem marginal_head (q : Vec X (n+1) → ℝ) (a : X) :
    ∑ t, headLaw W q t a = marginal q 0 a := by
  rw [head_total,marginal,sum_cons]
  simp [← sum_mul]

theorem marginal_tail (q : Vec X (n+1) → ℝ) (i : Fin n) (a : X) :
    ∑ x, ∑ z, marginal (tailLaw W q x z) i a = marginal q i.succ a := by
  unfold marginal
  rw [sum_cons (fun v : Vec X (n+1) => q v * if v i.succ = a then (1:ℝ) else 0)]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  simp only [← sum_mul,tail_total,Fin.cons_succ]

theorem marginal_split {q : Vec X n → ℝ} (s : Split q) (i : Fin n) (a : X) :
    ∑ l, marginal (fun v => s.w l*s.r l v) i a = marginal q i a := by
  unfold marginal
  rw [sum_comm]
  simp only [← sum_mul,Split.coordinate]

end Raw
open Lean in
run_cmd do
  for n in #[``Raw.marginal_mem, ``Raw.marginal_tensor, ``Raw.marginal_head, ``Raw.marginal_tail, ``Raw.marginal_split] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
