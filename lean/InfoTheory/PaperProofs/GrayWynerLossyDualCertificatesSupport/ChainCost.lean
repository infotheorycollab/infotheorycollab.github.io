import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.ChainTerm
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Finset
namespace Raw
variable {X Z Y : Type} [Fintype X] [Fintype Z]
    (W : X → ProbDist Z) (d : X → Y → ℝ) {n : ℕ}

theorem chain_cost (μ : ℝ) (q : Vec X (n+1) → ℝ) (g : Vec Z (n+1) → Vec Y (n+1)) :
    cost (Block.channel (n+1) W) (Block.total (n+1) d) μ q g =
    (∑ t : Vec Z n, cost W d μ (headLaw W q t) (fun z => g (Fin.cons z t) 0)) +
    ∑ x, ∑ z, cost (Block.channel n W) (Block.total n d) μ (tailLaw W q x z)
      (fun t => Fin.tail (g (Fin.cons z t))) := by
  simp only [terms]
  rw [sum_cons]
  simp only [chain_term,sum_add_distrib]
  congr 1
  · exact sum_comm
  · rw [sum_comm (f := fun x z => ∑ t : Vec Z n,
      term (Block.channel n W) (Block.total n d) μ (tailLaw W q x z) t
        (Fin.tail (g (Fin.cons z t))))]
    exact sum_congr rfl fun _ _ => sum_comm

theorem head_total (q : Vec X (n+1) → ℝ) (a : X) :
    ∑ t, headLaw W q t a = ∑ y : Vec X n, q (Fin.cons a y) := by
  unfold headLaw
  rw [sum_comm]
  simp only [← mul_sum,ProbDist.sum_one,mul_one]

theorem tail_total (q : Vec X (n+1) → ℝ) (x : X) (y : Vec X n) :
    ∑ z, tailLaw W q x z y = q (Fin.cons x y) := by
  simp only [tailLaw,← mul_sum,ProbDist.sum_one,mul_one]

theorem nil_cost (μ : ℝ) (q : Vec X 0 → ℝ) (g : Vec Z 0 → Vec Y 0) :
    cost (Block.channel 0 W) (Block.total 0 d) μ q g = 0 := by
  simp [terms,term,Block.total,Fintype.sum_unique]

end Raw
open Lean in
run_cmd do
  for n in #[``Raw.chain_cost, ``Raw.head_total, ``Raw.tail_total, ``Raw.nil_cost] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
