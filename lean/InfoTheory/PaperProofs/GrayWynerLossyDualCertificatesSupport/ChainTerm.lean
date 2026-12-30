import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.SymbolCost
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Finset
namespace Raw
variable {X Z Y : Type} [Fintype X] [Fintype Z]
    (W : X → ProbDist Z) (d : X → Y → ℝ) {n : ℕ}

theorem split_sum (u f : X → ℝ) (μ c : ℝ) :
    ∑ y, (-negPLogP (u y) + μ*u y*(c+f y)) =
    (-negPLogP (∑ y, u y) + μ*(∑ y, u y)*c) +
    (negPLogP (∑ y, u y) + ∑ y, (-negPLogP (u y) + μ*u y*f y)) := by
  simp only [mul_add,sum_add_distrib,mul_sum,sum_mul]
  ring

theorem total_cons (x : X) (y : Vec X n) (a : Vec Y (n+1)) :
    Block.total (n+1) d (Fin.cons x y) a = d x (a 0) + Block.total n d y (Fin.tail a) := by
  simp [Block.total,Fin.sum_univ_succ,Fin.tail]

theorem chain_term (μ : ℝ) (q : Vec X (n+1) → ℝ) (z : Z) (t : Vec Z n)
    (a : Vec Y (n+1)) :
    term (Block.channel (n+1) W) (Block.total (n+1) d) μ q (Fin.cons z t) a =
    term W d μ (headLaw W q t) z (a 0) +
    ∑ x, term (Block.channel n W) (Block.total n d) μ (tailLaw W q x z) t (Fin.tail a) := by
  have h (x : X) (y : Vec X n) :
      q (Fin.cons x y) * (Block.channel (n+1) W (Fin.cons x y)).pmf (Fin.cons z t) =
      tailLaw W q x z y * (Block.channel n W y).pmf t := by
    rw [channel_cons,tailLaw,mul_assoc]
  unfold term
  rw [sum_cons,sum_cons (fun v : Vec X (n+1) =>
    -negPLogP (q v * (Block.channel (n+1) W v).pmf (Fin.cons z t)) +
      μ*(q v * (Block.channel (n+1) W v).pmf (Fin.cons z t))*Block.total (n+1) d v a)]
  simp only [h,head_sum,total_cons]
  rw [add_assoc,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro x _
  exact split_sum (fun y => tailLaw W q x z y * (Block.channel n W y).pmf t)
    (fun y => Block.total n d y (Fin.tail a)) μ (d x (a 0))

end Raw
open Lean in
run_cmd do
  for n in #[``Raw.split_sum, ``Raw.total_cons, ``Raw.chain_term] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
