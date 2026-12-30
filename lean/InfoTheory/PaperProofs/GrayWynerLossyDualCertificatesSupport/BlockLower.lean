import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Marginals
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Finset
namespace Raw
variable {X Z Y : Type} [Fintype X] [Fintype Z]
    (W : X → ProbDist Z) (d : X → Y → ℝ) {n : ℕ}

variable [Fintype Y] [Nonempty Y] {I : Type} [Fintype I]

theorem block_lower {μ : ℝ} (hμ : 0 ≤ μ)
    {b : Fin n → X → ℝ} (hb : ∀ i, b i ∈ simplex X)
    (p : I → Vec X n → ℝ) (hp : ∀ l v, 0 ≤ p l v)
    (hm : ∀ i a, ∑ l, marginal (p l) i a = b i a)
    (g : I → Vec Z n → Vec Y n) :
    ∑ i, lowerConvexEnvelope ((Layer.ofChannel W d).G 1 μ) (b i) ≤
    ∑ l, cost (Block.channel n W) (Block.total n d) μ (p l) (g l) := by
  induction n generalizing I with
  | zero => simp [nil_cost]
  | succ n ih =>
    have left := raw_lower W d hμ (hb 0)
      (fun u : I × Vec Z n => headLaw W (p u.1) u.2)
      (fun u a => sum_nonneg fun y _ => mul_nonneg (hp _ _) ((Block.channel n W y).nonneg _))
      (fun a => by simp only [Fintype.sum_prod_type,marginal_head,hm])
      (fun u z => g u.1 (Fin.cons z u.2) 0)
    have right := ih (b := fun i => b i.succ) (fun i => hb i.succ)
      (fun u : I × X × Z => tailLaw W (p u.1) u.2.1 u.2.2)
      (fun u y => mul_nonneg (hp _ _) ((W u.2.1).nonneg _))
      (fun i a => by simp only [Fintype.sum_prod_type,marginal_tail,hm])
      (fun u t => Fin.tail (g u.1 (Fin.cons u.2.2 t)))
    rw [Fin.sum_univ_succ]
    simp only [chain_cost,sum_add_distrib]
    simpa only [Fintype.sum_prod_type] using add_le_add left right

end Raw
open Lean in
run_cmd do
  for n in #[``Raw.block_lower] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
