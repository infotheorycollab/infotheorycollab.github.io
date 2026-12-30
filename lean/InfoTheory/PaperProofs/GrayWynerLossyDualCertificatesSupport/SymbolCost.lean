import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.RawCost
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Finset
namespace Raw
variable {X Z Y : Type} [Fintype X] [Fintype Z]
    (W : X → ProbDist Z) (d : X → Y → ℝ)

def term (μ : ℝ) (q : X → ℝ) (z : Z) (a : Y) :=
  negPLogP (∑ x, q x * (W x).pmf z) +
    ∑ x, (-negPLogP (q x * (W x).pmf z) + μ * (q x * (W x).pmf z) * d x a)

theorem terms (μ : ℝ) (q : X → ℝ) (g : Z → Y) :
    cost W d μ q g = ∑ z, term W d μ q z (g z) := by
  unfold cost Posterior.entropy Posterior.risk Posterior.loss term
  rw [Fintype.sum_prod_type_right]
  simp only [sum_add_distrib,sum_neg_distrib,mul_sum,mul_assoc]
  ring

variable {n : ℕ}
abbrev Vec (X : Type) (n : ℕ) := Fin n → X

theorem sum_cons (f : Vec X (n+1) → ℝ) :
    ∑ v, f v = ∑ x, ∑ y : Vec X n, f (Fin.cons x y) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => X)).sum_comp f,Fintype.sum_prod_type]
  rfl

def headLaw (q : Vec X (n+1) → ℝ) (t : Vec Z n) (x : X) :=
  ∑ y : Vec X n, q (Fin.cons x y) * (Block.channel n W y).pmf t

def tailLaw (q : Vec X (n+1) → ℝ) (x : X) (z : Z) (y : Vec X n) :=
  q (Fin.cons x y) * (W x).pmf z

theorem channel_cons (x : X) (y : Vec X n) (z : Z) (t : Vec Z n) :
    (Block.channel (n+1) W (Fin.cons x y)).pmf (Fin.cons z t) =
      (W x).pmf z * (Block.channel n W y).pmf t := by
  simp [Block.channel,Bridge.piProdDist,Fin.prod_univ_succ]

theorem head_sum (q : Vec X (n+1) → ℝ) (t : Vec Z n) (x : X) (z : Z) :
    headLaw W q t x * (W x).pmf z =
      ∑ y : Vec X n, tailLaw W q x z y * (Block.channel n W y).pmf t := by
  unfold headLaw tailLaw
  rw [sum_mul]
  exact sum_congr rfl fun y _ => by ring

end Raw

open Lean in
run_cmd do
  for n in #[``Raw.terms, ``Raw.sum_cons, ``Raw.channel_cons, ``Raw.head_sum] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
