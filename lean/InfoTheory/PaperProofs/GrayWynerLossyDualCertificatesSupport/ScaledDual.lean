import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Regularization
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.SinglePoint
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Multipliers
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.ProductPrice
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Filter Bridge
namespace Operational
variable {X Z T Y U : Type} [Fintype X] [Fintype Z] [Fintype T]
    [Fintype Y] [Fintype U] [Nonempty Y] [Nonempty U]
    (p : ProbDist X) (W : X → ProbDist Z) (V : X → ProbDist T)
    (d : X → Y → ℝ) (e : X → U → ℝ)

def single (D F a b w : ℝ) :=
  Broadcast.V (Layer.ofChannel W d) (Layer.ofChannel V e) p.pmf D F a b w

def many (D F : ℝ) (n : ℕ) (a b w : ℝ) :=
  Broadcast.V (Block.layer n W d) (Block.layer n V e) (iidDist p n).pmf (n*D) (n*F) a b w

theorem sublinear (D F : ℝ) (n : ℕ) (a b w : ℝ) :
    many p W V d e D F n a b w ≤ n * single p W V d e D F a b w := by
  unfold many single Broadcast.V
  linarith only [Product.iid_dual (Broadcast.unitPrice a b) W V d e p n w]

variable [Nonempty X] {D F : ℝ} (hi : interiorPair p W V d e D F)
    (hd : ∀ x y, 0 ≤ d x y) (he : ∀ x y, 0 ≤ e x y)
include hd he hi

theorem block_bound (n : ℕ) {a b w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : w ∈ Icc (0:ℝ) 1) :
    many p W V d e D F n a b w ≤ sInf (Block.feasible n p W V d e D F) := by
  have h := all_feasible p W V d e hi n
  rw [Block.rates_eq] at h ⊢
  exact Broadcast.lower _ _ _ ⟨(iidDist p n).nonneg,(iidDist p n).sum_one⟩
    (Block.positive n W d hd) (Block.positive n V e he) h ha hb hw

theorem single_bound {a b w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : w ∈ Icc (0:ℝ) 1) :
    single p W V d e D F a b w ≤ sInf (innerRates p W V d e D F) :=
  Broadcast.lower (Layer.ofChannel W d) (Layer.ofChannel V e) p.pmf ⟨p.nonneg,p.sum_one⟩
    (Posterior.bayes_nonneg W d hd) (Posterior.bayes_nonneg V e he)
    (one_full p W V d e hi) ha hb hw

theorem block_optimum (n : ℕ) (hn : 0 < n) :
    ∃ a b w, 0 ≤ a ∧ 0 ≤ b ∧ w ∈ Icc (0:ℝ) 1 ∧
      many p W V d e D F n a b w = sInf (Block.feasible n p W V d e D F) := by
  obtain ⟨δ,hδ,hD,hF,h₁,h₂⟩ := strict_pair p W V d e hi
  obtain ⟨t,ht⟩ := full_information p W V d e n hD hF h₁ h₂
  rw [Block.rates_eq,mul_sub,mul_sub] at ht
  rw [Block.rates_eq]
  exact Broadcast.multipliers _ _ _ ⟨(iidDist p n).nonneg,(iidDist p n).sum_one⟩
    (Block.positive n W d hd) (Block.positive n V e he)
    (mul_pos (Nat.cast_pos.mpr hn) hδ) ht

end Operational

open Lean in
run_cmd do
  for n in #[``Operational.sublinear, ``Operational.block_bound, ``Operational.single_bound, ``Operational.block_optimum] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
