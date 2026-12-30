import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Operational
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Finset Bridge
namespace Operational
variable {X Z Y : Type} [Fintype X] [Fintype Z] {k n r : ℕ}

def index (k n r : ℕ) : (Fin k × Fin n) ⊕ Fin r ≃ Fin (k*n+r) :=
  (finProdFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv

def unpack (X : Type) (k n r : ℕ) :
    Word X (k*n+r) ≃ Word (Word X n) k × Word X r :=
  (((index k n r).symm.arrowCongr (Equiv.refl X)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)).trans
    ((Equiv.curry _ _ _).prodCongr (Equiv.refl _))

theorem prod_pack (f : Fin (k*n+r) → ℝ) :
    ∏ i, f i = (∏ i : Fin k, ∏ j : Fin n, f (index k n r (.inl (i,j)))) *
      ∏ j : Fin r, f (index k n r (.inr j)) := by
  rw [← (index k n r).prod_comp f,Fintype.prod_sum_type,Fintype.prod_prod_type]

theorem sum_pack (f : Fin (k*n+r) → ℝ) :
    ∑ i, f i = (∑ i : Fin k, ∑ j : Fin n, f (index k n r (.inl (i,j)))) +
      ∑ j : Fin r, f (index k n r (.inr j)) := by
  rw [← (index k n r).sum_comp f,Fintype.sum_sum_type,Fintype.sum_prod_type]

theorem iid_pack (p : ProbDist X) (x : Word X (k*n+r)) :
    (iidDist p (k*n+r)).pmf x = (iidDist (iidDist p n) k).pmf ((unpack X k n r x).1) *
      (iidDist p r).pmf ((unpack X k n r x).2) :=
  prod_pack (k := k) (n := n) (r := r) (fun i => p.pmf (x i))

theorem channel_pack (W : X → ProbDist Z) (x : Word X (k*n+r)) (z : Word Z (k*n+r)) :
    (Block.channel (k*n+r) W x).pmf z =
      (Block.channel k (Block.channel n W) (unpack X k n r x).1).pmf (unpack Z k n r z).1 *
      (Block.channel r W (unpack X k n r x).2).pmf (unpack Z k n r z).2 :=
  prod_pack (k := k) (n := n) (r := r) (fun i => (W (x i)).pmf (z i))

theorem total_pack (d : X → Y → ℝ) (x : Word X (k*n+r)) (y : Word Y (k*n+r)) :
    Block.total (k*n+r) d x y =
      Block.total k (Block.total n d) (unpack X k n r x).1 (unpack Y k n r y).1 +
      Block.total r d (unpack X k n r x).2 (unpack Y k n r y).2 :=
  sum_pack (k := k) (n := n) (r := r) (fun i => d (x i) (y i))

end Operational

open Lean in
run_cmd do
  for n in #[``Operational.prod_pack, ``Operational.sum_pack, ``Operational.iid_pack, ``Operational.channel_pack, ``Operational.total_pack] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
