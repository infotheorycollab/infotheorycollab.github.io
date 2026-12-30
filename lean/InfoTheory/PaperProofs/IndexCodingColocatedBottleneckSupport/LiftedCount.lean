import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.LiftedJoint
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Gadget
namespace Lifted
variable {n : ℕ} [NeZero n]

open Fragment Chain
variable (w : Label n → ℕ)


abbrev Values (M : ℕ) (A : Part n) := Fin (w (src A)) → Fin M
abbrev Messages (M : ℕ) :=
  ((A : Part n) → Values w M A) × ((A : Part n) → Fin (steps A) → Values w M A)

theorem ordSize : (originals w).card = ∑ A, w (src A) := by
  have hs : (↑(univ : Finset (Part n)) : Set _).PairwiseDisjoint (S w) := by
    intro i _ j _ hij
    apply Fragment.sep
    simpa [old,src] using hij
  rw [originals,card_biUnion hs]
  simp only [S,block,one_size,old,width]

theorem auxSize : (auxiliary w).card = ∑ A, steps A * w (src A) := by
  have hs : (↑(univ : Finset (Part n)) : Set _).PairwiseDisjoint
      (fun A => univ.biUnion (R w A)) := by
    intro A _ B _ hne
    change Disjoint (univ.biUnion (R w A)) (univ.biUnion (R w B))
    rw [disjoint_biUnion_left]
    intro i _
    rw [disjoint_biUnion_right]
    intro j _
    exact Fragment.sep (width w) (i:=fresh A i) (j:=fresh B j)
      (fun he => hne (congrArg Sigma.fst (Sum.inl.inj (Sum.inr.inj he))))
  rw [auxiliary,card_biUnion hs]
  apply sum_congr rfl
  intro A _
  rw [card_biUnion (stage_disjoint w A)]
  simp [R,block,one_size,fresh,width]

theorem sourceSize : (sources w).card =
    (∑ A, w (src A)) + (∑ A, steps A * w (src A)) := by
  have h : Disjoint (originals w) (auxiliary w) := by
    rw [auxiliary,disjoint_biUnion_right]
    exact fun A _ => independent_sources w A
  rw [sources,card_union_of_disjoint h,ordSize,auxSize]

theorem messageSize (M : ℕ) : Fintype.card (Messages w M) = M ^ (sources w).card := by
  rw [sourceSize,pow_add]
  simp only [Messages,Values,Fintype.card_prod,Fintype.card_pi,
    Fintype.card_fin,← pow_mul,← Finset.prod_pow_eq_pow_sum,prod_const,card_univ]
  simp only [mul_comm]

end Lifted

open Lean in
run_cmd do
  for n in #[``Lifted.ordSize, ``Lifted.auxSize, ``Lifted.sourceSize, ``Lifted.messageSize] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
