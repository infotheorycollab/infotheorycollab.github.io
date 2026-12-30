import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.RelayProject
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.LiftedCover
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Gadget Lifted
namespace Relay
variable {n : ℕ} [NeZero n]

open Chain Fragment
variable (w : Label n → ℕ)

abbrev liftSet (T : Block (nodes w)) := T.image (point w)

theorem liftBlock (x : Wire n) : liftSet w (block w x) = unit w (kept x) := by
  unfold liftSet
  rw [← Lifted.single, pointImage]
  simp [saved,bunch,many,unit]

theorem point_inj : Function.Injective (point w) := by
  intro x y he
  obtain ⟨⟨i,k⟩,rfl⟩ := (idx (width w)).surjective x
  obtain ⟨⟨j,l⟩,rfl⟩ := (idx (width w)).surjective y
  have eq (z : Σ i, Fin (width w i)) :
      point w (idx (width w) z) = idx (length w) ⟨kept z.1,z.2⟩ :=
    congrArg (fun u : Σ i, Fin (width w i) => idx (length w) ⟨kept u.1,u.2⟩)
      ((idx (width w)).symm_apply_apply z)
  rw [eq,eq] at he
  have h := (idx (length w)).injective he
  have hij : i = j := Sum.inl.inj (congrArg Sigma.fst h)
  subst j
  have heq : k = l := eq_of_heq (Sigma.mk.inj h).2
  rw [heq]

theorem liftEdge (x : Fin (nodes w)) :
    Derive (expanded w) (liftSet w (univ.filter ((Lifted.graph w).sideInfo x))) {point w x} := by
  have he : univ.filter ((Lifted.graph w).sideInfo x) =
      bundle w (see (owner (width w) x)) := by
    ext i
    rw [mem_filter,mem_many]
    exact and_iff_right (mem_univ i)
  unfold liftSet
  rw [he,pointImage]
  refine .trans (transmit w _) (.subset (singleton_subset_iff.mpr ?_))
  simp [unit,point,owner]

theorem liftRule {U V : Block (nodes w)} (h : Derive (Lifted.graph w) U V) :
    Derive (expanded w) (liftSet w U) (liftSet w V) := by
  induction h with
  | subset h => exact .subset (image_mono (point w) h)
  | trans _ _ a b => exact .trans a b
  | pair _ _ a b => simp only [liftSet,image_union]; exact .pair a b
  | @localEdge A B h =>
    induction B using Finset.induction_on with
    | empty => simp only [liftSet,image_empty]; exact .subset (empty_subset _)
    | @insert x B hx ih =>
      unfold liftSet; rw [image_insert,← singleton_union]
      refine .pair (.trans (.subset (image_mono (point w) ?_)) (liftEdge w x))
        (ih (fun _ hi => h _ (mem_insert_of_mem hi)))
      exact fun j hj => h x (mem_insert_self _ _) j (mem_filter.mp hj).2

end Relay

open Lean in
run_cmd do
  for n in #[``Relay.liftBlock, ``Relay.point_inj, ``Relay.liftEdge, ``Relay.liftRule] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
