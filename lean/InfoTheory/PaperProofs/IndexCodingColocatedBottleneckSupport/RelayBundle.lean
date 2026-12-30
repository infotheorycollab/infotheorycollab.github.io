import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.RelayRule
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.LiftedPath
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Projection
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

abbrev count := Fragment.size (length w)
abbrev expanded := Fragment.graph (length w) (rules n)
abbrev bunch := many (length w)
abbrev unit := one (length w)
abbrev saved (T : Finset (Wire n)) := bunch w (T.image kept)

def point (x : Fin (nodes w)) : Fin (count w) :=
  idx (length w) ⟨kept (owner (width w) x),((idx (width w)).symm x).2⟩

theorem pointImage (T : Finset (Wire n)) :
    (bundle w T).image (point w) = saved w T := by
  ext y
  rw [mem_image,mem_many,mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,(mem_many _).mp hx,by simp [point,owner]⟩
  rintro ⟨i,hi,e⟩
  obtain ⟨⟨j,k⟩,rfl⟩ := (idx (length w)).surjective y
  simp only [owner,Equiv.symm_apply_apply] at e
  subst j
  refine ⟨idx (width w) ⟨i,k⟩,(mem_many _).mpr ?_,?_⟩
  · simpa only [owner,Equiv.symm_apply_apply] using hi
  exact congrArg (fun z : Σ i, Fin (width w i) => idx (length w) ⟨kept z.1,z.2⟩)
    ((idx (width w)).symm_apply_apply ⟨i,k⟩)

theorem rule (x : Edge n) : Derive (expanded w) (bunch w (adj x)) (unit w x) :=
  dependency _ (rules n) _

theorem select {U : Finset (Edge n)} {x : Edge n} (hx : x ∈ U) :
    Derive (expanded w) (bunch w U) (unit w x) :=
  .subset fun _ hi => (mem_many _).mpr (by rw [(Fragment.mem_one _).mp hi];exact hx)

theorem combine {U : Block (count w)} {V : Finset (Edge n)}
    (h : ∀ x ∈ V, Derive (expanded w) U (unit w x)) :
    Derive (expanded w) U (bunch w V) := by
  induction V using Finset.induction_on with
  | empty => simpa [bunch,many] using (Derive.subset (G:=expanded w) (empty_subset U))
  | @insert x V hx ih =>
    simp only [bunch,many,biUnion_insert]
    exact .pair (h x (mem_insert_self _ _)) (ih fun y hy => h _ (mem_insert_of_mem hy))

theorem transfer {U : Block (count w)} (x : Edge n)
    (h : ∀ y ∈ adj x, Derive (expanded w) U (unit w y)) :
    Derive (expanded w) U (unit w x) :=
  .trans (combine w h) (rule w x)

theorem keep {T : Finset (Wire n)} {x : Wire n} (hx : x ∈ T) :
    Derive (expanded w) (saved w T) (unit w (kept x)) :=
  select w (mem_image_of_mem kept hx)

end Relay

open Lean in
run_cmd do
  for n in #[``Relay.point, ``Relay.pointImage, ``Relay.rule, ``Relay.select, ``Relay.combine, ``Relay.transfer, ``Relay.keep] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
