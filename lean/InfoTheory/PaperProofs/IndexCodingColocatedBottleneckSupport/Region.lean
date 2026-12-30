import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Unequal
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupModel
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
open IC Filter Topology
namespace Region
variable {n : ℕ} (G : IndexCodingInstance n) {h : Space (n+1)}

def known (i : Fin n) := univ.filter (G.sideInfo i)

def model : IC n where
  w := fun _ => 1
  pos := fun _ => one_pos
  bc := 1
  hbc := one_pos
  demands := univ.image (fun i => (i,known G i))

def costY (x : Space (n+1)) := x {Fin.last n}

def free : Set (Space (n+1)) := {x |
  InAlmostEntropicCone (n+1) x ∧
  (∀ i : Fin n, before x {i} = 1) ∧
  before x univ = n ∧
  ∀ i, after x (insert i (known G i)) = after x (known G i)}

def fixed : Set (Space (n+1)) := {x | x ∈ free G ∧ x univ = before x univ}
def capped : Set (Space (n+1)) := {x | x ∈ free G ∧ costY x ≤ n}

theorem fixed_sub : fixed G ⊆ capped G := by
  rintro x ⟨hx,he⟩
  have hp := Known.almostEntropic_isPolymatroid hx.1
  exact ⟨hx,(hp.2.1 _ _ (subset_univ _)).trans_eq (he.trans hx.2.2.1)⟩

theorem all_labels : insert (Fin.last n) (lift univ) = univ := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp
  intro j
  simp [lift]

theorem bounded (hh : h ∈ capped G) :
    h ∈ Set.Icc (0 : Space (n+1)) (fun _ => 2*(n:ℝ)) := by
  have hp := Known.almostEntropic_isPolymatroid hh.1.1
  have hk : h (insert (Fin.last n) (lift univ)) ≤ before h univ + costY h := by
    simpa [before,costY] using bounded_union hp (lift univ) {Fin.last n}
  rw [all_labels] at hk
  exact ⟨fun A => hp.1.ge.trans (hp.2.1 _ _ (empty_subset A)),fun A =>
    (hp.2.1 _ _ (subset_univ A)).trans (by linarith [hh.1.2.2.1,hh.2])⟩

end Region

open Lean in
run_cmd do
  for n in #[``Region.known, ``Region.model, ``Region.costY, ``Region.free, ``Region.fixed, ``Region.capped, ``Region.fixed_sub, ``Region.all_labels, ``Region.bounded] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
