import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.LinkIso
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Sandwich
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertIsoZero
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open InfoTheory.Problems.NetworkCodingCapacityDecidability
open CertGadget CertGadget.Enum CertIso
namespace Render

def cost (zero : Bool) (g : CertRec.Graph) :=
  if zero then dagZeroErrorCapacity (CertRec.net g) else dagAsympCapacity (CertRec.net g)

def admissible (g : CertRec.Graph) :=
  Cert.Nonlocal (CertRec.net g) ∧
    ∀ i j, (CertRec.net g).src i = (CertRec.net g).src j

theorem legal (d : Design) : admissible (graph d) :=
  ⟨(iso d).nonlocal_iff.mp (Pipe.nonlocal_demand _ _ _ (Nat.succ_pos _)),
    (iso d).colocated (fun _ _ => rfl)⟩

theorem cost_range (zero : Bool) (g : Digraph) (p q : ℕ) (hq : 0 < q) :
    Pipe.bounds (inst g) p q (cost zero (graph (g,p,q))) := by
  obtain ⟨ha,_,hb⟩ := Pipe.sandwich (inst g) p q (Nat.succ_pos _) hq
  cases zero
  · unfold cost
    rw [if_neg (by decide),← (iso (g,p,q)).capacity]
    exact hb
  unfold cost
  rw [if_pos rfl,← (iso (g,p,q)).zero_capacity]
  exact ha

/-- Every nonempty side-information digraph has a finite list name. -/
theorem covers (n : ℕ) (J : IndexCodingInstance (n+1)) :
    ∃ l : List (ℕ × ℕ), inst (n,l) = J := by
  let r := (univ : Finset (Fin (n+1) × Fin (n+1))).filter (fun z => J.sideInfo z.1 z.2)
  refine ⟨r.toList.map (fun z => (z.1.val,z.2.val)),?_⟩
  have e : (inst (n,r.toList.map (fun z => (z.1.val,z.2.val)))).sideInfo = J.sideInfo := by
    funext i j
    apply propext
    constructor
    · rintro ⟨_,h⟩
      obtain ⟨⟨a,b⟩,ha,he⟩ := List.mem_map.mp h
      have h1 : a = i := Fin.ext (Prod.mk.inj he).1
      have h2 : b = j := Fin.ext (Prod.mk.inj he).2
      subst a b
      exact (mem_filter.mp (mem_toList.mp ha)).2
    intro h
    exact ⟨fun he => J.irrefl i (he.symm ▸ h),List.mem_map.mpr
      ⟨(i,j),mem_toList.mpr (mem_filter.mpr ⟨mem_univ _,h⟩),rfl⟩⟩
  have hext (A B : IndexCodingInstance (n+1)) (h : A.sideInfo = B.sideInfo) : A = B := by
    cases A
    cases B
    cases h
    rfl
  exact hext _ _ e

end Render

open Lean in
run_cmd do
  for n in #[``Render.cost, ``Render.admissible, ``Render.legal, ``Render.cost_range, ``Render.covers] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
