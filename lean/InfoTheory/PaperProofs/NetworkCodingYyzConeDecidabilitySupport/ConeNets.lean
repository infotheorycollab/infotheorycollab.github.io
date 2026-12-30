import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ScreenCapacity
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset CertRec
open scoped Classical
namespace Screening
variable {α : Type} [Primcodable α] (g : Graph)

open Metric StrictLinearIipUndecidability

abbrev Request := Graph × ℕ × ℕ × ℕ

def slice (g : Graph) (B : ℝ) :=
  {x | x ∈ operational g ∧ x univ ≤ B}

def cloud (out : Request → List Point) (x : Request) :=
  point (width x.1) '' {p | p ∈ out x}

/-- The extra zero-budget query always has the singleton answer {0}. -/
def HCL := ∃ out : Request → List Point, Computable out ∧
  ∀ g, Cert.Nonlocal (net g) → ∀ p q k : ℕ,
    (cloud out (g,p,q,k)).Nonempty ∧
    hausdorffDist (slice g ((p:ℝ)/(q+1:ℝ))) (cloud out (g,p,q,k)) ≤ 1/(k+1:ℝ)

theorem fixed_nets (h : HCL) : FixedNets := by
  obtain ⟨out,ho,hs⟩ := h
  let f (x : Graph × ℕ) : Request := (x.1,(D x.1).sizeBound,0,x.2+1)
  have hf : Primrec f := Primrec.fst.pair ((prim_size.comp Primrec.fst).pair
    ((Primrec.const 0).pair (Primrec.succ.comp Primrec.snd)))
  refine ⟨_,ho.comp hf.to_comp,fun g hd k => ?_⟩
  obtain ⟨hn,he⟩ := hs g hd (D g).sizeBound 0 (k+1)
  simp only [Nat.cast_zero,zero_add,div_one] at he
  exact ⟨hn,he.trans_lt (one_div_lt_one_div_of_lt (by positivity) (by simp))⟩

theorem hcl_capacity (hy : Published) (h : HCL) : Algorithm.Weak capacity :=
  capacity_of_fixed hy (fixed_nets h)

end Screening

open Lean in
run_cmd do
  for n in #[``Screening.fixed_nets, ``Screening.hcl_capacity] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
