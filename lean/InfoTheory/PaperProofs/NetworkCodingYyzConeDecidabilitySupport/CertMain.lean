import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertFormula
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertBits
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Cert
open Set Filter Topology InfoTheory.Problems.NetworkCodingCapacityDecidability
open InfoTheory.PaperProofs.NetworkCodingCapacityWellPosed
open scoped Classical
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
variable {V K t M n B : ℕ}

/-- The strict lower cut of the operational capacity is recognized by
running the total Boolean stages at 0, 1, 2, ... and accepting at the
first true result. No a priori cutoff on the stage number is required. -/
theorem recognizes (net : MultiSourceDAG V K) (h : Nonlocal net) (p q : ℕ) (hq : 0 < q) :
    (∃ b, stage (encodeQuery net p q 0) b = true) ↔ (p:ℝ)/q < dagAsympCapacity net :=
  (stage_iff net p q).trans (lower net h p q hq).symm

theorem part_two (net : MultiSourceDAG V K) (h : Nonlocal net) :
    dagAsympCapacity net = sSup (certificates net h) ∧
    ∀ p q : ℕ, 0 < q → ((∃ b, stage (encodeQuery net p q 0) b = true) ↔
      (p:ℝ)/q < dagAsympCapacity net) :=
  ⟨formula net h,recognizes net h⟩

open Lean in
run_cmd do
  for n in #[``recognizes, ``part_two] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Cert
end
