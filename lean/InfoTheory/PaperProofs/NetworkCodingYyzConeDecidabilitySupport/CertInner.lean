import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ConeNets
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Screening
open CertRec Finset StrictLinearIipUndecidability
open Real Filter Topology
open scoped Classical
variable {n k : ℕ} {D : System n} {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

/-- An effective sequence of finite clouds, pointwise sound and jointly dense
to the prescribed tolerance. No rate of coverage is imposed. -/
def Inner := ∃ out : Request × ℕ → List Point, Computable out ∧
  ∀ g, Cert.Nonlocal (net g) → ∀ p q k : ℕ,
    let A := slice g ((p:ℝ)/(q+1:ℝ))
    let F := fun n => cloud (fun x => out (x,n)) (g,p,q,k)
    (∀ n, ∀ y ∈ F n, ∃ x ∈ A, dist x y ≤ 1/(k+1:ℝ)) ∧
    (∀ x ∈ A, ∃ n, ∃ y ∈ F n, dist x y ≤ 1/(k+1:ℝ))

open Lean in
run_cmd do
  for n in #[``Inner] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Screening
end
