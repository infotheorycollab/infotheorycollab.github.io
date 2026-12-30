import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.NearOptimal
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Converse
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Lattice
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

open Filter
open scoped Topology

/-- The optimal positive-sign construction suffices for both envelope conclusions. -/
theorem optimal_envelope (T : Typical true)
    (h : Tendsto T.exponent atTop (𝓝 (1+1/cmax ℤ)))
    (hc : 1053568631/1000000000 ≤ cmax ℤ) :
    (∀ {f : ℤ →+ G}, Function.Injective f → ∀ q : Weight, 0 < q.val → q.val < 1 →
      1/(1-q.val*K ℤ) ≤ sSup (spectrum G q)) ∧
    ∀ d : ℕ, 1 ≤ d →
      (∀ q : Weight, 0 < q.val → q.val ≤ 87/1000 →
        sSup (spectrum (Fin d → ℤ) q) = 1/(1-q.val*K ℤ) ∧
        ∀ P : GroupPMF (Fin d → ℤ), AtMass q P → rho P < 1/(1-q.val*K ℤ)) ∧
      Tendsto (fun x => (envelope (Fin d → ℤ) x - envelope (Fin d → ℤ) 0)/x)
        (𝓝[>] 0) (𝓝 (K ℤ)) := by
  obtain ⟨D⟩ := T.diffuse h
  exact ⟨fun hf => envelope_lower D hf,fun _ hd => lattice_envelope D hd hc⟩

open Lean in
run_cmd do
  for n in #[``optimal_envelope] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
