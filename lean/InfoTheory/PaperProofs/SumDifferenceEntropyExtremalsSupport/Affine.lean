import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Optima
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Optimal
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

def typicalValues (s : Bool) (short : Prop) : Set ℝ :=
  {x | ∃ T : Typical s, T.inside ∧ (short → ShortSequence T.toQuasi) ∧
    liminf T.exponent atTop = x}

def fullValues (s : Bool) (short : Prop) : Set ℝ :=
  {x | ∃ T : Quasi s, (short → ShortSequence T) ∧ liminf T.sizeRate atTop = x}

theorem affine_slice (s : Bool) (short : Prop) :
    IsLeast (typicalValues s short) (1+opposite s) ∧
    IsLeast (fullValues s short) (1+fullExponent s) := by
  obtain ⟨T,hi,hs,ht⟩ := typical_optimum s
  obtain ⟨U,hu,hf⟩ := full_optimum s
  refine ⟨⟨⟨T,hi,fun _ => hs,ht.liminf_eq⟩,?_⟩,
    ⟨⟨U,fun _ => hu,hf.liminf_eq⟩,?_⟩⟩
  · rintro x ⟨S,hS,_,rfl⟩
    exact S.converse hS
  rintro x ⟨S,_,rfl⟩
  exact S.full_converse

theorem sharp_envelope (hc : 1053568631/1000000000 ≤ cmax ℤ) :
    (∀ {f : ℤ →+ G}, Function.Injective f → ∀ q : Weight, 0 < q.val → q.val < 1 →
      1/(1-q.val*K ℤ) ≤ sSup (spectrum G q)) ∧
    ∀ d : ℕ, 1 ≤ d →
      (∀ q : Weight, 0 < q.val → q.val ≤ 87/1000 →
        sSup (spectrum (Fin d → ℤ) q) = 1/(1-q.val*K ℤ) ∧
        ∀ P : GroupPMF (Fin d → ℤ), AtMass q P → rho P < 1/(1-q.val*K ℤ)) ∧
      Tendsto (fun x => (envelope (Fin d → ℤ) x - envelope (Fin d → ℤ) 0)/x)
        (𝓝[>] 0) (𝓝 (K ℤ)) := by
  obtain ⟨T,_,_,h⟩ := typical_optimum true
  exact optimal_envelope T h hc

open Lean in
run_cmd do
  for n in #[``typicalValues, ``fullValues, ``affine_slice, ``sharp_envelope] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
