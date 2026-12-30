import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Dimension
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Derivative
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

def diagonal (d : ℕ) : ℤ →+ (Fin d → ℤ) where
  toFun x := fun _ => x
  map_zero' := rfl
  map_add' _ _ := rfl

theorem diagonal_injective {d : ℕ} (hd : 1 ≤ d) : Function.Injective (diagonal d) := by
  intro a b h
  exact congrFun h ⟨0,hd⟩

theorem lattice_cmax {d : ℕ} (hd : 1 ≤ d) : cmax (Fin d → ℤ) = cmax ℤ :=
  le_antisymm cmax_le_int (embed_cmax (diagonal_injective hd))

theorem endpoint_embedding {f : ℤ →+ G} (hf : Function.Injective f)
    (hc : 1053568631/1000000000 ≤ cmax ℤ) (q : Weight) (hq : 0 < q.val)
    (hk : q.val ≤ 87/1000) {P : GroupPMF G} (hp : AtMass q P) :
    rho P < 1/(1-q.val*K G) :=
  strict_endpoint q hq hk (hc.trans (embed_cmax hf)) hp

theorem lattice_envelope (D : Diffuse) {d : ℕ} (hd : 1 ≤ d)
    (hc : 1053568631/1000000000 ≤ cmax ℤ) :
    (∀ q : Weight, 0 < q.val → q.val ≤ 87/1000 →
      sSup (spectrum (Fin d → ℤ) q) = 1/(1-q.val*K ℤ) ∧
      ∀ P : GroupPMF (Fin d → ℤ), AtMass q P → rho P < 1/(1-q.val*K ℤ)) ∧
    Tendsto (fun x => (envelope (Fin d → ℤ) x - envelope (Fin d → ℤ) 0)/x)
      (𝓝[>] 0) (𝓝 (K ℤ)) :=
  ⟨envelope_exact D (diagonal_injective hd) (lattice_cmax hd) hc,
    right_derivative D (diagonal_injective hd) (lattice_cmax hd) hc⟩

open Lean in
run_cmd do
  for n in #[``diagonal, ``diagonal_injective, ``lattice_cmax, ``endpoint_embedding, ``lattice_envelope] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
