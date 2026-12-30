import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Diffuse
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Endpoint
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

theorem spectrum_bdd (q : Weight) : BddAbove (spectrum G q) := by
  refine ⟨2,?_⟩
  rintro r ⟨P,hp,rfl⟩
  rcases (minus_nonneg hp.1).eq_or_lt with h|h
  · simp [rho,← h]
  exact (div_le_iff₀ h).mpr (plus_twice hp.1)

theorem envelope_lower (D : Diffuse) {f : ℤ →+ G} (hf : Function.Injective f)
    (q : Weight) (hq : 0 < q.val) (hq' : q.val < 1) :
    1/(1-q.val*K ℤ) ≤ sSup (spectrum G q) := by
  apply lower_of_diffuse D hf q hq hq'
  exact fun _ hx => le_csSup (spectrum_bdd q) hx

theorem envelope_exact (D : Diffuse) {f : ℤ →+ G} (hf : Function.Injective f)
    (he : cmax G = cmax ℤ) (hc : 1053568631/1000000000 ≤ cmax ℤ)
    (q : Weight) (hq : 0 < q.val) (hk : q.val ≤ 87/1000) :
    sSup (spectrum G q) = 1/(1-q.val*K ℤ) ∧
    ∀ P : GroupPMF G, AtMass q P → rho P < 1/(1-q.val*K ℤ) := by
  have h₁ : q.val < 1 := by linarith
  have h₂ : ∀ P : GroupPMF G, AtMass q P → rho P < 1/(1-q.val*K ℤ) := by
    intro P hp
    have h := strict_endpoint q hq hk (he.symm ▸ hc : 1053568631/1000000000 ≤ cmax G) hp
    rw [K, he] at h
    exact h
  refine ⟨le_antisymm ?_ (envelope_lower D hf q hq h₁),h₂⟩
  have hn : (spectrum G q).Nonempty := by
    by_contra h
    have hu : 1/(1-q.val*K ℤ)-1 ∈ upperBounds (spectrum G q) :=
      fun x hx => False.elim (h ⟨x,hx⟩)
    linarith [lower_of_diffuse D hf q hq h₁ hu]
  apply csSup_le hn
  rintro x ⟨P,hp,rfl⟩
  exact (h₂ P hp).le

open Lean in
run_cmd do
  for n in #[``spectrum_bdd, ``envelope_lower, ``envelope_exact] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
