import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.RationalDense
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.RationalPost

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Kronecker Matrix ComplexOrder ComplexConjugate Classical

open InfoTheory.PaperProofs.SuperactivationQubitChannels.Filter


/-- Postprocessing by strictly positive Pauli noise can hit an interior
rational distribution without crossing the antidegradability boundary. -/
theorem rational_pauli (c : Filter.Chen) (d : Filter.ChoiAD) (p : Fin 4 → ℝ)
    (hp : Weights p) (hna : ¬ (Pauli p hp).AD) :
    ∃ q : Fin 4 → ℚ, (∀ i, 0 < q i) ∧ ∃ hq : Weights (fun i => (q i : ℝ)),
      ¬ (Pauli _ hq).AD ∧ (Pauli _ hq).Q ≤ (Pauli p hp).Q := by
  have hn := (Noise.nonAD_iff c d hp).mp hna
  obtain ⟨m,hm,hv,hf⟩ := Noise.rational_good hp hn
  let u : Noise.Vector := fun i => (m i:ℝ)
  let q := Noise.coeffs m
  have he : (fun i => (q i:ℝ)) = Noise.coeffs u := Noise.coeff_cast m
  have hq : Weights (fun i => (q i : ℝ)) := by
    rw [he]
    exact ⟨fun i => (hm i).le,Noise.coeff_sum u⟩
  have hv' : Weights (Noise.post p u) :=
    ⟨fun i => (hv i).le,Noise.coeff_sum _⟩
  refine ⟨q,?_,hq,?_,?_⟩
  · intro i
    have h : 0 < (q i:ℝ) := by
      change 0 < (fun i => (q i:ℝ)) i
      rw [he]
      exact hm i
    exact_mod_cast h
  · rw [Noise.nonAD_iff c d hq,he]
    exact hf
  · have h := Noise.compose_div hp (Noise.bloch_ne hp hn) u
    exact Dom.capacity (Noise.dom_post hp hv' hq (h.trans he.symm))

open Lean in
run_cmd do
  for n in #[``rational_pauli] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
