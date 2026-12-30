import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.SharpColocRank
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.SharpIndexRank

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Sharp
open InfoTheory.Bridge
open scoped Classical

/-!
Nonnegative block-length parametrizations. The first two blocks have lengths
o (overlap) and k (the second relay). The fresh unshared tail in V₂ has
length t and the unused large-source tail has length r. These equations also
cover zero-dimensional messages, zero deficit and zero broadcast leakage.
-/

theorem coloc_params (g₁ g₂ g₁₂ gQ d : ℕ) :
    (g₂ ≤ g₁₂ ∧ 5*d+(g₁₂-g₂) ≤ g₁ ∧ g₁ ≤ g₁₂+3*d ∧ g₁₂+5*d ≤ gQ) ↔
    ∃ o k t r : ℕ, g₁=o+k+5*d ∧ g₂=o+2*d+t ∧ g₁₂=o+k+2*d+t ∧ gQ=o+k+7*d+t+r := by
  constructor
  · rintro ⟨_,_,_,_⟩
    refine ⟨g₁-5*d-(g₁₂-g₂),g₁₂-g₂,g₁₂+3*d-g₁,gQ-(g₁₂+5*d),?_⟩
    omega
  rintro ⟨o,k,t,r,_,_,_,_⟩
  omega

theorem index_params (g₁ g₂ g₁₂ gQ d e : ℕ) :
    (g₂ ≤ g₁₂ ∧ 2*d+2*e+(g₁₂-g₂) ≤ g₁ ∧ g₁ ≤ g₁₂+2*d+e ∧
      max (g₁+d+e) (g₁₂+3*d+2*e) ≤ gQ) ↔
    ∃ o k t r : ℕ, g₁=o+k+2*(d+e) ∧ g₂=o+e+t ∧
      g₁₂=o+k+e+t ∧ gQ=o+k+3*(d+e)+t+r := by
  constructor
  · rintro ⟨_,_,_,_⟩
    refine ⟨g₁-2*d-2*e-(g₁₂-g₂),g₁₂-g₂,g₁₂+2*d+e-g₁,gQ-(g₁₂+3*d+2*e),?_⟩
    omega
  rintro ⟨o,k,t,r,_,_,_,_⟩
  omega

theorem coloc_step (o k d t r : ℕ) :
    (H (pair (Coloc.v1 : Coloc.Space o k d t r → _) Coloc.v2) - ((o:ℝ)+k+2*d+t)) -
      (H (Coloc.v1 : Coloc.Space o k d t r → _) - ((o:ℝ)+k+5*d)) = 5*d := by
  rw [Coloc.sharp,(Coloc.v_caps o k d t r).1]
  ring

theorem index_step (o k d e t r : ℕ) :
    (Index.HC (pair (Index.v1 : Index.Space o k d e t r → _) Index.v2) - ((o:ℝ)+k+e+t)) -
      (Index.HC (Index.v1 : Index.Space o k d e t r → _) - ((o:ℝ)+k+2*(d+e))) =
      2*d+2*e := by
  rw [Index.sharp,Index.v1_cap]
  ring

open Lean in
run_cmd do
  for n in #[``coloc_params, ``index_params, ``coloc_step, ``index_step] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Sharp
end
