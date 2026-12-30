import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.XorPublicCrib1
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.XorPublicCrib2
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Known.Operational EntropyChain CondDist DialogueEnt GeneralChannel Dialogue Record Packing Strategy
open scoped Classical

namespace Xor

private theorem tests_eq_of_fields {a b : Tests}
    (h1 : a.crib₁ = b.crib₁) (h2 : a.crib₂ = b.crib₂)
    (h3 : a.own₁ = b.own₁) (h4 : a.own₂ = b.own₂)
    (h5 : a.both = b.both) (h6 : a.outputRoom = b.outputRoom)
    (h7 : a.loss₁ = b.loss₁) (h8 : a.loss₂ = b.loss₂) : a = b := by
  cases a; cases b; simp only [Tests.mk.injEq] at *
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- Main identification for Item 4: for every `k`-use LLLOY law `L` on the binary XOR-AND
ISAC MAC, `L.tests` equals `(publicTestsOfLlloy L).test`. -/
theorem publicTestsOfLlloy_eq {k : ℕ} (L : LlloyLaw general k) :
    (publicTestsOfLlloy L).test = L.tests :=
  tests_eq_of_fields
    (publicTestsOfLlloy_crib₁ L)
    (publicTestsOfLlloy_crib₂ L)
    (publicTestsOfLlloy_own₁ L)
    (publicTestsOfLlloy_own₂ L)
    rfl
    (publicTestsOfLlloy_outputRoom L)
    (publicTestsOfLlloy_loss₁ L)
    (publicTestsOfLlloy_loss₂ L)

/-- Theorem 3(b), inclusion: on the binary XOR-AND ISAC MAC, `L_k ⊆ cl(R_{2k+2})`
for every `k ≥ 1`. -/
theorem llloy_inclusion {k : ℕ} [NeZero k] :
    llloyLevel general k ⊆ closure (C.region (2 * k + 2)) :=
  test_inclusion (llloyTests general)
    (by rintro _ ⟨L, rfl⟩; exact ⟨publicTestsOfLlloy L, (publicTestsOfLlloy_eq L).symm⟩)

/-- Theorem 3(b), quantitative gap: on the binary XOR-AND ISAC MAC, every
zero-distortion tuple `(R₁, R₂, 0, 0) ∈ L_k` satisfies
`R₁ + R₂ ≤ C_* - 9 / (1024 (k + 1)² ln 2) < C_* - 0.012679 / (k + 1)²`. -/
theorem llloy_gap {k : ℕ} [NeZero k] {r s : ℝ} (hx : (r, s, 0, 0) ∈ llloyLevel general k) :
    r + s ≤ starRate - 9 / (1024 * ((k : ℝ) + 1) ^ 2 * log 2) ∧
    starRate - 9 / (1024 * ((k : ℝ) + 1) ^ 2 * log 2) < starRate - 0.012679 / ((k : ℝ) + 1) ^ 2 :=
  test_gap (llloyTests general)
    (by rintro _ ⟨L, rfl⟩; exact ⟨publicTestsOfLlloy L, (publicTestsOfLlloy_eq L).symm⟩) hx

end Xor

-- Standard-axiom guard
open Lean in
run_cmd do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  for decl in [
    `InfoTheory.PaperProofs.IsacMacPartialCribbing.Xor.publicTestsOfLlloy_eq,
    `InfoTheory.PaperProofs.IsacMacPartialCribbing.Xor.llloy_inclusion,
    `InfoTheory.PaperProofs.IsacMacPartialCribbing.Xor.llloy_gap
  ] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      if ax ∉ allowed then
        throwError "{decl} depends on unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
