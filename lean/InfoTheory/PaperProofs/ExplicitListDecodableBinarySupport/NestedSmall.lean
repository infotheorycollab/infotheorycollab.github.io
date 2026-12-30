import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.NestedPrefix

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Nested
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators

open InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed


/-- The constant local-list regime requires no truncation of the prefix. -/
theorem small_lists {K : Type} [Fintype K] {a m J : ℕ}
    (k : K → ℕ) (t : K → ℝ) (δ : ℝ)
    (rows : List (BitVector a)) (hl : ∀ v, v ∈ rows) (ha : a < m)
    (hf : 2*Fintype.card K < 2^m) (hk : ∀ i, k i ≤ a)
    (ht : ∀ i, t i ∈ Icc (0:ℝ) (1/2))
    (hc : ∀ i, (k i : ℝ) ≤ (c (t i)-δ)*m) (hJ : 2 ≤ J*δ) :
    let P : K → Pass a m := fun i => ⟨initial a (k i),t i⟩
    let G := construct P J rows
    Function.Injective G ∧ ∀ i y, (localSet G (initial a (k i)) (t i) y).card ≤ 2^(J-1) := by
  let P : K → Pass a m := fun i => ⟨initial a (k i),t i⟩
  apply deterministic P rows hl ha hf ht _ hJ
  intro i
  simpa only [P,prefix_rank (hk i)] using hc i


open Lean in
run_cmd do
  for n in #[``small_lists] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Nested
end
