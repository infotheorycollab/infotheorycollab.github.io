import InfoTheory.PaperProofs.PerfectCodeRadicalsSupport.Packing

/-!
# Radical bounds for radius-two perfect codes

The formalization is over the finite alphabet `Fin q`, with no linearity
assumption. `Perfect.parameters` obtains `Params` from the partition, using
integer tensor products and direct shell sums. `Params.targets` and
`Params.elementary` are unconditional. `Params.unit_of_exclusion` exposes
the exact finite proposition `Exclusion` as its only additional input.
-/

noncomputable section
namespace InfoTheory.PaperProofs.PerfectCodeRadicals
open Real Filter Topology
open scoped Classical BigOperators



variable {q n r s d k g a b c : ℕ}

/-- Lemma 1 and the nonvanishing used in Section IV. -/
theorem Params.targets (H : Params q n r s d k g a b c) :
    ∃ (h : ℕ) (j : ℤ), Normal q d k g b h j ∧ j ≠ 0 ∧
      (bigRad (r*s):ℤ) ∣ 169*j-21*(h:ℤ)^2 ∧
      (bigRad d:ℤ) ∣ (h:ℤ)^2+j ∧
      ((bigRad (r*s)*bigRad d^2:ℕ):ℤ) ∣ delta q k := by
  obtain ⟨h,j,E⟩ := H.normal
  exact ⟨h,j,E,H.nonzero E,H.X_dvd E,H.Y_dvd E,H.squared⟩

/-- Theorem 1, with both rational exponents interpreted over the reals. -/
theorem Params.elementary (H : Params q n r s d k g a b c) :
    max ((rad (a*b*c):ℝ)^(9/4:ℝ)/520) ((rad (a*b*c):ℝ)^(16/7:ℝ)/800) < (c:ℝ) :=
  H.scale.elementary H.ranges

/-- Theorem 2 reduced to the exact finite search in Proposition 1. -/
theorem Params.unit_of_exclusion (H : Params q n r s d k g a b c) (ex : Exclusion) :
    (rad (a*b*c):ℝ)^(23/11:ℝ) < (c:ℝ) := by
  by_contra! hc
  obtain ⟨h,hs⟩ := H.search hc
  exact ex _ _ _ _ _ _ _ _ _ hs

/-- Code-level conclusion. Only the last implication needs Proposition 1. -/
theorem Perfect.bounds {C : Finset (Word q n)} (H : Perfect C) (hq : 6 ≤ q)
    (hc : 2 ≤ C.card) :
    ∃ r s d k g a b c, Params q n r s d k g a b c ∧
      (a+b = c ∧ Nat.Coprime a c ∧ Nat.Coprime a b ∧ Nat.Coprime b c) ∧
      max ((rad (a*b*c):ℝ)^(9/4:ℝ)/520) ((rad (a*b*c):ℝ)^(16/7:ℝ)/800) < (c:ℝ) ∧
      (Exclusion → (rad (a*b*c):ℝ)^(23/11:ℝ) < (c:ℝ)) := by
  obtain ⟨r,s,d,k,g,a,b,c,E⟩ := H.parameters hq hc
  exact ⟨r,s,d,k,g,a,b,c,E,E.primitive,E.elementary,E.unit_of_exclusion⟩

open Lean in
run_cmd do
  for n in #[``Params.targets, ``Params.elementary, ``Params.unit_of_exclusion, ``Perfect.bounds] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.PerfectCodeRadicals
end
