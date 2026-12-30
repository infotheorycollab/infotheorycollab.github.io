import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.SliceData
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Short
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open scoped Classical
variable {ι : Type} [Fintype ι] {q : ℕ} [Fact q.Prime]

theorem finite_slice {T : Finset (ι → ℤ)} (ht : T.Nonempty) {D : ℤ}
    (hq : 2*D^2 < (q:ℤ)) (hD : 2*D < (q:ℤ)) (hd : 0 ≤ D)
    (hb : ∀ x ∈ T, Box D x) (he : ∀ x ∈ T, ∀ y ∈ T, energy x = energy y)
    (s : Bool) (good : Finset (WordPair ι)) {L : ℝ} (hl : 0 ≤ L)
    (hc : ∀ p ∈ good, ((rivals T s p).card:ℝ) ≤ L)
    (B F : Finset (ι → ℤ)) (hf : (T ×ˢ T).image (label (!s)) ⊆ F)
    (hty : ∀ p ∈ good, label (!s) p ∈ B)
    (hB : ∀ z ∈ B, ∀ i, |z i| < (q:ℤ)) (hF : ∀ z ∈ F, ∀ i, |z i| < (q:ℤ)) :
    ∃ X : SliceData ι s, X.S ⊆ T ∧
      ((X.S.card:ℝ)-T.card*(1/(q:ℝ)))^2 ≤ 4*(T.card*(1/(q:ℝ))) ∧
      (X.E.card:ℝ) ≤ 4*pairError q T good L ∧
      (X.B.card:ℝ) ≤ 4*labelCost q B ∧
      (X.F.card:ℝ) ≤ 4*labelCost q F := by
  obtain ⟨a,h₁,h₂,h₃,h₄⟩ := select_slice ht hq (by linarith) hb he s good hl hc B F hB hF
  exact ⟨sliceData T s good F B hf hty a,Finset.filter_subset _ _,h₁,h₂,h₃,h₄⟩

theorem finite_short {s : Bool} (X : SliceData ι s) {D : ℤ}
    (hD : 2*D < (q:ℤ)) (hx : ∀ x ∈ X.S, Box D x)
    (hq : 4*(X.S.card:ℝ)^2 < (q:ℝ)) (hs : X.S.Nonempty) (r : ℝ) :
    ∃ C : Clean s q r, ((X.S.card:ℝ)-C.A.card)*r ≤ X.E.card + 4*((X.S.card:ℝ)^4/q) ∧
      C.B.card ≤ 2*X.B.card ∧ (oppositeSet C.A s).card ≤ 2*X.F.card :=
  project_short hs hD hx hq s r X.E X.F X.B X.all X.unique X.typical

open Lean in
run_cmd do
  for n in #[``finite_slice, ``finite_short] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
