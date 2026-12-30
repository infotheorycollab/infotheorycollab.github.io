import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Select
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.LabelBound
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.BadTotal
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open scoped Classical
variable {ι : Type} [Fintype ι] {q : ℕ} [Fact q.Prime]

def pairError (q : ℕ) (T : Finset (ι → ℤ)) (good : Finset (WordPair ι)) (L : ℝ) :=
  T.card*(1/(q:ℝ)) + ((T ×ˢ T) \ good).card*(1/(q:ℝ)^2) +
    (T.card:ℝ)^2*(L*(1/(q:ℝ)^3))

def labelCost (q : ℕ) (F : Finset (ι → ℤ)) := F.card*(1/(q:ℝ)) + 1

theorem select_slice {T : Finset (ι → ℤ)} (ht : T.Nonempty) {D : ℤ}
    (hq : 2*D^2 < (q:ℤ)) (hD : D < (q:ℤ))
    (hb : ∀ x ∈ T, Box D x) (he : ∀ x ∈ T, ∀ y ∈ T, energy x = energy y)
    (s : Bool) (good : Finset (WordPair ι)) {L : ℝ} (hl : 0 ≤ L)
    (hc : ∀ p ∈ good, ((rivals T s p).card:ℝ) ≤ L)
    (B F : Finset (ι → ℤ))
    (hB : ∀ z ∈ B, ∀ i, |z i| < (q:ℤ)) (hF : ∀ z ∈ F, ∀ i, |z i| < (q:ℤ)) :
    ∃ a : Seed ι q,
      (((slice T a).card:ℝ)-T.card*(1/(q:ℝ)))^2 ≤ 4*(T.card*(1/(q:ℝ))) ∧
      ((failures T s good a).card:ℝ) ≤ 4*pairError q T good L ∧
      ((hits (!s) B a).card:ℝ) ≤ 4*labelCost q B ∧
      ((hits (!s) F a).card:ℝ) ≤ 4*labelCost q F := by
  have ht' := ht.card_pos
  have hq' : 0 < q := (Fact.out : q.Prime).pos
  exact choose_four _ _ _ _ _ _ _ _ (by positivity) (by unfold pairError; positivity)
    (by unfold labelCost; positivity) (by unfold labelCost; positivity)
    (fun _ => sq_nonneg _) (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)
    (fun _ => Nat.cast_nonneg _) (slice_variance hD T hb)
    (bad_total hq hD hb he s good hl hc) (hit_mean (!s) B hB) (hit_mean (!s) F hF)

theorem hits_contain (s : Bool) (T : Finset (ι → ℤ)) (a : Seed ι q)
    (F : Finset (ι → ℤ)) {p : WordPair ι}
    (hp : p ∈ slice T a ×ˢ slice T a) (hz : label s p ∈ F) : label s p ∈ hits s F a := by
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
  exact Finset.mem_filter.mpr ⟨hz,label_pass s p.1 p.2 a
    (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2⟩

open Lean in
run_cmd do
  for n in #[``pairError, ``labelCost, ``select_slice, ``hits_contain] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
