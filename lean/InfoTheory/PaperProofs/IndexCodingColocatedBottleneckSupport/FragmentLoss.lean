import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.ChainSharp
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
namespace Chain
variable {n : ℕ} {h : Finset (Fin n) → ℝ} {A B C D : Finset (Fin n)}

open Known Known.MapEntropy
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
variable {t : ℕ} (I : Finset (TupleOf n t)) [Nonempty I]

/-- Delete all source fragments outside the two selected blocks. Their
alphabet sizes, even if the fragments are dependent, cover the entire
loss in joint entropy. -/
theorem fragment_loss (ht : 0 < t) (d : ℕ) (X : Block n)
    (ha : A ⊆ X) (hb : B ⊆ X) (hab : Disjoint A B) :
    (A.card:ℝ)/d - ((X.card:ℝ)/d - normalized I d X) ≤
      normalized I d (A ∪ B) - normalized I d B := by
  have sub := union_subset ha hb
  have he : (X.card:ℝ) =
      ((X \ (A ∪ B)).card:ℝ) + (A.card:ℝ) + B.card := by
    rw [add_assoc,← Nat.cast_add,← card_union_of_disjoint hab,← Nat.cast_add,
      card_sdiff_add_card_eq_card sub]
  have hu := subadd (norm_poly I d) (X \ (A ∪ B)) (A ∪ B)
  rw [sdiff_union_of_subset sub] at hu
  rw [he,add_div,add_div]
  linarith only [hu,norm_cap I d ht (X \ (A ∪ B)),norm_cap I d ht B]

theorem marginal_loss (ht : 0 < t) (d : ℕ) (X : Block n) (ha : A ⊆ X) :
    (A.card:ℝ)/d - ((X.card:ℝ)/d - normalized I d X) ≤ normalized I d A := by
  simpa only [union_empty,(norm_poly I d).1,sub_zero] using
    fragment_loss I ht d X ha (empty_subset X) (disjoint_empty_right A)

end Chain

open Lean in
run_cmd do
  for n in #[``Chain.fragment_loss, ``Chain.marginal_loss] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
