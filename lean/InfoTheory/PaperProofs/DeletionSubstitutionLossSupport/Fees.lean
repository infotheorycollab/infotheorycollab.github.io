import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.TripleAlignment
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.TriplesLoss

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
open InfoTheory InfoTheory.Bridge
variable {n p H : ℕ} {ρ q : ℝ} (hr : ρ ∈ Interior) (hq : q ∈ Interior)

theorem segment_fee (P : ProbDist (Word n)) (i : ℕ)
    (hH : 2*(2*(H:ℝ))^2 ≤ (p:ℝ)*(2*q*(1-q))) (hm : 8 ≤ (p:ℝ)*(2*q*(1-q))) :
    ∑ x, P.pmf x * avgFee ρ hq H (segment ((i+1)*p) p x) ≤ segLoss hr hq P (i*p) (p+p+p) := by
  rw [segLoss,loss_split]
  apply le_trans _ (le_add_of_nonneg_left (outputCost_nonneg _ _ _))
  rw [← sum_pmf_mul_comp]
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (P.nonneg _)
  rw [segment_append,segment_append,Nat.succ_mul]
  exact triple_fee hr hq hH hm _ _ _

theorem fees (P : ProbDist (Word n)) (t : ℕ) (ht : (t+2)*p ≤ n)
    (hH : 2*(2*(H:ℝ))^2 ≤ (p:ℝ)*(2*q*(1-q))) (hm : 8 ≤ (p:ℝ)*(2*q*(1-q))) :
    ∑ i ∈ Finset.range t, ∑ x, P.pmf x * avgFee ρ hq H (segment ((i+1)*p) p x) ≤
      3*blockLoss hr hq P :=
  le_trans (Finset.sum_le_sum fun i _ => segment_fee hr hq P i hH hm) (triples_loss hr hq P p t ht)

run_cmd do
  for result in #[``segment_fee, ``fees] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
