import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FirstOrderFilter

/-! One-step BSC posterior and prediction identities in mass-weighted
form. No positive-probability assumption on the past is needed. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge
noncomputable section

variable (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1)
local notation "W" => bsc p hp hu

lemma bsc_predict_output (S : StationaryInput) (n : ℕ) (y : Words n) (b : Bool) :
    (inputPast W S (n+1)).snd.pmf (Fin.snoc y b) =
    (inputPast W S n).snd.pmf y * ((1 + (1-2*p)*spin b*predict W S n y)/2) := by
  rw [inputPast_snd W S (n+1), output_snoc S W n]
  have h := predict_mass W S n y
  unfold ProbDist.snd at h ⊢
  cases b <;> simp [bsc,spin] at h ⊢
  · linear_combination -(1-2*p)/2 * h
  · linear_combination (1-2*p)/2 * h

lemma FirstOrder.bsc_transition (Q : FirstOrder) (n : ℕ) (y : Words n) (b : Bool) :
    (inputPast W Q.source (n+1)).snd.pmf (Fin.snoc y b) *
      predict W Q.source (n+1) (Fin.snoc y b) =
    (inputPast W Q.source n).snd.pmf y *
      ((Q.q*(1+(1-2*p)*spin b*predict W Q.source n y)
        - (1-Q.q)*(predict W Q.source n y + (1-2*p)*spin b))/2) := by
  rw [predict_mass,Q.update W n y b spin]
  have h := predict_mass W Q.source n y
  unfold ProbDist.snd at h ⊢
  simp only [Fintype.sum_bool] at h ⊢
  cases b <;> simp [spin,row,bsc] at h ⊢
  · linear_combination ((1-Q.q)-Q.q*(1-2*p))/2 * h
  · linear_combination ((1-Q.q)+Q.q*(1-2*p))/2 * h

end
run_cmd do
  for result in #[``bsc_predict_output, ``FirstOrder.bsc_transition] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
