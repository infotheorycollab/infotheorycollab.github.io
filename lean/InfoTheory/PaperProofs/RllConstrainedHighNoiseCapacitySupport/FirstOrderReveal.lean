import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.PriorDeficit

/-! The sign prior is updated deterministically when the newest past
symbol is erased, and reset by its value when revealed. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge
noncomputable section

def FirstOrder.advance (Q : FirstOrder) (x : ℝ) := Q.q-(1-Q.q)*x

variable (Q : FirstOrder) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1)
local notation "E" => erasureDmc t ht hu

lemma FirstOrder.step_sign (b : Bool) :
    ∑ c, Q.row b c * spin c = Q.advance (spin b) := by
  simpa [advance,spin] using Q.row_sign false b

lemma FirstOrder.erased_prior (n : ℕ) (y : Fin n → Option Bool) (f : ℝ → ℝ) :
    (inputPast E Q.source (n+1)).snd.pmf (Fin.snoc y none) *
      f (predict E Q.source (n+1) (Fin.snoc y none)) =
    ((1-t)*(inputPast E Q.source n).snd.pmf y)*f (Q.advance (predict E Q.source n y)) := by
  have he : (inputPast E Q.source (n+1)).snd.pmf (Fin.snoc y none) =
      (1-t)*(inputPast E Q.source n).snd.pmf y := by
    rw [inputPast_snd,output_snoc]
    change (∑ b, (inputPast E Q.source n).pmf (b,y)*(1-t)) = (1-t)*∑ b, (inputPast E Q.source n).pmf (b,y)
    rw [← sum_mul,mul_comm]
  rw [← he]
  apply weighted_apply
  rw [predict_mass,Q.update E n y none spin,he]
  simp only [Q.step_sign,advance]
  have h := predict_mass E Q.source n y
  unfold ProbDist.snd at h ⊢
  simp [erasureDmc,InfoTheory.bec,spin] at h ⊢
  linear_combination (1-t)*(1-Q.q)*h

lemma FirstOrder.revealed_prior (n : ℕ) (y : Fin n → Option Bool) (b : Bool) (f : ℝ → ℝ) :
    (inputPast E Q.source (n+1)).snd.pmf (Fin.snoc y (some b)) *
      f (predict E Q.source (n+1) (Fin.snoc y (some b))) =
    (t*(inputPast E Q.source n).pmf (b,y))*f (Q.advance (spin b)) := by
  have he : (inputPast E Q.source (n+1)).snd.pmf (Fin.snoc y (some b)) =
      t*(inputPast E Q.source n).pmf (b,y) := by
    rw [inputPast_snd,output_snoc]
    simp [erasureDmc,InfoTheory.bec,mul_comm]
  rw [← he]
  apply weighted_apply
  rw [predict_mass,Q.update E n y (some b) spin,he]
  simp only [Q.step_sign]
  simp [erasureDmc,InfoTheory.bec]
  ring

def FirstOrder.priorAverage (n : ℕ) (f : ℝ → ℝ) :=
  av (inputPast E Q.source n).snd (fun y => f (predict E Q.source n y))

lemma FirstOrder.reveal_step (n : ℕ) (f : ℝ → ℝ) :
    Q.priorAverage t ht hu (n+1) f =
    (1-t)*Q.priorAverage t ht hu n (f ∘ Q.advance) +
      t*∑ b, Q.start b * f (Q.advance (spin b)) := by
  rw [← inputPast_start E Q n (fun b => f (Q.advance (spin b)))]
  unfold priorAverage av
  rw [← (Fin.snocEquiv fun _ : Fin (n+1) => Option Bool).sum_comp,
    Fintype.sum_prod_type,Fintype.sum_option,Fintype.sum_prod_type]
  simp only [Fin.snocEquiv_apply,Q.erased_prior,Q.revealed_prior,
    Function.comp_apply,mul_assoc,mul_sum]

end
run_cmd do
  for result in #[``FirstOrder.step_sign, ``FirstOrder.erased_prior, ``FirstOrder.revealed_prior, ``FirstOrder.reveal_step] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
