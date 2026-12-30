import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ConditionPair
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ShellWeights

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section
variable {m k : ℕ}

def iidMean (f : (Fin k → Word m) → ℝ) := ∑ X, listMass m k * f X
def wordMean (f : Word m → ℝ) := ∑ u, ((2:ℝ)^m)⁻¹*f u

theorem mismatch_weight (x y : Word m) :
    wordWeight (mismatch x y) = (wordDistance x y : ℝ) := by
  unfold wordWeight wordDistance mismatch
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro t _
  cases x t <;> cases y t <;> norm_num

theorem pair_estimate (i : Fin (k+2)) (j : Fin (k+1))
    (f : (Fin (k+2) → Word m) → ℝ) (g : Word m → ℝ)
    (h : ∀ x y, iidMean (fun X => f (fixPair i j x y X)) ≤ g (mismatch x y)) :
    iidMean f ≤ wordMean g := by
  unfold iidMean
  rw [condition_pair i j]
  have he : (∑ _ : Word m, ((2:ℝ)^m)⁻¹*wordMean g) = wordMean g := by
    rw [← Finset.sum_mul,uniform_word_mass,one_mul]
  refine le_trans ?_ he.le
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold wordMean
  rw [← Equiv.sum_comp (mismatchEquiv x) (fun u => ((2:ℝ)^m)⁻¹*g u)]
  exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h x y) (by positivity)

theorem iid_mul (a : ℝ) (f : (Fin k → Word m) → ℝ) :
    iidMean (fun X => a*f X) = a*iidMean f := by
  unfold iidMean
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem iid_add (f g : (Fin k → Word m) → ℝ) :
    iidMean (fun X => f X+g X) = iidMean f + iidMean g := by
  simp only [iidMean,mul_add,Finset.sum_add_distrib]

theorem iid_const (a : ℝ) : iidMean (m:=m) (k:=k) (fun _ => a) = a := by
  rw [iidMean,← Finset.sum_mul,uniform_list_mass,one_mul]

theorem iid_mono {f g : (Fin k → Word m) → ℝ} (h : ∀ X, f X ≤ g X) :
    iidMean f ≤ iidMean g :=
  Finset.sum_le_sum fun X _ => mul_le_mul_of_nonneg_left (h X) (by unfold listMass; positivity)

end
open Lean Elab Command in
run_cmd do
  for result in #[``mismatch_weight,``pair_estimate,``iid_mul,``iid_add,``iid_const,``iid_mono] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
