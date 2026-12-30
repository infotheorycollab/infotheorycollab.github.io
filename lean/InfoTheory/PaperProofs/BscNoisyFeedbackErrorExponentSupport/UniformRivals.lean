import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.WordOverlap

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
noncomputable section
variable {m k : ℕ}

def mismatch (x u : Word m) : Word m := fun t => xor (u t) (x t)
def matchEcho (x z : Word m) : Word m := fun t => !(xor (z t) (x t))

def mismatchEquiv (x : Word m) : Word m ≃ Word m where
  toFun := mismatch x
  invFun := mismatch x
  left_inv u := by funext t; simp only [mismatch]; cases u t <;> cases x t <;> decide
  right_inv u := by funext t; simp only [mismatch]; cases u t <;> cases x t <;> decide

def echoEquiv (x : Word m) : Word m ≃ Word m where
  toFun := matchEcho x
  invFun := matchEcho x
  left_inv u := by funext t; simp only [matchEcho]; cases u t <;> cases x t <;> decide
  right_inv u := by funext t; simp only [matchEcho]; cases u t <;> cases x t <;> decide

def listMass (m k : ℕ) := ∏ _ : Fin k, ((2:ℝ)^m)⁻¹

theorem uniform_word_mass (m : ℕ) : (∑ _ : Word m, ((2:ℝ)^m)⁻¹) = 1 := by
  simp [Word]

theorem uniform_list_mass (m k : ℕ) : (∑ _ : Fin k → Word m, listMass m k) = 1 := by
  have h := Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset (Word m)))
    (fun _ _ => ((2:ℝ)^m)⁻¹)
  rw [Fintype.piFinset_univ] at h
  exact h.symm.trans (Finset.prod_eq_one fun _ _ => uniform_word_mass _)

theorem uniform_mismatch (x : Word m) (i : Fin k) (f : Word m → ℝ) :
    (∑ X : Fin k → Word m, listMass m k*f (mismatch x (X i))) =
      ∑ u : Word m, ((2:ℝ)^m)⁻¹*f u := by
  let F := fun (j : Fin k) (u : Word m) =>
    ((2:ℝ)^m)⁻¹ * (if j = i then f (mismatch x u) else 1)
  have h := Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset (Word m))) F
  rw [Fintype.piFinset_univ] at h
  have h₁ (X : Fin k → Word m) : listMass m k*f (mismatch x (X i)) =
      ∏ j, F j (X j) := by
    unfold F
    rw [Finset.prod_mul_distrib]
    simp [listMass]
  simp_rw [h₁]
  rw [← h,Finset.prod_eq_single i]
  · simpa [F,mismatchEquiv] using (Equiv.sum_comp (mismatchEquiv x) (fun u => ((2:ℝ)^m)⁻¹*f u))
  · intro j _ hj
    simpa only [F,ite_eq_right hj,mul_one] using uniform_word_mass m
  · simp

end
open Lean Elab Command in
run_cmd do
  for result in #[``echoEquiv,``uniform_list_mass,``uniform_mismatch] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
