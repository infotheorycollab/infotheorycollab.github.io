import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.UniformRivals

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
noncomputable section
variable {m k : ℕ}

def fixPair (i : Fin (k+2)) (j : Fin (k+1)) (x y : Word m) (X : Fin k → Word m) :
    Fin (k+2) → Word m := Fin.insertNth i x (Fin.insertNth j y X)

def rivalLabel (i : Fin (k+2)) (j : Fin (k+1)) (r : Option (Fin k)) :=
  i.succAbove ((finSuccEquiv' j).symm r)

theorem label_ne (i : Fin (k+2)) (j : Fin (k+1)) (r : Option (Fin k)) :
    rivalLabel i j r ≠ i := Fin.succAbove_ne _ _

theorem label_injective (i : Fin (k+2)) (j : Fin (k+1)) :
    Function.Injective (rivalLabel i j) :=
  fun _ _ h => (finSuccEquiv' j).symm.injective (Fin.succAbove_right_injective h)

theorem label_surjective (i : Fin (k+2)) (j : Fin (k+1)) {t : Fin (k+2)} (ht : t ≠ i) :
    ∃ r, rivalLabel i j r = t := by
  obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq ht
  exact ⟨finSuccEquiv' j u,by simp [rivalLabel]⟩

@[simp] theorem fixPair_left (i : Fin (k+2)) (j : Fin (k+1)) (x y : Word m)
    (X : Fin k → Word m) : fixPair i j x y X i = x := by simp [fixPair]

@[simp] theorem fixPair_right (i : Fin (k+2)) (j : Fin (k+1)) (x y : Word m)
    (X : Fin k → Word m) : fixPair i j x y X (i.succAbove j) = y := by simp [fixPair]

theorem condition_one (i : Fin (k+1)) (f : (Fin (k+1) → Word m) → ℝ) :
    (∑ Y, listMass m (k+1)*f Y) =
      ∑ x : Word m, ((2:ℝ)^m)⁻¹ * ∑ X : Fin k → Word m,
        listMass m k * f (Fin.insertNth i x X) := by
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ => Word m) i), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro X _
  change listMass m (k+1)*f (Fin.insertNth i x X) = _
  simp only [listMass,Fin.prod_univ_succ,mul_assoc]

theorem condition_pair (i : Fin (k+2)) (j : Fin (k+1)) (f : (Fin (k+2) → Word m) → ℝ) :
    (∑ Y, listMass m (k+2)*f Y) =
      ∑ x : Word m, ((2:ℝ)^m)⁻¹ * ∑ y : Word m, ((2:ℝ)^m)⁻¹ *
        ∑ X : Fin k → Word m, listMass m k * f (fixPair i j x y X) := by
  rw [condition_one i]
  apply Finset.sum_congr rfl
  intro x _
  exact congrArg (fun v => ((2:ℝ)^m)⁻¹*v) (condition_one j (fun Y => f (Fin.insertNth i x Y)))

end
open Lean Elab Command in
run_cmd do
  for result in #[``condition_pair,``label_injective,``label_surjective,``label_ne,
      ``fixPair_left,``fixPair_right] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
