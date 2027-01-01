import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Polynomial closure of likelihood-weighted posterior derivative expressions. -/

noncomputable section

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open MvPolynomial

/-- If every input of a polynomial has a derivative given by another
polynomial in the same inputs, then its derivative has that form as well. -/
theorem exists_hasDerivAt_posteriorPolynomial {ι A : Type*}
    (z : A → ℝ → ι → ℝ) (x : A → ℝ)
    (D : ι → MvPolynomial ι ℝ)
    (hD : ∀ i a, HasDerivAt (fun r => z a r i) (eval (z a (x a)) (D i)) (x a))
    (p : MvPolynomial ι ℝ) :
    ∃ q : MvPolynomial ι ℝ, ∀ a,
      HasDerivAt (fun r => eval (z a r) p) (eval (z a (x a)) q) (x a) := by
  refine MvPolynomial.induction_on
    (motive := fun p => ∃ q : MvPolynomial ι ℝ, ∀ a,
      HasDerivAt (fun r => eval (z a r) p) (eval (z a (x a)) q) (x a))
    p ?_ ?_ ?_
  · intro c
    exact ⟨0, fun a => by simpa only [eval_C, map_zero] using hasDerivAt_const (x a) c⟩
  · intro p q hp hq
    obtain ⟨dp, hp⟩ := hp
    obtain ⟨dq, hq⟩ := hq
    refine ⟨dp + dq, fun a => ?_⟩
    simp only [eval_add]
    exact HasDerivAt.add (hp a) (hq a)
  · intro p i hp
    obtain ⟨dp, hp⟩ := hp
    refine ⟨dp * X i + p * D i, fun a => ?_⟩
    simpa only [eval_add, eval_mul, eval_X] using (hp a).fun_mul (hD i a)

/-- Including the evidence retains polynomial closure when its derivative
is the evidence times another polynomial in the posterior inputs. -/
theorem exists_hasDerivAt_evidence_mul_posteriorPolynomial {ι A : Type*}
    (z : A → ℝ → ι → ℝ) (w : A → ℝ → ℝ) (x : A → ℝ)
    (D : ι → MvPolynomial ι ℝ) (R : MvPolynomial ι ℝ)
    (hD : ∀ i a, HasDerivAt (fun r => z a r i) (eval (z a (x a)) (D i)) (x a))
    (hW : ∀ a, HasDerivAt (w a) (w a (x a) * eval (z a (x a)) R) (x a))
    (p : MvPolynomial ι ℝ) :
    ∃ q : MvPolynomial ι ℝ, ∀ a,
      HasDerivAt (fun r => w a r * eval (z a r) p)
        (w a (x a) * eval (z a (x a)) q) (x a) := by
  obtain ⟨q, hQ⟩ := exists_hasDerivAt_posteriorPolynomial z x D hD p
  refine ⟨R * p + q, fun a => ?_⟩
  simpa only [eval_add, eval_mul, mul_add, mul_assoc] using (hW a).fun_mul (hQ a)

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
