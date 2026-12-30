import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.MixtureMoments
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.EntropyPolynomial

/-! The exact integrated polynomial estimator is a finite expression in
the pairwise scatter exponentials and the table entries. -/

open MeasureTheory Finset

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

private theorem entropyPoly_expand (N : ℕ) (x : ℝ) :
    entropyPoly N x = ∑ i ∈ range N, (∑ j ∈ range (i+2), (-1:ℝ)^j * (i+1).choose j *
      x^(j+1)) / ((i:ℝ)+1) := by
  rw [entropyPoly,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_div_assoc,show 1-x = (-1)*x+1 by ring,add_pow,mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [one_pow,mul_one,mul_pow,pow_succ x]
  ring

theorem finitePlanePolynomial_integral {I : Type} [Fintype I]
    (p : I → ℝ) (b : I → Fin 2 → ℝ) {s : ℝ} (hs : 0 ≤ s) (N : ℕ) :
    Integrable (fun y => entropyPoly N (finitePlaneMixture p b s y)) ∧
    (∫ y, entropyPoly N (finitePlaneMixture p b s y)) =
      Real.pi * finitePlanePolynomial p b (fun c => Real.exp (-s*c)) N := by
  let F := fun (i j : ℕ) (y : Fin 2 → ℝ) => (-1:ℝ)^j * (i+1).choose j * (finitePlaneMixture p b s y)^(j+1)
  let G := fun (i : ℕ) (y : Fin 2 → ℝ) => (∑ j ∈ range (i+2), F i j y)/((i:ℝ)+1)
  have hF (i j) : Integrable (F i j) := (finitePlaneMoment_integral p b hs j).1.const_mul _
  have hG (i) : Integrable (G i) :=
    (integrable_finsetSum _ (fun j _ => hF i j)).div_const _
  simp_rw [entropyPoly_expand]
  refine ⟨integrable_finsetSum _ (fun i _ => hG i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hG i),finitePlanePolynomial,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold G
  rw [integral_div,integral_finsetSum _ (fun j _ => hF i j),← mul_div_assoc,mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  unfold F
  rw [integral_const_mul,(finitePlaneMoment_integral p b hs j).2]
  ring

open Lean in
run_cmd do
  let decl := ``finitePlanePolynomial_integral
  let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
