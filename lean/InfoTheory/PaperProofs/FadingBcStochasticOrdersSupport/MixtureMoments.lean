import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.PlaneMoment

/-! Exact finite Gaussian mixture moments and the finite arithmetic
expression used for averaging against each gain distribution. -/

open MeasureTheory Finset

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {I : Type} [Fintype I]

noncomputable def finitePlaneMixture (p : I → ℝ) (b : I → Fin 2 → ℝ)
    (s : ℝ) (y : Fin 2 → ℝ) : ℝ :=
  ∑ i, p i * fadingPlaneBump 1 (Real.sqrt s • b i) y

def finitePlaneMoment {K : Type} [Field K] (p : I → K) (b : I → Fin 2 → K)
    (ψ : K → K) (n : ℕ) : K :=
  ∑ a : Fin (n+1) → I, (∏ i, p (a i)) * ψ (planeScatter (b ∘ a)) / ((n:K) + 1)

def finitePlanePolynomial {K : Type} [Field K] (p : I → K) (b : I → Fin 2 → K)
    (ψ : K → K) (N : ℕ) : K :=
  ∑ i ∈ range N, (∑ j ∈ range (i+2), (-1:K)^j * (i+1).choose j *
    finitePlaneMoment p b ψ j) / ((i:K)+1)

theorem finitePlaneMoment_integral (p : I → ℝ) (b : I → Fin 2 → ℝ)
    {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    Integrable (fun y => (finitePlaneMixture p b s y)^(n+1)) ∧
    (∫ y, (finitePlaneMixture p b s y)^(n+1)) =
      Real.pi * finitePlaneMoment p b (fun c => Real.exp (-s*c)) n := by
  classical
  let F := fun (a : Fin (n+1) → I) (y : Fin 2 → ℝ) =>
    (∏ i, p (a i)) * ∏ i, fadingPlaneBump 1 (Real.sqrt s • b (a i)) y
  have he (y) : (finitePlaneMixture p b s y)^(n+1) = ∑ a, F a y := by
    have ht := Fintype.prod_sum (fun (_ : Fin (n+1)) (i : I) =>
      p i * fadingPlaneBump 1 (Real.sqrt s • b i) y)
    simpa only [finitePlaneMixture,prod_const,card_univ,Fintype.card_fin,prod_mul_distrib,F] using ht
  have hi (a : Fin (n+1) → I) : Integrable (F a) :=
    (plane_product_integral (b ∘ a) hs).1.const_mul _
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun a _ => hi a),?_⟩
  rw [integral_finsetSum _ (fun a _ => hi a),finitePlaneMoment,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  unfold F
  rw [integral_const_mul]
  have h := (plane_product_integral (b ∘ a) hs).2
  simp only [Function.comp_apply,Fintype.card_fin,Nat.cast_add,Nat.cast_one] at h
  rw [h]
  ring

open Lean in
run_cmd do
  for decl in [``finitePlaneMixture,``finitePlaneMoment,``finitePlanePolynomial,
      ``finitePlaneMoment_integral] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
