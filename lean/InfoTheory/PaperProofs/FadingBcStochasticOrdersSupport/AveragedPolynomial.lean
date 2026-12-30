import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.MixtureMoments

/-! Averaging the entire polynomial evaluator replaces each exponential
by the Laplace transform of the gain law. -/

open MeasureTheory Finset

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

private def HasAverage (σ : Measure ℝ) (f : ℝ → ℝ) (a : ℝ) :=
  Integrable f σ ∧ (∫ s, f s ∂σ) = a

private theorem average_sum {σ : Measure ℝ} {I : Type} (S : Finset I)
    {f : I → ℝ → ℝ} {a : I → ℝ} (h : ∀ i, HasAverage σ (f i) (a i)) :
    HasAverage σ (fun s => ∑ i ∈ S, f i s) (∑ i ∈ S, a i) := by
  refine ⟨integrable_finsetSum _ (fun i _ => (h i).1),?_⟩
  rw [integral_finsetSum _ (fun i _ => (h i).1)]
  exact sum_congr rfl fun i _ => (h i).2

private theorem average_scale {σ : Measure ℝ} {f : ℝ → ℝ} {a : ℝ}
    (r t : ℝ) (h : HasAverage σ f a) :
    HasAverage σ (fun s => r * f s / t) (r*a/t) :=
  ⟨(h.1.const_mul r).div_const t, by rw [integral_div,integral_const_mul,h.2]⟩

theorem finitePlanePolynomial_average {I : Type} [Fintype I]
    (p : I → ℝ) (b : I → Fin 2 → ℝ) (N : ℕ)
    (σ : Measure ℝ) [IsProbabilityMeasure σ] (hs : ∀ᵐ s ∂σ, 0 ≤ s)
    {ψ : ℝ → ℝ} (hψ : ∀ c ≥ 0, (∫ s, Real.exp (-s*c) ∂σ) = ψ c) :
    Integrable (fun s => finitePlanePolynomial p b (fun c => Real.exp (-s*c)) N) σ ∧
    (∫ s, finitePlanePolynomial p b (fun c => Real.exp (-s*c)) N ∂σ) =
      finitePlanePolynomial p b ψ N := by
  classical
  have h (c : ℝ) (hc : 0 ≤ c) : HasAverage σ (fun s => Real.exp (-s*c)) (ψ c) := by
    refine ⟨(integrable_const (1:ℝ)).mono' (by fun_prop) ?_, hψ c hc⟩
    filter_upwards [hs] with s hs'
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs') hc)
  have hm (n : ℕ) : HasAverage σ (fun s => finitePlaneMoment p b (fun c => Real.exp (-s*c)) n)
      (finitePlaneMoment p b ψ n) := by
    exact average_sum univ (fun a : Fin (n+1) → I => average_scale (∏ i, p (a i))
      ((n:ℝ)+1) (h _ (planeScatter_nonneg (b ∘ a))))
  have hc (i : ℕ) := average_sum (range (i+2)) (fun j =>
    average_scale ((-1:ℝ)^j * (i+1).choose j) 1 (hm j))
  have ht := average_sum (range N) (fun i => average_scale 1 ((i:ℝ)+1) (hc i))
  simpa only [HasAverage,finitePlanePolynomial,div_one,one_mul] using ht

open Lean in
run_cmd do
  let decl := ``finitePlanePolynomial_average
  let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
