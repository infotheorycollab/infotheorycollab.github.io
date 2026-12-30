import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.MixtureMoments
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.RationalExponential

/-! Error propagation for replacing real scatter exponentials by finite
rational values. The sum of the weights of all tuples of a given length is one. -/

open Finset

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {I : Type} [Fintype I]

def momentAmplification (N : ℕ) : ℕ :=
  ∑ i ∈ range N, ∑ j ∈ range (i+2), (i+1).choose j

private theorem scatterMoment_cast_bound (p : I → ℚ)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∑ i, p i = 1) (b : I → Fin 2 → ℚ)
    {ψ : ℝ → ℝ} {φ : ℚ → ℚ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ c : ℚ, 0 ≤ c → |(φ c : ℝ) - ψ c| ≤ δ)
    (n : ℕ) :
    |((finitePlaneMoment p b φ n : ℚ):ℝ) -
      finitePlaneMoment (fun i => (p i:ℝ)) (fun i j => (b i j:ℝ)) ψ n| ≤ δ := by
  classical
  let w := fun a : Fin (n+1) → I => ∏ i, (p (a i):ℝ)
  have hw (a) : 0 ≤ w a := prod_nonneg fun i _ => by exact_mod_cast hp _
  have hu : ∑ a, w a = 1 := by
    have hp₀ : ∑ i, (p i:ℝ) = 1 := by exact_mod_cast hp'
    have ht := Fintype.prod_sum (fun (_ : Fin (n+1)) (i : I) => (p i:ℝ))
    simpa only [hp₀,prod_const_one] using ht.symm
  unfold finitePlaneMoment
  push_cast
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ a, w a * δ := by
      refine sum_le_sum fun a _ => ?_
      let c : ℚ := planeScatter (b ∘ a)
      have he : (c:ℝ) = planeScatter ((fun i j => (b i j:ℝ)) ∘ a) := planeScatter_rat _
      have hc : 0 ≤ c := by
        have h' : 0 ≤ (c:ℝ) := he.symm ▸ planeScatter_nonneg _
        exact_mod_cast h'
      rw [← he,← sub_div,← mul_sub,abs_div,abs_mul,abs_of_nonneg (hw a),
        abs_of_pos (show 0 < (n:ℝ)+1 by positivity)]
      exact (div_le_self (mul_nonneg (hw a) (abs_nonneg _)) (by simp)).trans
        (mul_le_mul_of_nonneg_left (h c hc) (hw a))
    _ = δ := by rw [← sum_mul,hu,one_mul]

theorem finitePlanePolynomial_rat_bound (p : I → ℚ)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∑ i, p i = 1) (b : I → Fin 2 → ℚ)
    {ψ : ℝ → ℝ} {φ : ℚ → ℚ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ c : ℚ, 0 ≤ c → |(φ c : ℝ) - ψ c| ≤ δ)
    (N : ℕ) :
    |((finitePlanePolynomial p b φ N : ℚ):ℝ) -
      finitePlanePolynomial (fun i => (p i:ℝ)) (fun i j => (b i j:ℝ)) ψ N| ≤
      momentAmplification N * δ := by
  have ht := scatterMoment_cast_bound p hp hp' b hδ h
  unfold finitePlanePolynomial momentAmplification
  push_cast
  rw [← sum_sub_distrib,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← sub_div,abs_div,abs_of_pos (show 0 < (i:ℝ)+1 by positivity),← sum_sub_distrib,sum_mul]
  refine (div_le_self (abs_nonneg _) (by simp)).trans
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
  rw [← mul_sub,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (ht j) (Nat.cast_nonneg _)

open Lean in
run_cmd do
  for decl in [``momentAmplification,``finitePlanePolynomial_rat_bound] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
