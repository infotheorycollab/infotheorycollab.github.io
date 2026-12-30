import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Differences

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

/-- Transfer under conditioning via exponential tilting. -/
theorem shiftBound {σ : ℝ} (hσ : 0 < σ) (A : Finset (Word k)) (ha : A.Nonempty)
    (W : Word k → ℝ)
    (h : ∀ s : ℝ, 0 ≤ s → (∑ x, Real.exp (s * W x)) ≤
      2^k * Real.exp (s^2 * σ^2 / 2)) :
    (∑ x ∈ A, W x) / A.card ≤ σ * Real.sqrt (2 * divKL A + 3) := by
  have hd := div_nonneg_prior ha
  let v := Real.sqrt (2 * divKL A + 3)
  have hv : 0 < v := by unfold v; positivity
  let s := v / σ
  have hs : 0 < s := by unfold s; positivity
  let u := divKL A + s^2 * σ^2 / 2
  have hc : (0:ℝ) < A.card := Nat.cast_pos.mpr ha.card_pos
  have hu : Real.exp u * A.card = 2^k * Real.exp (s^2 * σ^2 / 2) := by
    unfold u divKL
    rw [Real.exp_add, Real.exp_log (by positivity)]
    field_simp
  have hsum : (∑ x ∈ A, (s * W x - u + 1)) ≤ (A.card : ℝ) := by
    apply le_of_mul_le_mul_left _ (Real.exp_pos u)
    rw [hu,mul_sum]
    refine le_trans ?_ (h s hs.le)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ A)
      (fun _ _ _ => (Real.exp_pos _).le))
    apply sum_le_sum
    intro x _
    calc
      _ ≤ Real.exp u * Real.exp (s * W x - u) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  rw [sum_add_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    ← mul_sum] at hsum
  apply le_of_mul_le_mul_left _ hs
  rw [← mul_div_assoc]
  refine le_trans (b := u) ((div_le_iff₀ hc).mpr (by linarith)) ?_
  have hsv : s * σ = v := div_mul_cancel₀ _ hσ.ne'
  have hv2 : v^2 = 2 * divKL A + 3 := Real.sq_sqrt (by positivity)
  change divKL A + s^2 * σ^2 / 2 ≤ s * (σ * v)
  rw [← mul_pow, ← mul_assoc, hsv]
  linarith

open Lean in
run_cmd do
  for nm in #[``shiftBound] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
