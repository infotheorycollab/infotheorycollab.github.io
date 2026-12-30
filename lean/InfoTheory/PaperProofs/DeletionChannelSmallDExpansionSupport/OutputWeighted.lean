import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.OutputAnalytic

/-! Uniform exponential decay for all complexified output run probabilities. The same bound applies to every order of truncation. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {a : ℝ} {T : ℂ → ℂ} {δ R b : ℝ}

theorem SafePath.nonneg (h : SafePath a T δ R b) : 0 ≤ size a b := by
  have := h.pos
  exact tsum_nonneg (fun n => by unfold rowMajor; positivity)

theorem SafePath.conv_le (h : SafePath a T δ R b) (z : ℂ) (hz : z ∈ region δ)
    (n : ℕ) (ih : ∀ k < n, ‖outputC a (T z) z k‖ * R^(k+1) ≤ 2 * size a b) :
    ‖∑ k : Fin n, rawC a (T z) z (n-k.val) * outputC a (T z) z k.val‖ * R^(n+1)
      ≤ size a b * (2 * size a b) := by
  let r := rawC a (T z) z
  let q := outputC a (T z) z
  let f := fun k => ‖r k‖ * R^k
  have hr : 0 ≤ R := zero_le_one.trans h.lower.le
  have hc := h.nonneg
  have hh : (∑ k ∈ range n, f (n-k)) ≤ size a b := by
    refine le_trans ?_ (h.weighted a z hz (n+1))
    change _ ≤ ∑ k ∈ range (n+1), f k
    rw [← sum_range_reflect f, Nat.add_sub_cancel, sum_range_succ]
    exact le_add_of_nonneg_right (by unfold f; positivity)
  rw [Fin.sum_univ_eq_sum_range (fun k => r (n-k)*q k)]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity : 0 ≤ R^(n+1))).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right hh (by positivity)))
  rw [sum_mul,sum_mul]
  apply sum_le_sum
  intro k hk
  have hk' := mem_range.mp hk
  rw [norm_mul,show n+1 = n-k+(k+1) by omega,pow_add]
  calc
    _ = f (n-k) * (‖q k‖*R^(k+1)) := by unfold f; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (ih k hk') (by unfold f; positivity)

theorem SafePath.output_le (h : SafePath a T δ R b) (z : ℂ) (hz : z ∈ region δ) (n : ℕ) :
    ‖outputC a (T z) z n‖ * R^(n+1) ≤ 2 * size a b := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let r := rawC a (T z) z
    let S := ∑ k : Fin n, r (n-k.val) * outputC a (T z) z k.val
    have hr : 0 ≤ R := zero_le_one.trans h.lower.le
    have hc := h.nonneg
    have hd : 3/4 ≤ ‖1-r 0^2‖ := h.denominator z hz
    rw [outputC]
    rw [norm_div,div_mul_eq_mul_div]
    apply (div_le_iff₀ (by linarith : 0 < ‖1-r 0^2‖)).mpr
    refine (mul_le_mul_of_nonneg_right (norm_add_le (r (n+1)) (r 0*S))
      (by positivity : 0 ≤ R^(n+1))).trans ?_
    rw [add_mul,norm_mul,mul_assoc ‖r 0‖]
    refine (add_le_add (h.coeff a z hz (n+1)) (mul_le_mul_of_nonneg_left
      (h.conv_le z hz n ih) (norm_nonneg (r 0)))).trans ?_
    change size a b + ‖r 0‖ * (size a b * (2 * size a b)) ≤ 2 * size a b * ‖1-r 0^2‖
    rw [← mul_assoc]
    have hcost : ‖r 0‖ * size a b ≤ 1/4 := h.cost z hz
    nlinarith [mul_le_mul_of_nonneg_right hcost hc,mul_le_mul_of_nonneg_right hd hc]

open Lean in
run_cmd do
  for nm in #[``SafePath.nonneg,``SafePath.conv_le,``SafePath.output_le] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
