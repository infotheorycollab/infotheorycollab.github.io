import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunStep
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunContinuation

/-! Continuation and residual probabilities for an unfinished constant run. The initial run uses a second tail sum. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

open Renewal Filter
variable {X : StationaryLaw} {p : RunLaw} {μ : ℝ}

theorem right_sum (X : StationaryLaw) (a : Bool) (w : List Bool) :
    X.prob (w ++ [a]) + X.prob (w ++ [!a]) = X.prob w := by
  cases a
  · exact (X.consistent.2 w).2
  · exact (add_comm _ _).trans (X.consistent.2 w).2

theorem complete_constant (h : Residual X p μ) (a : Bool) (k : ℕ) :
    completeLaw X μ a (List.replicate k a) = p.tail k := by
  induction k with
  | zero => rw [List.replicate_zero,h.initial,p.tail_zero]
  | succ k ih =>
    have hh := h.regeneration a k []
    rw [h.initial,mul_one] at hh
    have ht := right_sum X a ((!a)::a::List.replicate k a)
    rw [p.tail_step k] at ih
    unfold completeLaw at ih hh ⊢
    rw [List.replicate_succ']
    simp only [List.cons_append] at ht
    linarith [congrArg (fun z => 2*μ*z) ht]

theorem residual_lower (h : Residual X p μ) (a : Bool) : 1/2 ≤ X.prob [a] := by
  have hm := h.pos
  have he (n : ℕ) : (∑ k ∈ range n, p.tail k)/(2*μ) + X.prob (runPrefix a n) =
      X.prob [a] := by
    induction n with
    | zero => simp [runPrefix]
    | succ n ih =>
      have ht := right_sum X a (runPrefix a n)
      rw [extend,h.first] at ht
      rw [sum_range_succ,add_div]
      linarith
  have ht := ((p.tail_sum h.mean).tendsto_sum_nat).div_const (2*μ)
  rw [show μ/(2*μ) = 1/2 by field_simp] at ht
  apply le_of_tendsto ht
  filter_upwards with n
  exact le_trans (le_add_of_nonneg_right (X.nonneg _)) (he n).le

theorem residual_constant (h : Residual X p μ) (a : Bool) (k : ℕ) :
    X.prob (runPrefix a k) = (∑' j : ℕ, p.tail (j+k))/(2*μ) := by
  have hm := h.pos
  have ht := p.tail_sum h.mean
  induction k with
  | zero =>
    have he := right_sum X a []
    simp only [List.nil_append,X.consistent.1] at he
    simp only [Nat.add_zero,ht.tsum_eq,show μ/(2*μ) = 1/2 by field_simp]
    change X.prob [a] = _
    linarith [residual_lower h a,residual_lower h (!a)]
  | succ k ih =>
    have he := right_sum X a (runPrefix a k)
    rw [extend,h.first,ih] at he
    have hs := ((summable_nat_add_iff k).mpr ht.summable).tsum_eq_zero_add
    simp only [Nat.zero_add,show ∀ i, i+1+k = i+(k+1) by omega] at hs
    rw [hs,add_div] at he
    linarith

open Lean in
run_cmd do
  for nm in #[``right_sum,``complete_constant,``residual_lower,``residual_constant] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
end
