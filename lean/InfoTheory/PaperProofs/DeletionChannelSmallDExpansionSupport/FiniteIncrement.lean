import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.EntropyDecay

/-! The conditional entropy at finite memory differs from the renewal entropy rate by an explicit exponential error. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
variable {p : RunLaw} {X : StationaryLaw} {μ : ℝ}

theorem entropy_decay_sum (n : ℕ) :
    HasSum (fun j : ℕ => 19*exp (-((j+n:ℕ):ℝ)/8))
      (19*exp (-(n:ℝ)/8)*(1-exp (-1/8))⁻¹) := by
  have hg := hasSum_geometric_of_lt_one (exp_pos (-1/8)).le
    (exp_lt_one_iff.mpr (by norm_num))
  have ht := hg.mul_left (19*exp (-(n:ℝ)/8))
  convert ht using 1
  ext j
  push_cast
  rw [← exp_nat_mul,mul_assoc,← exp_add]
  ring_nf

theorem entropy_tail (h : Residual X p μ)
    (hb : ∀ k : ℕ, p.mass k ≤ 18*exp (-(k:ℝ)/4)) (n : ℕ) :
    |p.entropy - ∑ j ∈ range n, negMulLog (p.mass j)| ≤ 171*exp (-(n:ℝ)/8) := by
  have hs := (p.entropy_sum h.mean).summable
  have hh := hs.sum_add_tsum_nat_add n
  rw [(p.entropy_sum h.mean).tsum_eq] at hh
  rw [← hh,add_sub_cancel_left,← Real.norm_eq_abs]
  have ht := (summable_nat_add_iff n).mpr hs
  refine (norm_tsum_le_tsum_norm ht.norm).trans ?_
  have hg := entropy_decay_sum n
  refine (ht.norm.tsum_le_tsum (fun j => ?_) hg.summable).trans ?_
  · rw [Real.norm_eq_abs]
    exact rare_cost (p.nonneg _) (p.bounded _) (hb _)
  rw [hg.tsum_eq]
  have hu : exp (-1/8) ≤ 8/9 := by
    rw [neg_div,exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
    linarith [add_one_le_exp (1/8)]
  rw [← div_eq_mul_inv,div_le_iff₀ (by linarith : 0 < 1-exp (-1/8))]
  nlinarith [exp_pos (-(n:ℝ)/8)]

theorem increment_error (h : Residual X p μ)
    (hb : ∀ k : ℕ, p.mass k ≤ 18*exp (-(k:ℝ)/4))
    (ht : p.tail n ≤ 18*exp (-(n:ℝ)/4))
    (hc : ∀ w : List Bool, n ≤ w.length → X.prob w ≤ 18*exp (-(n:ℝ)/4)) :
    |X.H (n+1+1) - X.H (n+1) - X.rate| ≤ 304*exp (-(n:ℝ)/8) := by
  have hm : 1 ≤ μ := p.tail_zero.ge.trans
    (((p.tail_sum h.mean).summable.le_tsum 0 (fun k _ => (p.tail_unit k).1)).trans_eq
      (p.tail_sum h.mean).tsum_eq)
  have ha := rare_cost (p.tail_unit n).1 (p.tail_unit n).2 ht
  have hd := entropy_tail h hb n
  rw [increment h,h.rate,add_sub_assoc,← sub_div,add_sub_right_comm,
    show (∑ k ∈ range n, negMulLog (p.mass k)) - p.entropy =
      -(p.entropy - ∑ k ∈ range n, negMulLog (p.mass k)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_of_pos h.pos]
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add (mono_cost hc false) (mono_cost hc true)))
    ((div_le_self (abs_nonneg _) hm).trans ((abs_add_le _ _).trans
      (add_le_add (show _ ≤ 171*exp (-(n:ℝ)/8) by rwa [abs_neg]) ha)))).trans_eq ?_
  ring

open Lean in
run_cmd do
  for nm in #[``entropy_decay_sum,``entropy_tail,``increment_error] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
