import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunIncrement

/-! Telescope decisions up to the first change or the end of a finite conditioning block. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal

variable {n : ℕ}

variable {X : StationaryLaw} {p : RunLaw} {μ : ℝ}

theorem cost_block (h : Residual X p μ) (a : Bool) (k n : ℕ) :
    (∑ x : Word n, cost X (runPrefix a k ++ List.ofFn x)) =
      cost X (runPrefix a (k+n)) + (∑ j ∈ range n, decision p (k+j)) / (2*μ) := by
  induction n generalizing k with
  | zero => simp [Word]
  | succ n ih =>
    rw [sum_cons n (fun w => cost X (runPrefix a k ++ w)),sum_add_distrib]
    have hs (w : List Bool) : runPrefix a k ++ (a::w) = runPrefix a (k+1) ++ w := by
      rw [← List.singleton_append,← List.append_assoc]
      unfold runPrefix
      rw [← List.replicate_succ']
    have he := decision_sum h a k n
    have ht := ih (k+1)
    simp_rw [← hs] at ht
    rw [sum_range_succ']
    have ha (j : ℕ) : k+(j+1) = k+1+j := by omega
    have hh : (∑ j ∈ range n, decision p (k+(j+1))) = (∑ j ∈ range n, decision p (k+1+j)) := sum_congr rfl fun j _ => congrArg (decision p) (ha j)
    rw [hh,ha n,Nat.add_zero]
    cases a <;> simp only [Bool.not_false,Bool.not_true] at he <;> rw [he,ht,add_div] <;> abel

theorem telescope (p : RunLaw) (n : ℕ) :
    (∑ k ∈ range n, decision p k) =
      (∑ k ∈ range n, negMulLog (p.mass k)) + negMulLog (p.tail n) := by
  simp_rw [decision,add_sub_assoc,sum_add_distrib,sum_range_sub
    (fun k => negMulLog (p.tail k)),p.tail_zero,negMulLog_one,sub_zero]

theorem increment (h : Residual X p μ) (n : ℕ) :
    X.H (n+1+1) - X.H (n+1) = cost X (runPrefix false n) + cost X (runPrefix true n) +
      ((∑ k ∈ range n, negMulLog (p.mass k)) + negMulLog (p.tail n))/μ := by
  rw [cost_sum,sum_cons n (cost X),sum_add_distrib]
  have he (a : Bool) := cost_block h a 0 n
  simp only [Nat.zero_add,telescope] at he
  have hh (a : Bool) (w : List Bool) : a::w = runPrefix a 0 ++ w := rfl
  simp_rw [hh false (List.ofFn _),hh true (List.ofFn _),he]
  ring

open Lean in
run_cmd do
  for nm in #[``cost_block,``telescope,``increment] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal
end
