import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TrialEntropy
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Pressure

/-! The one-step entropy inequality only requires a positive consistent finite window. No stochastic interpretation of the full signed law is needed. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Context

variable {P : Law} {m : ℕ}

def trialScore (P : Law) (q : Word m → Word 1 → ℝ) :=
  ∑ x, ∑ y, P (List.ofFn x ++ List.ofFn y) * log (q x y)

def trialMean (P : Law) (v : Word m → ℝ) := ∑ x, P (List.ofFn x)*v x

theorem signed_row (h : Consistent P) (w : List Bool) :
    ∑ y : Word 1, P (w ++ List.ofFn y) = P w := by
  rw [sum_cons 0 (fun z => P (w++z))]
  simpa [Word] using (h.2 w).2

theorem trial_gibbs (h : Consistent P) (hp : ∀ w : List Bool, w.length ≤ m+1 → 0 < P w)
    {q : Word m → Word 1 → ℝ} (hq : ∀ x y, 0 < q x y) (hs : ∀ x, ∑ y, q x y = 1) :
    trialH P (m+1) ≤ trialH P m - trialScore P q := by
  have hrow (x : Word m) : (∑ y : Word 1,
      -(P (List.ofFn x ++ List.ofFn y)*log (P (List.ofFn x ++ List.ofFn y)))) ≤
      -(P (List.ofFn x)*log (P (List.ofFn x))) -
        ∑ y : Word 1, P (List.ofFn x ++ List.ofFn y)*log (q x y) := by
    let a := P (List.ofFn x)
    let p := fun y : Word 1 => P (List.ofFn x ++ List.ofFn y)
    have ha : 0 < a := hp _ (by simp)
    have hu : ∑ y, p y = a := signed_row h _
    have hh (y) : -(p y*log (p y)) ≤
        -(p y*log a) - p y*log (q x y) + (a*q x y - p y) := by
      have hb := atom_bound (show 0 ≤ p y from (hp _ (by simp)).le) ha.le (hq x y).le
        (fun _ => ⟨ha,hq x y⟩) 0
      rw [exp_zero] at hb
      linarith
    have he := sum_le_sum (s:=univ) (fun y _ => hh y)
    simp only [sum_add_distrib,sum_sub_distrib,sum_neg_distrib,← sum_mul,
      ← mul_sum,hs,hu,mul_one,sub_self,add_zero] at he
    rw [sum_neg_distrib]
    exact he
  rw [trialH,trialH,trialScore,sum_join (fun w => -(P w*log (P w))) m 1,← sum_sub_distrib]
  exact sum_le_sum (fun x _ => hrow x)

open Lean in
run_cmd do
  for nm in #[``signed_row,``trial_gibbs] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
