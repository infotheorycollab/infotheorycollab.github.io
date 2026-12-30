import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.ProjectedLaw
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Set Dialogue
open scoped Classical
namespace Xor
variable {n : ℕ}

/-- Necessary constraints after taking the first branch of (10a),
combining the transcript and common-description debits, and retaining
the output entropy from the sum-rate constraint. -/
def projected (n : ℕ) : Set Point := {x |
  0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧
  ∃ (a b y : WordLaw n) (j : ℕ) (p : ProbDist (Fin j)) (F : Fin j → Frame n)
    (T : ∀ i, Projection (F i)),
    n * total x ≤ y.bits ∧
    n*x.1 ≤ a.bits + ∑ i, p.pmf i * (T i).net₁ ∧
    n*x.2.1 ≤ b.bits + ∑ i, p.pmf i * (T i).net₂ ∧
    (∑ i, p.pmf i * (F i).loss₁) ≤ x.2.2.1 ∧
    (∑ i, p.pmf i * (F i).loss₂) ≤ x.2.2.2}

theorem projected_subset (n : ℕ) [NeZero n] : projected n ⊆ relaxed n := by
  rintro x ⟨hr,hs,a,b,y,j,p,F,T,ht,h₁,h₂,hd,he⟩
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  refine ⟨hr,hs,?_,j,p,F,fun i => (T i).report,?_,?_,hd,he⟩
  · apply le_of_mul_le_mul_left _ hn
    rw [mul_one]
    exact ht.trans y.bound
  · simp only [Projection.first,mul_add,sum_add_distrib,← sum_mul,p.sum_one,one_mul]
    exact h₁.trans (add_le_add a.bound le_rfl)
  · simp only [Projection.second,mul_add,sum_add_distrib,← sum_mul,p.sum_one,one_mul]
    exact h₂.trans (add_le_add b.bound le_rfl)

theorem projected_inclusion (n : ℕ) [NeZero n] :
    Strategy.level projected n ⊆ closure (C.region (2*n+2)) :=
  level_subset ((projected_subset n).trans ((relaxed_subset n).trans (allFrames_subset n)))

theorem projected_gap {n : ℕ} [NeZero n] {r s : ℝ}
    (h : (r,s,0,0) ∈ Strategy.level projected n) :
    r+s ≤ starRate - 9/(1024*((n:ℝ)+1)^2*log 2) ∧
    starRate - 9/(1024*((n:ℝ)+1)^2*log 2) < starRate - 0.012679/((n:ℝ)+1)^2 :=
  level_gap ((projected_subset n).trans ((relaxed_subset n).trans (allFrames_subset n))) h
end Xor
open Lean in
run_cmd do
  for n in #[``Xor.projected, ``Xor.projected_subset, ``Xor.projected_inclusion, ``Xor.projected_gap] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
