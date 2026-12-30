import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Report
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.FrameMix
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set
namespace Xor

open Finset
open scoped Classical

def relaxed (n : ℕ) : Set Point := {x |
  0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ total x ≤ 1 ∧
  ∃ (j : ℕ) (p : ProbDist (Fin j)) (F : Fin j → Frame n) (T : ∀ i, Report (F i)),
    n*x.1 ≤ ∑ i, p.pmf i * (T i).first ∧
    n*x.2.1 ≤ ∑ i, p.pmf i * (T i).second ∧
    (∑ i, p.pmf i * (F i).loss₁) ≤ x.2.2.1 ∧
    (∑ i, p.pmf i * (F i).loss₂) ≤ x.2.2.2}

theorem relaxed_subset (n : ℕ) [NeZero n] : relaxed n ⊆ allFrames n := by
  rintro x ⟨hr,hs,ht,j,p,F,T,h₁,h₂,hd,he⟩
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have scale {r : ℝ} {a b : Fin j → ℝ} (h : n*r ≤ ∑ i, p.pmf i * a i)
      (hab : ∀ i, a i / n ≤ b i) : r ≤ ∑ i, p.pmf i * b i := by
    rw [mul_comm,← le_div_iff₀ hn,sum_div] at h
    apply h.trans
    refine sum_le_sum fun i _ => ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hab i) (p.nonneg _)
  exact ⟨j,p,F,hr,hs,ht,scale h₁ (fun i => (T i).first_le),
    scale h₂ (fun i => (T i).second_le),hd,he⟩

theorem relaxed_inclusion (n : ℕ) [NeZero n] :
    Strategy.level relaxed n ⊆ closure (C.region (2*n+2)) :=
  level_subset ((relaxed_subset n).trans (allFrames_subset n))

theorem relaxed_gap {n : ℕ} [NeZero n] {r s : ℝ}
    (h : (r,s,0,0) ∈ Strategy.level relaxed n) :
    r+s ≤ starRate - 9/(1024*((n:ℝ)+1)^2*log 2) ∧
    starRate - 9/(1024*((n:ℝ)+1)^2*log 2) < starRate - 0.012679/((n:ℝ)+1)^2 :=
  level_gap ((relaxed_subset n).trans (allFrames_subset n)) h
end Xor
open Lean in
run_cmd do
  for n in #[``Xor.relaxed, ``Xor.relaxed_subset, ``Xor.relaxed_inclusion, ``Xor.relaxed_gap] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
