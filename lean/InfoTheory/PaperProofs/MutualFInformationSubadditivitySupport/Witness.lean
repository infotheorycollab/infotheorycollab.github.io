import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Corner

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : Law X} {q : Law Y} {r : Law Z} {A B v : X → ℝ} {f : ℝ → ℝ}


namespace Corner

theorem Hjump_formula (f : ℝ → ℝ) :
    Hjump f prior output table pulse =
      (rowJump f prior lo pulse + 3*rowJump f prior hi pulse)/4 := by
  rw [Hjump,output,two_E]
  norm_num [table,pair]

theorem bound (hg : Generator f) :
    jump f 1 / 800 ≤ (Hjump f prior output table pulse -
      prior.E (fun i => |pulse i|)*jump f 1)/2 := by
  rw [abs_mean,Hjump_formula,rowJump,rowJump,cross_lo,cross_hi]
  norm_num [Law.E,prior,lo,hi,pulse,Fin.sum_univ_four,abs_of_neg,abs_of_pos]
  linarith only [hg.jump_nonneg (show (0:ℝ)<7/2 by norm_num),
    hg.jump_nonneg (show (0:ℝ)<1/6 by norm_num),
    hg.jump_nonneg (show (0:ℝ)<23/18 by norm_num)]

theorem witness (hg : Generator f) :
    ∃ L : ℝ, jump f 1 / 800 ≤ L ∧
      Tendsto (fun t => G f prior output table pulse t/t) (𝓝[>] 0) (𝓝 L) :=
  ⟨_,bound hg,G_limit hg cols mean⟩

theorem diff_one (hg : Generator f) (h : Binary f) : DifferentiableAt ℝ f 1 := by
  have e := h.limit_nonpos (by norm_num) hg cols (two_pos _ _) mean
  apply hg.smooth_at one_pos
  linarith [bound hg,hg.jump_nonneg one_pos]

theorem failure (hg : Generator f) (hj : 0 < jump f 1) : ¬Subadd f := by
  intro h
  exact hj.ne' (jump_zero (diff_one hg h.binary))

end Corner

open Lean in
run_cmd do
  for n in #[``Corner.Hjump_formula, ``Corner.bound, ``Corner.witness, ``Corner.diff_one, ``Corner.failure] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
