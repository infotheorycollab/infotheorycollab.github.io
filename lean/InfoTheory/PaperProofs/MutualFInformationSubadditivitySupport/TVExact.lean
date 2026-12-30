import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.TVRow

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : Law X} {q : Law Y} {r : Law Z} {A B v : X → ℝ} {f : ℝ → ℝ}


namespace Corner

theorem H_tv (t : ℝ) :
    H tv prior output table pulse t =
      (row tv prior lo pulse t + 3*row tv prior hi pulse t)/4 := by
  rw [H,output,two_E]
  norm_num [table,pair]

theorem tv_exact {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/3) :
    G tv prior output table pulse t = t/800 := by
  rw [G,H_tv,H_tv,H_tv,one_tv ht hu]
  linarith only [lo_tv ht hu,hi_tv ht hu]

theorem tv_failure : ¬Subadd tv := by
  intro h
  let hc := osc_cols mean (good (show (0:ℝ)<1/3 by norm_num) (by norm_num))
  have he := Binary.real (Subadd.binary h) (by norm_num) prior cols.channel hc.channel
    channel_strict (hc.strict fair_pos)
  rw [← gap_exact tv (t:=1/3) (by norm_num) (by norm_num),tv_exact (by norm_num) le_rfl] at he
  norm_num at he

end Corner

open Lean in
run_cmd do
  for n in #[``Corner.H_tv, ``Corner.tv_exact, ``Corner.tv_failure] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
