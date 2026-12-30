import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.LogTest
import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Wide

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



theorem power_KL : Subadd (power 1) := by
  have he : power 1 = logs 1 0 := by ext x; simp [power,logs]
  rw [he]
  exact @logs_subadd 1 0 zero_le_one

theorem power_lautum : ¬Subadd (power 0) := by
  have he : power 0 = logs 0 1 := by ext x; simp [power,logs]
  rw [he]
  intro h
  exact one_pos.not_ge (logs_required h)

theorem power_failure {a : ℝ} (h : a < (Real.sqrt 5 - 1)/2 ∨ 1 < a) :
    ¬Subadd (power a) := by
  rcases lt_trichotomy a 0 with e|e|e
  · have he : power a = rawPower a := by ext; simp [power,e.ne,(e.trans zero_lt_one).ne]
    rw [he]
    exact Duo.negative_failure e
  · rw [e]
    exact power_lautum
  rcases h with h|h
  · have he : power a = rawPower a := by
      ext; simp [power,e.ne',(below_golden e h).1.ne]
    rw [he]
    exact fraction_failure e h
  · have he : power a = rawPower a := by ext; simp [power,e.ne',h.ne']
    rw [he]
    exact Duo.large_failure h

open Lean in
run_cmd do
  for n in #[``power_KL, ``power_lautum, ``power_failure] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
