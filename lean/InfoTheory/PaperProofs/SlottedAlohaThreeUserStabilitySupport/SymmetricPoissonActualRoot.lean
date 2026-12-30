import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.Defs
import Lean.Util.CollectAxioms

/-! The smaller independent transmission root at equal arrival rates. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

theorem symmetric_q2Ind_eq_smaller_root (P : Params3) (hl : P.lam3 = P.lam2) :
    P.q2Ind = (1-Real.sqrt (1-4*P.lam2/P.q1))/2 := by
  have ha : P.a3 = P.a2 := by simp only [Params3.a2, Params3.a3, hl]
  have hdisc : P.discDelta = 1-4*P.lam2/P.q1 := by
    rw [Params3.discDelta, ha]
    unfold Params3.a2
    ring
  rw [Params3.q2Ind, Params3.xMinusInd, hdisc, ha]
  ring

open Lean Elab Command in
run_cmd do
  let n := ``symmetric_q2Ind_eq_smaller_root
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
